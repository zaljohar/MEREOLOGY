#!/usr/bin/env bash
set -euo pipefail

bin=${AUDIT_LEAN_BIN:-/workspace/work/lean436/bin}
dir=$PWD
run() (
  local label=$1
  shift
  exec 9> "$label.replay.lock"
  flock 9
  if test -s "$label.exit"; then return 0; fi
  local status=0
  timeout 900s "$@" > "$label.log" 2>&1 || status=$?
  printf '%s\n' "$status" > "$label.exit"
)

case "$1" in
  comparator)
    for candidate in solution negative; do
      label="comparator-$candidate-workspace"
      status=0
      timeout 900s "$bin/lake" comparator --config=comparator.json \
        --challenge-from-export=challenge.export --solution-from-export="$candidate.export" \
        --inadvisably-no-sandbox --json > "$label.json" 2> "$label.log" || status=$?
      printf '%s\n' "$status" > "$label.exit"
    done
    ;;
  paranoid) run paranoid-workspace "$bin/leanchecker-paranoid" --silent --from-export solution.export ;;
  con-leche) run con-leche-workspace "$bin/con-leche" --verified --jobs=1 solution.export ;;
  con-ron) run con-ron-workspace "$bin/con-ron" --verified --jobs=1 solution.export ;;
  lean4lean) run lean4lean-workspace "$bin/lean4lean" --import solution.export ;;
  nanoda)
    printf '%s\n' "{\"use_stdin\":false,\"export_file_path\":\"$dir/solution.export\",\"permitted_axioms\":[\"propext\",\"Classical.choice\",\"Quot.sound\"],\"unpermitted_axiom_hard_error\":true,\"num_threads\":1,\"nat_extension\":true,\"string_extension\":true}" > nanoda-workspace.json
    run nanoda-workspace "$bin/nanoda_bin" nanoda-workspace.json
    ;;
  *) exit 2 ;;
esac
