#!/usr/bin/env bash
set -euo pipefail
export PATH="${AUDIT_LEAN_BIN:-/workspace/work/lean436/bin}:$PATH"
source_package=${AUDIT_SOURCE_PACKAGE:-/workspace/work/private-limit-source436/SourceProof}
audit=$(cd -- "$(dirname -- "$0")" && pwd)
cd -- "$source_package"
lake env bash -c '
  set -euo pipefail
  audit=$1
  shift
  export LEAN_PATH="$audit:$LEAN_PATH"
  cd -- "$audit"
  exec "$@"
' bash "$audit" "$@"
