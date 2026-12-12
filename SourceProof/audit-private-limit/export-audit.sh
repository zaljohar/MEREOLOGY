#!/usr/bin/env bash
set -euo pipefail
primitives=(Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam)
quotients=(Quot Quot.mk Quot.lift Quot.ind)
axioms=(propext Classical.choice Quot.sound)
for label in Challenge Solution Negative; do
  module=Source$label
  ./with-foundation.sh lean --trust=0 -o "$module.olean" "$module.lean" > "${label,,}-elaboration.log" 2>&1
  ./with-foundation.sh leanexport "$module" -- "${quotients[@]}" SourceAudit.full "${axioms[@]}" "${primitives[@]}" > "${label,,}.export.tmp" 2> "${label,,}-export.log"
  mv "${label,,}.export.tmp" "${label,,}.export"
done
sha256sum challenge.export solution.export negative.export > export-sha256.txt
