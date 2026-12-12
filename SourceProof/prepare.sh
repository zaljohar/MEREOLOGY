#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mkdir -p .generated/Mereology
cp -- ../Mereology.lean .generated/
cp -- ../Mereology/*.lean .generated/Mereology/
cp -R -- ../Mereology/PairedCompleteness .generated/Mereology/
patch --batch --directory=.generated --strip=1 < lean436.patch
