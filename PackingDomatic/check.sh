#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 PackingDomatic/verify.py
lake build PackingDomatic
lake env leanchecker --verbose PackingDomatic
lake env lean --stdin <<'LEAN'
import PackingDomatic
#check PackingDomatic.threshold_is_twelve
#print axioms PackingDomatic.threshold_is_twelve
LEAN
