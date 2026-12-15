#!/usr/bin/env bash
# Run in a clean checkout. Set LEAN_NUM_THREADS to the desired Lake concurrency.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
mkdir -p .lake/replay
log=$PWD/.lake/replay
record() {
  local step="$1" rc=0
  shift
  "$@" >"$log/$step.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" >"$log/$step.rc"
  printf '%s rc=%s\n' "$step" "$rc"
  if [ "$rc" != 0 ]; then tail -n 25 "$log/$step.log"; return "$rc"; fi
}
if [ ! -d oai_lean/OAI ]; then record oai python3 scripts/fetch_openai.py; fi
record cache lake exe cache get
record ranks python3 scripts/rank/emit.py
record mixed python3 scripts/rank/emit.py --mixed
record cells python3 scripts/rank/cells.py
record interval python3 scripts/interval/emit.py 0 1623 "${GENERATORS:-2}"
record links python3 scripts/interval/join.py
record groups python3 scripts/diagonal/group.py
record audit python3 scripts/audit.py
record build lake build
python3 scripts/check.py > "$log/Audit.lean"
record check lake env lean -DautoImplicit=false "$log/Audit.lean"
record verify python3 scripts/check.py "$log/check.log"
cat "$log/verify.log"
tail -n 10 "$log/check.log"
python3 scripts/certificates.py > "$log/Certificates.lean"
record certificates lake env lean -DautoImplicit=false "$log/Certificates.lean"
record inventory python3 scripts/certificates.py "$log/certificates.log"
cat "$log/inventory.log"
