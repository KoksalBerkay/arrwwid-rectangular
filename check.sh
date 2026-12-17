#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LC_ALL=C
lean_bin="${LEAN:-lean}"
"$lean_bin" --version
audit="$(mktemp ./lean-audit.XXXXXX)"
trap 'rm -f "$audit"' EXIT HUP INT TERM
if ! "$lean_bin" ArrwwidCore.lean >"$audit" 2>&1; then
    cat "$audit"
    exit 1
fi
cat "$audit"
python3 -B - "$audit" <<'VERIFY_AXIOMS'
from pathlib import Path
import re
import sys
report = Path(sys.argv[1]).read_text()
assert not re.search(r'(warning:|error:|sorryAx)', report), report
names = re.findall(r"^'Arrwwid\.([^']+)' depends on axioms: \[(.*)\]$", report, re.M)
assert len(names) == 21 and len({name for name, _ in names}) == 21, names
known = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(value.split(", ")) <= known for _, value in names), names
print("21 transitive audit entries checked; only standard axioms.")
VERIFY_AXIOMS
python3 -B verify.py

