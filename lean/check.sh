#!/bin/sh
# Run this script from any location. Lean 4.33.1, no Mathlib.
set -eu
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version
for f in Sift.lean Budget.lean MomentChoice.lean Iteration.lean
do
    printf '\n%s\n' "$f"
    if grep -En '(^|[^[:alnum:]_])(admit|sorry|axiom|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$f"
    then
        echo "Unexpected source token in $f" >&2
        exit 1
    fi
    output=$("$lean_bin" -j1 -M420 "$f") || {
        printf '%s\n' "$output"
        exit 1
    }
    printf '%s\n' "$output"
    actual=$(printf '%s\n' "$output" | grep -c 'depends on axioms:' || true)
    expected=$(grep -c '^#print axioms ' "$f" || true)
    test "$actual" -gt 0 && test "$actual" -eq "$expected" || exit 1
    if printf '%s\n' "$output" | grep -E 'sorryAx|warning:|depends on axioms:' |
       grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]'
    then
        exit 1
    fi
done
printf '\nAll selected deductions checked.\n'
