#!/bin/zsh
# forshor_shave_menu_pilot at the shipped templates' cells prints byte for byte what the shipped executables print,
# with the same exit status. Run from the project root after `lake build` of the executables below (it runs
# .lake/build/bin/* directly).
set -u
fail=0
T=$(mktemp -d)
check() {  # fails if a shipped run exits non-zero: an identity of two failures proves nothing  # cell, shipped exe, args...
  local cell=$1 exe=$2; shift 2
  # Run the built binaries under `lake env` (they need its LEAN_PATH): `lake exe` adds build-progress lines to stderr.
  lake env .lake/build/bin/$exe "$@" > $T/a.out 2> $T/a.err; local ra=$?
  lake env .lake/build/bin/forshor_shave_menu_pilot $cell > $T/b.out 2> $T/b.err; local rb=$?
  # stderr carries wall-clock timings ("... in 20431 ms"); compare it with those numbers masked.
  sed -E 's/[0-9]+ ms/N ms/g' $T/a.err > $T/a.errn; sed -E 's/[0-9]+ ms/N ms/g' $T/b.err > $T/b.errn
  if [[ $ra == 0 && $ra == $rb ]] && cmp -s $T/a.out $T/b.out && cmp -s $T/a.errn $T/b.errn; then
    print "same  $cell = $exe $* (exit $ra, $(wc -c < $T/a.out) bytes)"
  else
    print "DIFF  $cell vs $exe $* (exit $ra / $rb)"; fail=1
  fi
}
check PP-1a forshor_policy_submission
check PP-1a-core forshor_policy_submission_core
check PP-1b forshor_policy_submission --balanced
check PP-1b-core forshor_policy_submission_core --balanced
check PP-1c forshor_policy_submission --balanced --readout submitted
check PP-1c-core forshor_policy_submission_core --balanced --readout submitted
check T-1 forshor_tree_policy_submission 2048
check T-1-core forshor_tree_policy_submission_core 2048
check PTP-1 forshor_ptp_policy_submission
rm -rf $T
exit $fail
