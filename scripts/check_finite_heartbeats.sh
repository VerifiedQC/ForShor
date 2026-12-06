#!/usr/bin/env bash
# Every heartbeat limit stays finite. `set_option maxHeartbeats 0` (or
# -DmaxHeartbeats=0) switches the limit off, so a runaway proof would be stopped
# by nothing but the job timeout. None exists today; this keeps it so. (Not
# covered, on purpose: the three `maxHeartbeats := 0` in Core.Context records of
# the IR-extraction executables, PolicyMain, BalancedU/Main and Emit/Reflect/
# Driver, which run at verification time, not at proof-elaboration time.) The six hybrid libraries
# carry a blanket -DmaxHeartbeats=3000000 (lakefile.lean): finite, but 15x the
# default, so a proof that needs it is not caught by the default limit.
# Usage: scripts/check_finite_heartbeats.sh PATH...   (files or directories)
set -u
if grep -rnE --include='*.lean' --include='lakefile*' \
     -e 'set_option[[:space:]]+maxHeartbeats[[:space:]]+0([^0-9_]|$)' \
     -e '-DmaxHeartbeats=0([^0-9_]|$)' "$@"; then
  echo "::error::a heartbeat limit is switched off (maxHeartbeats 0)"
  exit 1
fi
