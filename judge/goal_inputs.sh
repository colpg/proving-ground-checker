#!/usr/bin/env bash
# goal_inputs.sh
#
# Matches every input of the goal-check workflow against its pattern. The inputs arrive as
# environment variables and are never put into a command. Every job runs this before it uses any
# of them. Reads the environment. Changes nothing.
set -euo pipefail
[[ "${CHECK:-}" =~ ^[A-Za-z0-9_-]{1,64}$ ]] || { echo "check"; exit 2; }
[[ "${PG_GOAL_REPOSITORY:-}" =~ ^[A-Za-z0-9_.-]{1,100}/[A-Za-z0-9_.-]{1,100}$ ]] || { echo "goal_repository"; exit 2; }
[[ "${PG_GOAL_COMMIT:-}" =~ ^[0-9a-f]{40}$ ]] || { echo "goal_commit"; exit 2; }
[[ "${CHECK_KIND:-}" =~ ^(sync|nightly)$ ]] || { echo "check_kind"; exit 2; }
[[ "${BUDGET:-}" =~ ^[1-9][0-9]{1,3}$ ]] || { echo "budget_seconds"; exit 2; }
[ "$BUDGET" -ge 60 ] && [ "$BUDGET" -le 1500 ] || { echo "budget_seconds"; exit 2; }
# The plain build of every answer may be left out by a sync. A nightly check is the one that finds an answer
# that stopped building, so it always builds.
[[ "${BUILD:-all}" =~ ^(all|skip)$ ]] || { echo "build"; exit 2; }
[ "${BUILD:-all}" = skip ] && [ "$CHECK_KIND" = nightly ] && { echo "build"; exit 2; }
# The cuts that are given beside the goal's own, if any: read by the reader the goal check itself uses.
JUDGE="$(cd "$(dirname "$0")" && pwd)" python3 -c '
import os, sys
sys.path.insert(0, os.environ["JUDGE"])
import goal_check
try: goal_check.read_extra_cuts(os.environ.get("EXTRA_CUTS", ""))
except AssertionError as e: sys.exit(str(e))
' || { echo "extra_cuts"; exit 2; }
# The problems the check is to keep to, if any: read by the reader the goal check itself uses. They go only with a
# plain build that is left out, since the plain build is of the whole goal. A nightly check always builds (above),
# so it can keep to no problems.
JUDGE="$(cd "$(dirname "$0")" && pwd)" python3 -c '
import os, sys
sys.path.insert(0, os.environ["JUDGE"])
import goal_check
try: goal_check.read_only(os.environ.get("ONLY", ""))
except AssertionError as e: sys.exit(str(e))
' || { echo "only"; exit 2; }
if [ -n "${ONLY:-}" ]; then
  [ "${BUILD:-all}" = skip ] || { echo "only"; exit 2; }
fi
echo "every input matches its pattern"
