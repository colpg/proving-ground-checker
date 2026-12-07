#!/usr/bin/env bash
# inputs.sh
#
# Matches every input of the check workflow against its pattern. The inputs arrive as environment
# variables and are never put into a command. Every job runs this before it uses any of them.
# Reads the environment and one file of this repository. Changes nothing.
set -euo pipefail
[[ "${SUBMISSION:-}" =~ ^[A-Za-z0-9_-]{1,64}$ ]] || { echo "submission"; exit 2; }
[[ "${PG_GOAL_REPOSITORY:-}" =~ ^[A-Za-z0-9_.-]{1,100}/[A-Za-z0-9_.-]{1,100}$ ]] || { echo "goal_repository"; exit 2; }
[[ "${PG_GOAL_COMMIT:-}" =~ ^[0-9a-f]{40}$ ]] || { echo "goal_commit"; exit 2; }
[[ "${PROBLEM:-}" =~ ^[a-z][a-z0-9_]{0,62}$ ]] || { echo "problem"; exit 2; }
[[ "${ANSWER_KIND:-}" =~ ^(proof|refutation|cut|cut_trial)$ ]] || { echo "answer_kind"; exit 2; }
[[ "${ANSWER_SHA256:-}" =~ ^[0-9a-f]{64}$ ]] || { echo "answer_sha256"; exit 2; }
# Up to 1500 for every answer. Above that, up to 18000, for an answer to a problem whose manifest asks for it: who
# starts the check has read the manifest, and the workflow gives its jobs the time such a budget needs.
[[ "${BUDGET:-}" =~ ^[1-9][0-9]{1,4}$ ]] || { echo "budget_seconds"; exit 2; }
[ "$BUDGET" -ge 60 ] && [ "$BUDGET" -le 18000 ] || { echo "budget_seconds"; exit 2; }
# How the answer arrives: one file, which is said by saying nothing, or `modules`, a bundle of the answer's file and
# the modules it brings. Only a proof or a refutation may come in several files.
[[ "${ANSWER_FORM:-}" =~ ^(modules)?$ ]] || { echo "answer_form"; exit 2; }
[ -z "${ANSWER_FORM:-}" ] || [[ "$ANSWER_KIND" =~ ^(proof|refutation)$ ]] || { echo "answer_form"; exit 2; }
# A cut that is in no manifest of the goal is given by three inputs, all of them or none, and only with a cut.
# A trial is given by those three and a fourth, new_children, which nothing else may come with.
# What they may hold is read by the judge's own readers, the ones the plan uses.
JUDGE="$(cd "$(dirname "$0")" && pwd)" python3 -c '
import os, sys
sys.path.insert(0, os.environ["JUDGE"])
import judge
kind, new = os.environ.get("ANSWER_KIND"), os.environ.get("NEW_CHILDREN", "")
given = [os.environ.get(n, "") for n in ("CUT_PARENT", "CUT_CHILDREN", "CUT_THEOREM")]
try: cut = judge.given_trial(os.environ.get("PROBLEM"), *given, new) if kind == "cut_trial" else judge.given_cut(*given)
except AssertionError as e: sys.exit(str(e))
if kind != "cut_trial" and new: sys.exit("new children are given, and the answer is not a trial")
if kind != "cut_trial" and cut is not None and kind != "cut": sys.exit("a cut is given, and the answer is not a cut")
' || { echo "cut_parent, cut_children, cut_theorem, new_children"; exit 2; }
HOSTS="$(cd "$(dirname "$0")/.." && pwd)/allowed-answer-hosts.txt" python3 -c '
import os, sys, urllib.parse
u = urllib.parse.urlsplit(os.environ.get("ANSWER_URL", ""))
hosts = [l.strip() for l in open(os.environ["HOSTS"]) if l.strip() and not l.startswith("#")]
ok = u.scheme == "https" and u.hostname in hosts and not u.username and u.port in (None, 443) and len(os.environ.get("ANSWER_URL", "")) <= 500
sys.exit(0 if ok else "answer_url is not an https address on an allowed host")
'
echo "every input matches its pattern"
