#!/usr/bin/env python3
"""What judge/setup.sh hands on to the steps after it: the Lean directory for PATH, PG_SANDBOX_ROUTE and PG_CGROUP.

On GitHub Actions each goes into the file Actions reads (GITHUB_PATH, GITHUB_ENV). Anywhere else there is no such
file, and before this test's change the script stopped there with an unbound variable. Now it prints the value as an
`export` line that a shell can take.

setup.sh itself is never run here: it uses sudo and changes the system. Only its function `hand_on`, cut out between
its two marks, is run, in a shell with the same options as the script.

Run it with: python3 judge/test_setup.py"""
import os, re, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
text = open(os.path.join(HERE, "setup.sh"), encoding="utf-8").read()
wrong = 0


def said(ok, label, got=""):
    global wrong
    wrong += not ok
    print("%-5s %s%s" % ("ok" if ok else "WRONG", label, "" if ok else "  | " + str(got)[:200]))


m = re.search(r"# hand_on:begin\n(.*?)# hand_on:end\n", text, re.S)
said(bool(m), "setup: the function that hands a value on is between its two marks")
FUNC = m.group(1) if m else ""
rest = text.replace(FUNC, "")
said("GITHUB_PATH" not in rest and "GITHUB_ENV" not in rest, "setup: nothing outside that function writes to the files of GitHub Actions", re.findall(r".*GITHUB_(?:PATH|ENV).*", rest)[:2])
said(len(re.findall(r"^\s*hand_on (?:path|env) ", rest, re.M)) == 3, "setup: three values are handed on, each through that function", re.findall(r"^\s*hand_on .*", rest, re.M))


def shell(body, **env):
    """The function and then `body`, in bash with the script's own options and none of the caller's GitHub variables."""
    e = {k: v for k, v in os.environ.items() if k not in ("GITHUB_PATH", "GITHUB_ENV")}; e.update(env)
    r = subprocess.run(["bash", "-c", "set -euo pipefail\n" + FUNC + body], env=e, capture_output=True, text=True, timeout=30)
    return r.returncode, r.stdout, r.stderr


with tempfile.TemporaryDirectory() as tmp:
    p, v = os.path.join(tmp, "path"), os.path.join(tmp, "env")
    rc, out, err = shell('hand_on path "/opt/lean-4.36.0/bin"\nhand_on env "PG_SANDBOX_ROUTE=profile"\nhand_on env "PG_CGROUP=/sys/fs/cgroup/pg-answer"\n', GITHUB_PATH=p, GITHUB_ENV=v)
    said(rc == 0 and out == "" and open(p).read() == "/opt/lean-4.36.0/bin\n" and open(v).read() == "PG_SANDBOX_ROUTE=profile\nPG_CGROUP=/sys/fs/cgroup/pg-answer\n",
         "on GitHub Actions: each value goes into its file, as before, and nothing is printed", (rc, out, err))

    rc, out, err = shell('hand_on path "/opt/lean-4.36.0/bin"\nhand_on env "PG_SANDBOX_ROUTE=profile"\nhand_on env "PG_CGROUP=/sys/fs/cgroup/pg-answer"\n')
    said(rc == 0 and out.split("\n") == ['export PATH="/opt/lean-4.36.0/bin:$PATH"', "export PG_SANDBOX_ROUTE=profile", "export PG_CGROUP=/sys/fs/cgroup/pg-answer", ""] and "unbound" not in err,
         "anywhere else: the script goes on, and prints each value as an export line", (rc, out, err))

    rc, out, err = shell('eval "$(hand_on path "/opt/lean-4.36.0/bin"; hand_on env "PG_SANDBOX_ROUTE=native")"\necho "${PATH%%:*} $PG_SANDBOX_ROUTE"\n')
    said(rc == 0 and out == "/opt/lean-4.36.0/bin native\n", "anywhere else: a shell that takes the printed lines has the directory first in PATH and the variable set", (rc, out, err))

    rc, out, err = shell('hand_on env "PG_SANDBOX_ROUTE=setting"\n', GITHUB_ENV=v, GITHUB_PATH="")
    said(rc == 0 and out == "" and open(v).read().endswith("PG_SANDBOX_ROUTE=setting\n"), "one file named and the other not: the named one is written", (rc, out, err))
    rc, out, err = shell('hand_on path "/opt/x/bin"\n', GITHUB_ENV=v, GITHUB_PATH="")
    said(rc == 0 and out == 'export PATH="/opt/x/bin:$PATH"\n' and open(p).read() == "/opt/lean-4.36.0/bin\n", "  and the one not named is printed, and no file of that kind is touched", (rc, out, err))

print("%d wrong" % wrong)
sys.exit(1 if wrong else 0)
