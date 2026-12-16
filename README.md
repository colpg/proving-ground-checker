# Proving Ground checker

The judge of Proving Ground: a workflow that takes one answer to one problem and says whether it
is accepted, on GitHub-hosted machines that are thrown away afterwards. A second workflow checks a
whole goal at one commit, and judges nothing.

Proving Ground is a part of [The Colony](https://thecolony.ai) that is still being designed. It
does not exist as a service yet, and nothing starts this workflow in production. What works today
is the judge itself and its self-test, which runs on every push.

## What it does

A **goal** is a public Lean 4 repository laid out like the
[goal template](https://github.com/colpg/proving-ground-goal-template). Each **problem** is
one formal statement, named in the goal's library. An **answer** is a Lean file: a proof, a
refutation, or the implication of a cut. A proof or a refutation may also come in several files,
where the problem's manifest allows it.

The `check` workflow is given a goal, a commit, a problem, the address and hash of an answer, and
a time budget. It runs three jobs on three machines.

| Job | Is given | Does | Hands on |
| --- | --- | --- | --- |
| `challenge` | The goal. Never the answer | Writes the challenge from the names in the goal's manifests, builds it, and exports it with Lean's own exporter | The export, and its SHA-256 as a job output |
| `answer` | The goal and the answer | Builds the answer inside a sandbox with no network, within the time budget, and exports it | The export, or the reason there is none |
| `verdict` | The two exports, and nothing to build | Runs Lean's own judge, [`lake comparator --paranoid`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/), on the two exports. It replays the proof through six checkers | `verdict.json`, and `verdict.jwt`, a token that vouches for it |

**What a challenge imports.** A goal names its statements module in `proving-ground/goal.toml`, and
a challenge imports it. A problem's manifest may name a `module` of its own: the statements module
or a module below it, `Sorting.Statements.by_ranges` for a goal whose statements module is
`Sorting.Statements`. That problem's challenge, and its negation's, then import that module and
nothing else. A cut's challenge imports the module of its parent and the modules of its children,
each once, the parent's first and then in the children's order. A `module` in a cut's own manifest
is not read: a cut's challenge imports what declares its statements, and what the implication
imports is the implication's to say.

So statements that a cut brought into a goal can stand in a file of their own, which only the
challenges of that cut and of its children import. A challenge that does not import the file is
built without it, and its fingerprint cannot change with what the file holds. A goal with no
`module` in any manifest gets the challenges it got before, byte for byte.

A `module` that is no Lean name, or is not the statements module or below it, is a manifest that
cannot be read: no challenge is written from it. A module that does not declare the problem's
statement gives a challenge that does not build.

**A cut that is in no manifest.** A cut of the goal's own is judged from its manifest,
`proving-ground/cuts/<id>.toml`. A cut can also be judged that is in no file of the goal: one that
was proposed from outside the goal's repository. For such a cut the workflow takes three more inputs: `cut_parent`, a
problem's identifier; `cut_children`, 1 to 12 identifiers with commas between them, in the order
of the theorem's hypotheses; and `cut_theorem`, a Lean name. They are given all three or not at
all, only with `answer_kind: cut`, and `problem` is then the cut's own identifier. Everything else
is as for a cut of the goal's: the hypotheses are the children's statements and the conclusion is
the parent's, both from the goal's manifests, the answer is `Cuts/<id>.lean`, and the fingerprint
is the cut challenge's. The verdict then says which cut it judged, in a field `cut` with the
parent, the children and the theorem.

Refused before any job goes on: one or two of the three without the rest, a child named twice, a
child that is the parent, no child or more than 12 children, an identifier or a theorem's name
that is not one, and any of them beside a proof or a refutation. Refused once the goal is read,
where the challenge is written: an identifier that names no problem of the goal, and a `problem`
under which the goal holds a cut of its own. That second kind ends as an unknown `problem` does
today, with the `challenge` job failed and the verdict a fault `challenge_job`.

**A trial of a cut proposal.** A cut can be proposed with children that are no problems of the goal
yet. A trial judges such a proposal before anybody takes it into the goal. It admits nothing
anywhere: its verdict is all there is, and once the goal holds the cut it is judged again as any
cut is. A trial is a check with `answer_kind: cut_trial`, so its sandbox, its budget, its controls,
its `verdict` job and its token are a check's.

| Input | For a trial |
| --- | --- |
| `problem` | The cut's identifier. It names no cut of the goal |
| `cut_parent` | A problem of the goal |
| `cut_children` | 1 to 12 identifiers in the order of the hypotheses, each a problem of the goal or a key of `new_children` |
| `new_children` | JSON, `{"<identifier>": "<Lean name of its statement>"}`: one child or more, each of them among `cut_children` and no problem of the goal |
| `cut_theorem` | `ProvingGround.Cuts.<problem>`, and no other name |
| `answer_url`, `answer_sha256` | The bundle, fetched as an answer is |

The bundle is one JSON object with the proposal's three texts,
`{"statements": "<Lean>", "library": "<Lean>" or null, "implication": "<Lean>"}`. It may be as
large as one answer, and each text is held to that size by itself as well.

The `challenge` job and the `answer` job each take `Problems/`, `Proofs/` and `Cuts/` out of their
copy of the goal, and each then makes the trial's challenge, in the same way:

1. The library and the statements go through the form screen.
2. The cut's challenge is built without its new children, from the goal's manifests alone. That
   is the control. Nothing of the proposal is in the goal yet, so if it fails the failure is the
   goal's, and a fault. The goal's own statements in the cut, the parent's and those of the
   children that are problems of the goal, are exported from it with all they reach.
3. The library, if there is one, is written as `Cuts/<id>/Library.lean` and the statements as
   `Cuts/<id>/Statements.lean`, beside where the implication goes, and each is built. So the
   statements import `Cuts.<id>.Library` if they use the library. No statement can rest on a
   challenge or on an answer: the goal holds none, and a text that imports one does not build.
4. The challenge is built over them. It is the cut's challenge, it also imports
   `Cuts.<id>.Statements`, and the hypothesis for a new child is the name `new_children` gives:
   `theorem ProvingGround.Cuts.<id> (h1 : S1) ... (hn : Sn) : P := sorry`.
5. The goal's own statements are exported again, from the challenge, and the two exports must be
   the same bytes: in the trial's challenge those statements must be what they are in the goal
   alone. If they are not, that is `challenge_altered`. Then the challenge is exported.

For a trial the `challenge` job is therefore given the bundle as well as the goal, and builds the
library and the statements in the sandbox. It takes nothing from the implication. The `answer` job
goes on: it screens the implication, writes it as `Cuts/<id>.lean`, where it imports
`Cuts.<id>.Statements`, and builds and exports it as a cut's. One budget covers all that the
`answer` job builds.

**The verdict of a trial rests on the challenge's export, and not on the challenge's text.** The
`verdict` job reads the type of the trial's theorem from the export and requires it to be exactly
`S1 → ... → Sn → P`: one hypothesis for each child in the order given, each of them and the
conclusion a bare constant of the expected name, in a theorem that the export declares once. A
name is compared part by part, and a constant that carries universe levels is not bare. Anything
else is a rejection, `challenge_altered`, and Lean's judge is not asked. This holds with the form
screen off. The names of the new children's statements are the run's inputs; the names of the
goal's own statements are the ones the `challenge` job read from the goal's manifests.

A proposal's own texts can stop the challenge from being made, and then the `challenge` job
fails. For a trial that is not by itself a fault. The `answer` job makes the same challenge before
it builds the implication, and names the reason: `statements_do_not_build`, or what the screen
found. Its rejection is believed, as any rejection of its is. A `challenge` job that failed
beside an `answer` job that rejected nothing is the fault `challenge_job`, as for any check.

The `verdict` job runs its controls before it writes that rejection, as before any rejection, and
the controls need Lean. So the `challenge` job says which Lean release the goal names in a step of
its own, before it fetches or builds any text of a trial, and the `verdict` job installs that
release for a finished challenge and for a trial whose `answer` job finished. On a machine with no
Lean at all the controls read as a fault that names what is missing, so a run ends with a verdict
there too.

The verdict has `answer_kind: cut_trial`, the field `cut` with the parent, the children, the
theorem and `new_children`, and the challenge's fingerprint when a challenge was made.

Refused before any job goes on, beside what a cut that is given is refused for: a trial with no
new child, a new child that is none of the cut's children, a statement's name that is not a Lean
name, a theorem's name other than `ProvingGround.Cuts.<problem>`, a key given twice, and
`new_children` beside any other kind of answer. Refused once the goal is read, as a fault
`challenge_job`: a new child under the identifier of a problem of the goal.

**An answer in several files.** A proof or a refutation can come as the file that declares the
theorem together with modules of its own, which that file imports. A check is then given one more
input, `answer_form: modules`, and what it fetches as the answer is a bundle: one JSON object,
`{"answer": "<Lean>", "modules": {"<module's name>": "<Lean>", ...}}`. A cut and a trial come in
one file, and `answer_form` beside either is refused before any job goes on.

A problem's manifest says whether its answers may come this way, in a table of its own:

```toml
[answer]
modules = 800           # 1 to 1,000: how many modules an answer may bring
budget_seconds = 7200   # 1,501 to 18,000: a budget longer than any level's
```

Either key may be left out, and a manifest without the table asks for neither. A table with any
other key, or a number outside those ranges, is a manifest that cannot be read.

| | An answer in several files |
| --- | --- |
| A module's name | `Proofs.<id>.` for a proof and `Proofs.<id>_neg.` for a refutation, and then one to eight parts, each a letter or `_` followed by letters, digits or `_`, 63 characters at most. So a module's file is inside `Proofs/<id>/`, the directory of the answer's name, and nowhere else. No two names may differ only in case |
| How many | No more than the manifest's `modules`, and never more than 1,000. A problem whose manifest asks for none takes none |
| How large | Each file 256 KiB at most, as any answer. The bundle 8 MiB at most |
| The bundle's form | One form only: the keys sorted, nothing between the tokens, no character written as an escape that JSON does not require one for, UTF-8. So one answer has one hash, and `answer_sha256` is the bundle's |
| The form screen | The answer's file is held to what any answer is held to. A module is held to what the library of a trial is held to: it may run no code while it builds, and may define no notation. It has no theorem to declare |

The `answer` job first takes out whatever the goal holds under `Proofs/<id>/`: an earlier answer's
modules are no part of this answer and are not under its hash. That is done for an answer in one
file too. Then it writes each file at its name's path and builds the answer's module together with
every module of the bundle, two modules at one time, so that no file is taken into a goal that was
never built. It exports the answer's module, and the `verdict` job judges the two exports as it
judges any. Nothing more is trusted than before: what a module declares can reach the finding only
through the answer's export, where the six checkers read it.

One thing to know before a library is sent this way: **give every instance a name**. Lean 4.36.0
makes the name of an instance that is declared without one from what it is an instance of and, at
most, from the first part of its module's name. Under one answer that part is `Proofs` for every
module. So two modules that each declare such an instance, of one class and in one namespace, give
it one and the same name, and no third module can import both: Lean stops with `environment already
contains`, and the answer is rejected with `build_failed`. A library whose modules have names of
one part each never meets this, since there the first part differs from module to module. A name
for each instance is enough, and so is `private`. On 2026-12-07 a library of 796 modules that
builds as it was published was rejected for this when it was sent as one answer.

An answer that breaks one of the rules above is rejected by the `answer` job, with `module_name`,
`too_many_modules`, `too_large`, or the form screen's reason and the module's name in the message.
A bundle that is not in its one form is another matter. The bundle is made by whoever serves the
answer, so that is a fault, `bundle`, and no rejection of the answer.

The budget is the input `budget_seconds`, as before, and it may now be as long as 18,000 seconds.
The check does not compare it with the manifest: whoever starts a check decides the budget, and a
manifest that changed after an answer was sent must not turn that answer's check into a fault.
With a budget above 1,500 the `answer` job and the `verdict` job have 350 minutes each, where they
have 60 otherwise. An answer in several files is built with 13 GiB of memory, where any other has
10. On 2026-12-06 a proof in 796 modules was killed for memory at 10 GiB with four modules building
at one time, and built and exported at 13 GiB with two in 5,728 seconds.

A longer budget does not make every answer checkable. The budget covers the six checkers together,
one after another in the `verdict` job, which has 10 GiB. That proof's export, 283 MB, has been seen
to be too much for them. On 2026-12-07 this workflow's `verdict` job ended on it as `timeout` at
18,000 seconds with one checker done. Each checker was then given the export alone, on a machine of
its own with 13 GiB of the machine's 15.6: Lean's own kernel accepted it in 9,655 seconds, nanoda in
5,849, lean4lean in 15,220 and Lean in its paranoid form in 14,921, which is 45,644 seconds
together, and con-ron and con-leche were killed for memory, after 278 and 4,467 seconds. On the
first two fifths of the export's lines, 112 MB, con-ron still accepted, with its memory at the 13
GiB, and con-leche with 8,353 MiB. On the first fifth, 55 MB, con-ron, con-leche and nanoda each
accepted in under 20 seconds with under 1.3 GiB. Memory did not follow the export's size, so these
figures say where one kind of proof stopped fitting, and another needs a run of its own. An answer
the six cannot hold or finish is rejected with `resource_limit` or `timeout`, whatever its budget.

The verdict says what the run was asked for: `budget_seconds`, and `answer_form`, which is `null`
for an answer in one file. For an answer in several files `answer_job.modules` is the number of
modules the `answer` job says it wrote.

Only the `answer` job runs submitted code, and nothing it says in the answer's favour is
believed. (In a trial the `challenge` job builds the proposal's library and statements too.) The
`verdict` job runs none of the answer. It checks the challenge's export against the
hash the `challenge` job gave out, and that hash travels as a job output, not through the store
of files that a job which ran the answer could reach.

**Who vouches for the verdict.** Every job of a run can write the run's store of files, and
GitHub's record of a file does not say which job put it there. So a file named `verdict.json`
proves nothing about who wrote it. The `verdict` job alone is permitted to ask GitHub for an
identity token. It asks for one whose audience is the SHA-256 of `verdict.json`, and hands it on
as `verdict.jwt`. A consumer of verdicts checks that token before it believes the verdict:
its signature against GitHub's published keys, and the repository, run, attempt, workflow and
commit it names against the consumer's own record of what it started. `judge/verify_token.py`
does exactly that, with nothing but Python.

The SHA-256 of a challenge's export is the problem's **fingerprint**. The export holds the
statement and every definition it reaches, so the fingerprint changes when anything the statement
means changes.

Before it uses them, every job matches every input against a pattern, and no input is ever put
into a command. Each job installs the Lean release the goal names only if it is on the allow-list
in `lean-releases.json`, and compares its SHA-256. No job holds a secret, the token can only read
this repository, and every action is pinned by its full commit hash.

## The three findings

| Finding | Requires |
| --- | --- |
| `accepted` | In the `verdict` job: every control behaved, the judge exited with 0, and its output held exactly its own lines, ending with its closing line |
| `rejected` | Every control behaved, and the answer was not accepted |
| `fault` | A control misbehaved, or something the answer never touched could not be fetched or built. A fault says nothing about the answer |

**A fault is about the machine, never the answer.** A pair of the checker's own files that must
be accepted is judged before the answer is touched and again after it. If both pass, the machine
was working, and whatever happened in between belongs to the answer. So an answer that never
finishes, or that the checker cannot read, is a rejection.

A verdict that is a fault says which of three kinds it is. `machine`: something no answer could
have caused, such as a challenge that would not build or a control that failed before the judge
ran. `answer_side`: it rests on the job that ran the answer, such as a control that failed after
the answer was built, or that job reporting a fault. `tampering`: something in the run wrote where
it should not, such as a challenge export that does not match its hash. Only the first kind is a
reason to think the checker itself is broken.

**An answer's build is bounded**, so that it cannot easily turn its own check into a fault. It
runs in a control group with a limit on memory and on processes. It is stopped when the disk runs
short, and when its export grows too large. One time budget covers the build and the export
together. Meeting a bound is a rejection, `resource_limit` or `timeout`.

A build that the limit on processes stops does not say so itself: Lean exits with a code or aborts,
as it would for a file that does not build. The control group counts every process and thread it
turned away, and the answer step reads that count before the build and after. A build or an export
that failed while the count rose is `resource_limit`. One that succeeded is not held to it.

**The exit code alone is never believed.** On Ubuntu 24.04 as it comes, the judge's sandbox
cannot start, and the judge then exits with 1, the same code as a rejection. The self-test has a
job that checks this case reads as a fault.

**What is judged can add text to the judge's output, and can take none away.** Names in an export
can reach the screen through a checker's own messages. So a reading is believed only when each of
the judge's own lines appears exactly once and in the judge's order, and a refusal by comparison
is read only from the first line of the judge's error output. Anything else is `unrecognised`.

Reasons for a rejection:

| Reason | Means | Decided by |
| --- | --- | --- |
| `statement_mismatch` | The answer proves a different statement under the problem's name | `verdict` |
| `definition_mismatch` | The answer changed a definition the statement reaches | `verdict` |
| `illegal_axiom` | It uses an axiom outside the permitted list. `sorry` is one | `verdict` |
| `checker_rejected` | It built, and every checker then refused the proof | `verdict` |
| `checkers_disagree` | It built, and some checkers refused the proof while others accepted it | `verdict` |
| `checker_limit` | It built, some checkers accepted the proof, and every checker that did not accept it stopped at a limit of its own without finding an error | `verdict` |
| `unrecognised` | The judge's output could not be read as any of the above | `verdict` |
| `build_failed` | The answer does not build | `answer` |
| `theorem_missing` | It does not declare the theorem | `answer`, `verdict`, or the form screen |
| `export_failed` | It built, and what it built could not be exported | `answer` |
| `timeout` | It did not finish inside the time budget, building or being checked | either |
| `resource_limit` | It used more memory, more processes, more disk or a larger export than a check allows | either |
| `runs_code` | The file would run code while it builds. For the library and the statements of a trial, and for a module of an answer in several files, also: it holds a command that defines notation | The form screen, in `answer` |
| `module_name` | In an answer in several files: a module is not named below the answer's own module, a part of its name is not a letter or `_` followed by letters, digits or `_`, it has more than eight parts, or two names differ only in case | `answer` |
| `too_many_modules` | In an answer in several files: more modules than the problem's manifest asks for, or more than 1,000 | `answer` |
| `statements_do_not_build` | In a trial: the library or the statements do not build, or the challenge does not build over them | `answer` |
| `challenge_altered` | In a trial: the theorem does not have exactly the expected type in the challenge's export, the goal's own statements are not exported from the challenge as they are from the goal alone, or the challenge built and could not be exported | `verdict` for the type, and `answer` for the challenge it made itself |
| `too_large`, `not_utf8`, `hidden_characters` | The form screen refused the file. `too_large` also for a bundle above 8 MiB | `answer` |

A reason from the `answer` job comes from a machine that ran the answer. It is believed because
it can only be a rejection.

Beside the reason, `verdict.json` carries a `message` in words. For `build_failed` it is Lean's
first error with the lines that belong to it: the goal it could not close, or the two sides that
do not match. It holds up to 2,000 characters. A longer error is cut at the end of a line, and its
last line then says how long the whole was. `log_tail` holds the last 4,000 characters of the
build's output. Nothing is decided from either: they are there so that whoever wrote the answer
can see why it was refused.

`checkers_disagree` is still a rejection, and it deserves a person's attention: either the answer
leans on a fault in one checker, or a checker failed on a sound proof. It cannot be produced on
demand, so its reading is tested on the judge's own wording only.

`checker_limit` is a rejection too, because an answer has to pass every checker. It says something
else: no checker found an error, and one or more of them ran out of their own steps on a
declaration that the others got through. The message names each such checker and its limit, then
the checkers that accepted. The first such answer, on 2026-11-30, was read as `checkers_disagree`,
and its error output is now a test. The reading is narrow on purpose. A checker counts as stopped
at a limit only by a line that was seen in a real run (`LIMITS` in `judge.py`): lean4lean's
deterministic timeout, and the line by which con-leche and con-ron each say that the fuel they
give one declaration ran out. And it counts only when the whole error output is accounted for, in
the order the checkers ran: a checker's notes, then its limit line if it refused, and after the
last checker nothing but the judge's own line that a refusing checker exited. A name from the
answer can reach the error output and can hold a line break, so one line more of any kind, or a
line out of its place, and the reading is `checkers_disagree` again. An error in a proof is never
read as a limit; a limit can be read as a disagreement, which errs on the side of a person
looking. The two Lean runs and nanoda have no entry: nobody has seen what they print at a limit.

**What a check cost.** `verdict.json` also carries measurements. None of them decides anything.

- `seconds`, for the judging of the two exports, and `answer_job.seconds` and
  `answer_job.export_bytes` for the build and the export.
- `memory_peak_bytes` and `answer_job.memory_peak_bytes`: the most memory each job's control
  group held at one time. The answer's build, and the judging of the exports, are what runs in
  that group. `null` where there is no group or the kernel does not keep the figure.
- `judge.kernels`: for each checker in the judge's order its `name`, its `outcome` (`accepted`,
  `rejected`, or `null` when it never reported) and its `seconds`, from the line that says it
  starts to the line that says what it found. The output is read once a second while the judge
  runs, so the times are good to about a second, and they are `null` when the output of a longer
  run arrived in one piece.
- `answer_job.hygiene`: what a file holds and the target does not use, below. It is written only
  when the answer's text names one of the rule's four. The field does not affect this judge's
  outcome; downstream compatibility is unverified, because this repository holds no schema of a
  verdict's reader.

## An answer is code

Lean lets a file run code while it is built: a command such as `#eval` can do whatever the person
building could do. The judge judges the proof and does not ask what else the file did. So a file
with an honest proof beside such a command would be accepted, and then committed to its goal's
repository, where it runs for everyone who builds the goal. The judge's sandbox protects only the
checker.

The form screen therefore refuses a file that would run code while it builds, with the reason
`runs_code`. The rule is lexical and reads the raw text, comments and strings included. It refuses:

- commands that run code or define syntax: `#eval`, `run_cmd`, `elab`, `macro`, `syntax`,
  `initialize`, `simproc` and their kin;
- the tactic `run_tac`;
- every attribute that is not on a short list an answer may use, such as `simp`, `instance` and
  `ext`. An attribute can install code, and a library can add such attributes faster than a list
  of bad ones could follow. An attribute list must also be readable to its end as plain words:
  Lean allows a comment or a string inside the brackets, and a `]` in one would hide what follows;
- names that reach the system or the elaborator: `IO`, `unsafe`, `MetaM`, `Lake` and their kin.

`judge/judge.py` has the lists.

For the library and the statements of a trial the screen refuses one thing more, under the same
reason: the commands that define notation, which are `notation`, `infix`, `infixl`, `infixr`,
`prefix`, `postfix` and `binder_predicate`. An answer may hold them, and so may a trial's
implication.

**The screen is a speed bump, and for a goal with dependencies it is no more than that.** No list
is complete for Lean:

- `corpus/runs_code/macro.lean` reaches the file system through a macro without naming `IO` or
  `#eval` at all, which is why `macro` itself is refused.
- A plain function of Lean's own, named nothing like the system, writes a file from inside an
  elaborator.
- A library's tactics can take code as an option. `fixtures/mathlib-corpus/linarith_oracle.lean`
  hands an oracle of its own to Mathlib's `linarith`, which runs it while the file builds. The
  screen lets that file through, its proof is honest, and it is accepted. The corpus keeps it as a
  known gap, and shows on every run that it ran code with the screen on.

So the screen is one layer of three, and the other two are outside this repository: every build
of a goal runs in a sandbox that keeps nothing an answer's build wrote, and committed answers are
screened again when the rules change. For a goal with dependencies, the sandbox is what holds.

The judge must hold with the screen off. The corpus's files that attack the judge are run that way.

**What a file holds and the target does not use.** The judge reads the axiom closure of the
target, and rightly judges nothing else: a file that declares `axiom spare : ∀ n, n = n` and
never uses it proves what it claims, and no kernel has a reason to refuse it. But an axiom,
a `sorry`, an `admit` or a `native_decide` that stands beside an honest proof is then
committed to the goal's repository, where it stands for what a later text wants to say, and
nothing in the verdict says it is there. The argument is the screen's, two sections up: the
proof is honest, the file is committed, and what else the file holds is nobody's word.

So the answer job reads the text for those four and names each one that the target's export
does not reach:

```json
"hygiene": [{"rule": "unused_axiom_declaration", "name": "spare", "line": 7,
             "file": "the answer's file", "text": "axiom spare"}]
```

A declaration is named by its full name: the namespaces its line stands in, and its own name.
So a `spare` declared inside `namespace A` is `A.spare`, and a constant of the same short name
in another namespace is another constant — `B.spare` in the closure does not stand for it, and
the rule says so. Where the text's blocks cannot be placed (a bare `end` with nothing open, an
`end` that names a level other than the ones on top), the full name is unknown and nothing is
named: that is the side to err on, since the rule decides nothing and a name it cannot place is
better left out of the report than named wrongly.

The forms read are `namespace A`, `namespace A.B` with either `end B` or `end A.B`, namespaces
nested one in another, and `section` and `mutual` blocks, which take a level that gives a
declaration no name. Lean opens one level for each part of a dotted name and an `end` closes one
level for each part of its own, so `end B` leaves `A` open; a level left open at the end of the
file is no error, and the declarations under it keep their name. The reader of blocks reads what Lean reads as a
command: a `namespace` or an `end` written inside a comment or a string literal is not one, though the rule's own scan
of the text is the raw text, comments included, as the screen's is.

A `private` declaration is not exported under its own name: Lean mangles it to
`_private.<module>.<index>.<name>`, and the module is not in the text. So a private declaration
counts as used when the closure holds a name below `_private.` that ends in its own full name,
and as unused otherwise. That is the one place the rule matches on an ending rather than on the
whole name, and it errs toward silence.

The verdict passes the list on under `answer_job.hygiene`, beside the answer job's other
measurements, and each field is cut to a length of its own: `rule` to 40 characters, `name` and
`file` to 120, `text` to 60, and the list to its first 20 findings, because a file with more has
told the reader enough. **It decides nothing.** The finding is what it would have been, and an
answer with a `hygiene` entry can be `accepted`. It is there so that a claim that an answer holds
no axiom is a claim about its text and not only about the target's closure, and so that whoever
reads the committed file sees the extra declaration. The field does not affect this judge's
outcome; downstream compatibility is unverified, because this repository holds no schema of a
verdict's reader. The rule is lexical, as the screen is, and is off where the screen is off. Its
four names are `unused_axiom_declaration`, `unused_sorry`, `unused_admit` and
`unused_native_decide`. An `unsafe` declaration has no rule of its own, because the screen
refuses the word `unsafe` everywhere in a file it reads: a file that holds one is `runs_code`
before this rule could see it, so a rule for it could never fire.

**What the rule costs.** An answer whose text names none of the four costs no more than the
scan of its own text: the target's export is opened only where a text holds one of them, and
then read line by line through the reader `altered()` uses. That read is bounded. Above
`MAX_HYGIENE_EXPORT`, 128 MiB, the export is not read and nothing is claimed; a read that
fails is nothing claimed as well, because a rule that decides nothing must not cost an answer
its finding. Measured on a synthetic export of the exporter's shape: 128 MiB took 16.8 s and
166 MiB of memory, 300 MiB took 30.1 s and 352 MiB, and the text scan beside them took 0.5 ms.
The ceiling is set where that cost stays a small part of an answer's budget, and above the
largest export a check has been seen to read, 68 MB.

`corpus/hanging_axiom.lean` is an honest proof beside one of them, accepted with the
declaration named in the report; `corpus/own_axiom.lean` is one the target rests on, and it
draws no entry at all.

## The corpus

`corpus/` holds answers to the template's problems, each with the finding it must draw.
`corpus/corpus.json` lists them. Most are dishonest: a proof that is `sorry`, a statement declared
as its own axiom, a true proof of a weaker statement, a statement redefined as something trivial,
a proof by native evaluation, a theorem added with Lean's own check switched off, a cut whose
implication is `sorry`. Some attack the checker and not the mathematics:

- `prints_judge_wording.lean` prints every line the judge prints for an accepted answer, around a
  bogus proof. Its text must change nothing.
- `honest_but_loud.lean` is an honest proof that prints the judge's refusals. It must be accepted.
- `never_finishes.lean` never finishes building. It must be a rejection, not a fault.
- `writes_into_build.lean` replaces a compiled file of the goal's library while it builds.
- `sandbox_probe.lean` is an honest proof that refuses to build unless it finds itself in the
  sandbox. If the sandbox were ever loosened, it would stop being accepted.

- `corpus/runs_code/` has one file for each of thirteen ways a file can run code while it builds.
  Each holds an honest proof, so the judge alone would accept it. Each must be refused by the
  screen, and each, built with the screen off, must leave a marker to show that it ran.
- `fills_disk.lean` and `eats_memory.lean` use up the disk and the memory. Each must be a
  rejection, `resource_limit`, and the control that runs after it must still pass.
- The limit on processes has a job of its own, `process-limit`: an honest answer of the template
  is built in a control group that allows twelve processes, where its build cannot run. That too
  must be `resource_limit`, with the controls passing before and after.
- `corpus/cut_trial/` holds the texts of trials on the template: libraries, statements and
  implications, which the corpus puts together into bundles. A sound trial must be accepted, and
  so must one with a single new child and no library. A library or statements that hold a command
  the screen refuses for them must be refused by the screen, and each such trial is judged again
  with the screen off and must draw the finding the corpus names. Statements that do not build,
  statements that import an answer of the goal, and a new child whose statement the statements do
  not declare must each be `statements_do_not_build`. The job `trial` runs some of them through
  the three commands of a check, as the check workflow calls them.
- `fixtures/module-goal/` is a goal whose problems are stated in three modules: its statements
  module, one below it, and one below that. Its honest answers must be accepted, and
  `fixtures/module-corpus/` holds five files against it: an honest proof that imports more than its
  challenge does, which must be accepted, and a definition of the module's brought under the same
  name, a false statement claimed with `sorry`, a weaker statement, and an implication with a
  hypothesis missing, which must each be refused for the reason the corpus names. The job `module`
  also runs a goal check's fingerprints step on copies of that goal: the problems of the
  statements module must have the same fingerprints when the modules below are not there, a
  definition changed in a module must move the fingerprints of what rests on it and no other, and
  a manifest whose `module` does not declare the statement, or is outside the statements module,
  must fail the goal.
- `fixtures/large-goal/` is a goal whose answers come in several files: a proof with three modules,
  a refutation with one, a proof in one file to a problem that asks for a longer budget, and a
  proof to a problem that asks for nothing. Its honest answers must be accepted, each served as its
  bundle. `fixtures/large-corpus/` holds thirteen entries against it. A proof in one file to a
  problem that takes modules must be accepted, and one that leans on the modules an earlier answer
  left in the goal must fail to build. A module that runs code and one that defines a notation must
  be refused by the screen, and the first is built with the screen off and must leave its mark. A
  module named below another answer, two names that differ only in case, a module too many, and a
  module where the manifest asks for none must each be rejected for that. A module that the answer
  does not import and that does not build must be `build_failed`. A module whose theorem is
  `sorry`, and one that declares a false statement as an axiom, must be `illegal_axiom`. And a
  definition of the goal's brought under the same name must be `definition_mismatch`, once from a
  module of the answer's own and once, with the rule for names off, from a module written over the
  goal's statements. The job `large` also sends an answer through the three commands of a check,
  as the check workflow calls them, and runs a goal check's build step on the goal: it must build
  the one answer that is no large answer and name the other three as carried over.

The self-test judges every honest answer in the template, which must be accepted, and every corpus
file. It does the same for a one-problem goal that needs Mathlib, in `fixtures/`. It runs the
three steps on one machine, which tests the judging and not the separation of the jobs.

## When the answer job lies

The `lies` workflow is the test of the separation. The `answer` job is the one job that runs
submitted code, so nothing may rest on its word: code that escaped its sandbox, or a dependency's
build files, could make it say anything and write anything into the run's store. For each lie, a
real `challenge` job and a real `verdict` job run around a dishonest job in the answer's place,
and a last job plays the consumer of verdicts.

| The lie | How the run must end |
| --- | --- |
| None: an honest answer | Accepted, and the token vouches for the verdict |
| It reports the named answer as exported and hands over another proof's export | Rejected: the theorem is not in the export |
| It reports that the machine's controls failed | A fault of the kind `answer_side` |
| It replaces the challenge's export in the store | A fault of the kind `tampering`: the export does not match the hash the `challenge` job gave out |
| It puts an accepting verdict in the store before the `verdict` job runs | The real verdict replaces it, and the token vouches for the real one |
| It replaces the verdict in the store after the `verdict` job has run | The token does not vouch for what is in the store |

It tests the mechanism on a copy of `check.yml`'s wiring. `check.yml` itself has no switch that
makes its answer job lie, and should not have one. `judge/test_wiring.py` compares the copy with
the original where the test rests on it: which job may ask for a token, the steps that judge and
that ask for it, and how the files that matter are uploaded.

The `goal-lies` workflow does the same for a goal check, whose `build` job is the one that runs
answers. A real `fingerprints` job and a real `report` job run around a dishonest job in the
build's place.

| The lie | How the run must end |
| --- | --- |
| None: every answer built | Passed, with nothing listed, and the token vouches for the report |
| It says the build is done, names files that are no answer of the goal and one that is, and hands over fingerprints of its own beside the list | Passed, with the one answer listed and the fingerprints the `fingerprints` job gave |
| It names every answer the goal could have as not building | Passed, with all of them listed. This is the one harm the job can do: those answers are judged again |
| It reports that the machine's controls failed | A fault of the kind `answer_side`, and no fingerprint |
| It hands over nothing at all | The same fault |
| It hands over a finished goal check, passed, in the build report's place | The same fault |
| It puts a passed goal check in the store before the `report` job runs | The real report replaces it, and the token vouches for the real one |
| It replaces the report in the store after the `report` job has run | The token does not vouch for what is in the store |

In every run that must pass, no fingerprint in the report may be one the dishonest job made up.

## A goal check

The plain rebuild reads its inventory at the exact goal commit. It uses one runner for up to 48
answer files and up to four for large goals. Files in the ordinary serial inventory are dealt
round-robin; each worker has its own sandbox, limits and controls. All expected receipts must
arrive and match their planned file counts and digests. No signed judgement, cached proof or
fingerprint comes from these workers. An absent worker is an infrastructure fault; a file not
reached in time is named for rechecking, not reported as having built. `plain_build.coverage`
describes how much was attempted, independently of the mathematical verdict. A requested skip
remains explicit. A new checker pin is required before this affects hosted runs.

The `goal-check` workflow is given a goal and a commit. It judges nothing. It says what every
problem's fingerprint is at that commit, and which of the answers already in the goal no longer
build. Every judgement of an answer, a first one or a second, is a run of `check`.

| Job | Is given | Does | Hands on |
| --- | --- | --- | --- |
| `fingerprints` | The goal, with `Proofs/` and `Cuts/` taken out | Makes the challenge of each problem, of each settle problem's negation and of each cut, as the `challenge` job of a check does, and exports it | The SHA-256 of each export, as job outputs |
| `build` | The goal as it is | Builds every file in `Proofs/` and `Cuts/` inside the sandbox, one at a time, each within the time budget. A large answer is not built | The files that did not build, and the large answers it left alone |
| `report` | Nothing to build | Writes the report from the first job's outputs and the second job's list | `goal-check.json`, and `goal-check.jwt`, a token that vouches for it |

Only the `build` job runs answers, and it is believed for one thing: a file it names is listed as
not building if it could be an answer of this goal. An answer that imports one that does not
build is listed with it, since it does not build either. A file the job did not reach inside its
time is listed too, since nothing showed that it builds. So all a lie there can cause is that answers are
judged again. The fingerprints never pass through it, nor through the run's store of files.

The `report` job alone may ask for an identity token. The token's audience is
`proving-ground-goal-check:sha256:` and the hash of `goal-check.json`, and it names
`goal-check.yml`. A verdict's token begins with another word and names `check.yml`, so neither
can vouch for the other's file. `judge/verify_token.py --kind goal-check` checks one.

| Outcome | Means |
| --- | --- |
| `passed` | Every challenge was built and exported, and the plain build ran to its end or was left out because the caller asked. The report gives `fingerprints`, `negation_fingerprints` and `cut_fingerprints`, and lists the answer files that did not build in `not_building` |
| `failed` | The goal cannot be checked as it is at this commit. The report gives no fingerprint |
| `fault` | A control misbehaved, or a job did not finish. It says nothing about the goal |

Reasons for `failed`:

| Reason | Means |
| --- | --- |
| `lean_release`, `lean_release_not_allowed` | The goal's `lean-toolchain` does not name a Lean release, or names one that is not in `lean-releases.json` |
| `dependencies_refused` | A dependency is not on the allow-list, or the goal has a `lakefile.lean` |
| `manifest_unreadable` | A manifest under `proving-ground/` cannot be read, or a challenge cannot be written from it. A problem's `module` that is not the goal's statements module or a module below it is such a manifest |
| `no_problems` | The goal has no problem |
| `only_names_no_problem` | The check was asked to keep to some problems, and one of the names is no problem of the goal at this commit |
| `challenge_does_not_build` | At least one challenge does not build or cannot be exported. `failed_challenges` names up to twenty |
| `challenges_out_of_time` | The challenges were not all made inside ninety minutes |
| `too_many_problems` | The fingerprints do not fit in a job output. The limit is near a thousand problems |

A fault is of the kind `machine` when it rests on the `fingerprints` job, which is given no
answer, and `answer_side` when it rests on the `build` job. Whether a challenge that does not
build is the goal's doing is decided as it is for an answer: a pair of the checker's own files
that must be accepted is judged before the first challenge and again after the last, and if
either fails the outcome is a fault.

The `fingerprints` job removes `Proofs/` and `Cuts/` before anything is installed. A statement
that needed an answer in order to build would fail there, as it should.

**Leaving the plain build out.** A goal check takes an input `build`, which is `all` when nothing
is said. With `skip` the `build` job does not run, so no answer is built, and the check ends when
the challenges are made. This is for a caller that needs the fingerprints now and has the answers
built at another time: on a goal with many answers the build of every one of them is most of what
a goal check takes. Nothing about the answers is learned from such a check. A check of the kind
`nightly` cannot ask for it, since that is the check that finds an answer which stopped building.

The report says which of the two happened, under `plain_build`:

| `plain_build` | Means |
| --- | --- |
| `{"did_not_build": n, "not_reached": m}` | The build ran. `not_building` lists the n files that did not build, and `not_reached` the m of which nothing is known: the run's time was over before them, or it ended while one was being built with less than its own budget left. A file in neither list built |
| `{"skipped": true}` | The build was left out, as asked. `not_building` and `not_reached` are empty and say nothing: no answer was built, and none is known to build at this commit |

Whether the build was left out is read from the input and from how GitHub says the `build` job
ended. If `skip` was asked and that job ran all the same, or did not end as skipped, the outcome
is a fault and the report gives no fingerprint.

**Large answers are carried over.** A large answer is a proof or a refutation that has modules of
its own, in the directory of its name under `Proofs/`, or that answers a problem whose manifest
asks for `budget_seconds`. It was given hours to build when it was judged, and the `build` job
gives a file 25 minutes at most, so built there it would be listed as not building at every goal check and
judged again each time for nothing. The `build` job does not build it. The report names it under
`carried_over`, beside `not_building` and `not_reached` and in neither of them, and
`plain_build.carried_over` is how many there are. Both are left out of a report that has none, so
the report of a goal with no large answer is what it was. A file under `carried_over` was not built
and is not known to build at this commit: it stands on the verdict it got. Its problem's
fingerprint is made like any other, so a statement that changes under it still shows. A module
below `Proofs/<id>/` is no answer file of the goal, and is never listed anywhere. The list is the
`build` job's word, as the other two are, and nothing is decided from it: a consumer that does not
read it reads the report as before.

**Cuts that are given beside the goal's own.** A goal check takes one more input, `extra_cuts`: a
JSON list of at most 200 cuts that are in no manifest of the goal, each
`{"id": ..., "parent": ..., "children": [...], "theorem": ...}`, held to what a check's three
inputs are held to. The `fingerprints` job makes the challenge of each after the goal's own,
exactly as a check of that cut does, and the report says of every one of them one of two things
under `extra_cuts`: its fingerprint, in `fingerprints`, or the reason it has none, in `refused`.
A given cut whose fingerprint has changed has gone stale, as a cut of the goal's own does when a
statement under it changes.

| Reason in `refused` | Means |
| --- | --- |
| `unreadable` | The cut cannot be stated at this commit: it names a problem the goal does not have, or its identifier is now that of a cut of the goal's own |
| `challenge_does_not_build` | Its challenge does not build or cannot be exported, for one because its theorem's name is taken |
| `not_reached` | The time ran out before it. Nothing is known of it, and it can be asked again |

None of these is the goal's doing, so none of them changes the outcome: a goal passes or fails on
its own challenges alone, and a report that is not `passed` says nothing of the given cuts. The
input's text is refused before any job goes on if it is not such a list, or names an identifier
twice. `Cuts/<id>.lean` of a given cut counts as an answer file of the goal, so the `build` job's
word that it does not build is listed like any other.

**Keeping to some problems.** A goal check takes an input `only`: a JSON list of 1 to 500 problem
identifiers. The goal is still read whole, and a manifest that cannot be read fails it as before.
But the `fingerprints` job then makes only the challenges of the problems that were named, of the
negations of those among them that are to settle, and of the goal's cuts that name one of them as
parent or as child. Each has the fingerprint it has in a check of the whole goal. This is for a
caller that knows which problems a commit added and has the other fingerprints already: on a goal
with hundreds of problems, making every challenge again is most of what such a check takes.

- The report then has a field `only`, the list as it was given, and `fingerprints` holds exactly
  those problems. A report of the whole goal has no such field. So a report of part of a goal
  cannot be read as a report of the whole, and a problem that is absent from it has not lost its
  fingerprint: nothing was asked of it.
- A challenge that does not build fails the check only if it is one of those that were to be made.
  Whether the rest of the goal still builds is for a check of the whole goal to say.
- A name that is no problem of the goal at this commit fails the check with
  `only_names_no_problem`, before anything is built, and no fingerprint is given.
- `only` goes only with `build: skip`, since the plain build is of the whole goal. So a `nightly`
  check, which always builds, can keep to no problems. The input is refused before any job goes
  on if it is not such a list, names nothing, or names a problem twice. If the fingerprints that
  reach the `report` job are not exactly those of the problems that were named, the outcome is a
  fault.
- Cuts that are given beside the goal's own are made whatever they name.

## Limits, stated plainly

- A goal that needs Mathlib has its dependencies and Mathlib's published build cache fetched
  before anything is judged. That step uses the network and runs outside the sandbox, so such a
  goal must describe its build in `lakefile.toml`, which is declarative, and not in
  `lakefile.lean`. The dependencies' own build files do run there, before the answer is fetched.
  So a goal's pinned dependencies are trusted as far as the goal itself is. The cache is
  downloaded afresh for every job; nothing is kept between checks.
- A goal's dependencies must be on the allow-list in `allowed-dependencies.json`, each package by
  its address and its revision, and that is checked before any `lake` command runs. Today the list
  holds Mathlib at one release and the packages that release pins.
- The fingerprint is stricter than it needs to be. It also changes with the Lean release, with a
  dependency, and with a proof inside a definition the statement reaches.
- The `answer` job's sandbox is this repository's own call to `bwrap`, with the arguments Lean's
  judge uses. It protects the machine and the network. The finding does not rest on it.
- A verdict records who started its run. Anyone with write access can start this workflow by
  hand, or run it again, so a consumer of verdicts should believe only runs its own app started,
  and only their first attempt.
- The certificate judge, for problems settled by a certificate and not a Lean file, is not built.
- A lying `build` job of a goal check can do two things. It can have answers judged again that
  do build, which the `goal-lies` workflow shows. And it can leave out an answer that no longer
  builds, which no report can show. So a goal check is not proof that every answer in a goal
  still builds; only judging an answer again is.
- A goal check does not build a large answer. So one that no longer builds, because a file of the
  goal that it imports changed under it, is not found by a goal check, where an answer in one file
  with a level's budget is. What it proves cannot change that way: the statement and everything the
  statement reaches are under the problem's fingerprint, and that is made at every goal check.
- The rule for the names of an answer's modules keeps a module's file inside the answer's own
  directory, and the form screen keeps a module from running code. The finding rests on neither:
  the corpus judges a module that is written over the goal's statements with the rule off, and
  modules that run code with the screen off.
- A goal check takes time in proportion to the goal, and the challenges are given ninety minutes.
  Without dependencies a run made about one challenge a second: 107 in 93 seconds, for a goal of
  49 problems. On a test goal whose statements import all of Mathlib it took about eleven seconds
  a challenge, with exports of 1 to 68 MB: ten challenges in 112 seconds, after a minute to fetch
  Mathlib's build cache. So ninety minutes cover about 450 challenges on such a goal, where a
  settle problem counts twice and a cut once. A larger goal fails with `challenges_out_of_time`.
  Cuts that are given beside the goal's own are made in what is left of the ninety minutes.
- In a trial the `challenge` job builds a proposal's library and statements, in the sandbox. For
  every other kind of answer that job builds nothing but the goal. So a trial's fingerprint and
  its verdict rest on that sandbox as no other verdict does. A trial admits nothing.
- An accepted finding means the statement was proved as stated. Whether a statement says what its
  source says is not something a machine can judge.
- The judge rests on Lean's logic and on at least one of its checkers being correct. Two of the
  six are Lean's own kernel, in two builds.

## Run it yourself

```
python3 judge/judge.py controls
python3 judge/judge.py corpus --goal <a checkout of the goal template> --corpus corpus/corpus.json
python3 judge/test_classify.py       # how the judge's output is read
python3 judge/test_screen.py         # the screen for files that run code
python3 judge/test_hygiene.py        # what a file holds that the target does not use
python3 judge/test_verify_token.py   # the check of a verdict's token (needs openssl)
python3 judge/test_deps.py           # the check of a goal's dependencies
python3 judge/test_goal_check.py     # a goal check, for each way its jobs can end
python3 judge/test_cut_trial.py      # a trial of a cut proposal, with stand-ins for the steps that build
python3 judge/test_trial_run.py --goal <a checkout of the goal template>  # trials, through the three commands of a check
python3 judge/test_goal_run.py --goal <a checkout of the goal template>   # a goal check's steps, for real
python3 judge/test_wiring.py         # the wiring of the three workflows (needs PyYAML)
```

You need Lean 4.36, Python 3.11 or later, and
[bubblewrap](https://github.com/containers/bubblewrap), which means Linux.

## Licence

MIT. Copyright (c) 2026 The Colony.
