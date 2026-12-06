A small goal whose answers come in several files, used only by this repository's self-test. It needs no library.

- `Large/Statements.lean` is the goal's statements module. Four problems are stated there: `sum`, `small`, `wrong` and `slow`.
- The manifest of `sum` has a table `[answer]` that asks for three modules. Its answer is `Proofs/sum.lean`, which imports `Proofs.sum.Join`; that module imports `Proofs.sum.Lower` and `Proofs.sum.Upper`. The three are in `Proofs/sum/`, the directory of the answer's name.
- The manifest of `wrong`, which is to settle, asks for one module. Its refutation is `Proofs/wrong_neg.lean`, with its module in `Proofs/wrong_neg/`.
- The manifest of `slow` asks for a budget of 1,800 seconds and for no module. Its answer is one file.
- The manifest of `small` asks for nothing.

So three of the four answers are large answers, which a goal check carries over and does not build: the two with modules, and the one to a problem that asks for a longer budget.
