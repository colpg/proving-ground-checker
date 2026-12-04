A small goal whose cuts brought statements in modules of their own, used only by this repository's self-test. It needs no library.

- `Modular/Statements.lean` is the goal's statements module. Three problems are stated there: `root`, `plain` and `wrong`.
- `Modular/Statements/halves.lean` imports it and states `low`, `high` and `odd`, with a definition of its own, `between`. Their manifests name it as their `module`.
- `Modular/Statements/quarters.lean` imports `halves` and states `low_a` and `low_b`.
- `Modular.lean`, the root of the library, imports the statements module alone. So nothing but a challenge or an answer that imports one of the two other modules builds it.

The cut `root_by_halves` has its parent in the statements module and its children in `halves`. The cut `low_by_quarters` has its parent in `halves` and its children in `quarters`. The cut `root_by_plain_high` has one child in each.
