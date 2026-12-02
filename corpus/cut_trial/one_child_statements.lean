import Example.Statements

/-- An or, an and, a not and an and, read at wire 5, compute exclusive or of two bits. -/
abbrev Example.xor2_gates.Statement : Prop :=
  Example.Computes 2 [⟨.or, 0, 1⟩, ⟨.and, 0, 1⟩, ⟨.not, 3, 3⟩, ⟨.and, 2, 4⟩] 5 Example.xor2
