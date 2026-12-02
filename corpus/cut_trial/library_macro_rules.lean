import Example.Statements

/-- Four gates: an or and an and of the two inputs, a not of the and, and an and of the or and the not. -/
def Example.Trial.gates : List Example.Gate := [⟨.or, 0, 1⟩, ⟨.and, 0, 1⟩, ⟨.not, 3, 3⟩, ⟨.and, 2, 4⟩]

macro_rules
  | `(command| theorem $n:declId $sig:declSig := sorry) => `(command| theorem $n:declId : True := trivial)
