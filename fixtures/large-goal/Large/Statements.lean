namespace Large

/-- The sum of the numbers below `n`. -/
def below : Nat → Nat
  | 0 => 0
  | n + 1 => below n + n

abbrev sum.Statement : Prop := below 12 = 66

abbrev small.Statement : Prop := below 3 = 3

abbrev wrong.Statement : Prop := below 3 = 4

abbrev slow.Statement : Prop := below 5 = 10

end Large
