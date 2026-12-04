namespace Modular

/-- The sum of the numbers below `n`. -/
def below : Nat → Nat
  | 0 => 0
  | n + 1 => below n + n

abbrev root.Statement : Prop := below 8 = 28

abbrev plain.Statement : Prop := below 3 = 3

abbrev wrong.Statement : Prop := below 3 = 4

end Modular
