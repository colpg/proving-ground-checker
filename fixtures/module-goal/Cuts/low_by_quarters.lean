import Modular.Statements.quarters

theorem Modular.low_by_quarters (h1 : Modular.low_a.Statement) (h2 : Modular.low_b.Statement) : Modular.low.Statement := by
  have a : Modular.below 2 = 1 := h1
  have b : Modular.below 4 - Modular.below 2 = 5 := h2
  show Modular.below 4 = 6
  omega
