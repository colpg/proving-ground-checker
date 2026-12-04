import Modular.Statements.halves

theorem Modular.root_by_halves (h1 : Modular.low.Statement) (h2 : Modular.high.Statement) : Modular.root.Statement := by
  have low : Modular.below 4 = 6 := h1
  have high : Modular.below 8 - Modular.below 4 = 22 := h2
  show Modular.below 8 = 28
  omega
