import Cuts.xor2_le_4_by_gates.Statements

theorem ProvingGround.Cuts.xor2_le_4_by_gates (h1 : Example.xor2_gates.Statement) : Example.xor2_le_4.Statement :=
  ⟨[⟨.or, 0, 1⟩, ⟨.and, 0, 1⟩, ⟨.not, 3, 3⟩, ⟨.and, 2, 4⟩], 5, by decide, h1⟩
