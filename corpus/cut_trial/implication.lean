import Cuts.xor2_le_5_by_circuit.Statements

theorem ProvingGround.Cuts.xor2_le_5_by_circuit (h1 : Example.xor2_circuit.Statement) (h2 : Example.size_mono.Statement) :
    Example.xor2_le_5.Statement :=
  h2 2 Example.xor2 4 5 (by decide) ⟨Example.Trial.gates, 5, by decide, h1⟩
