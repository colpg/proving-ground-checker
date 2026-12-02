import Cuts.xor2_le_5_by_circuit.Library

local notation "g₄" => Example.Trial.gates

/-- The four gates of the library, read at wire 5, compute exclusive or of two bits. -/
abbrev Example.xor2_circuit.Statement : Prop := Example.Computes 2 g₄ 5 Example.xor2
