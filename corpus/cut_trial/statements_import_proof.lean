import Cuts.xor2_le_5_by_circuit.Library
import Proofs.xor2_le_4

/-- The four gates of the library, read at wire 5, compute exclusive or of two bits. -/
abbrev Example.xor2_circuit.Statement : Prop := Example.Computes 2 Example.Trial.gates 5 Example.xor2
