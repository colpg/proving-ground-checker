import Proofs.sum.Lower
import Proofs.sum.Upper

theorem Large.Parts.whole : Large.below 12 = 66 := by
  have h : Large.below 12 = Large.below 6 + 51 := Large.Parts.upper
  rw [Large.Parts.lower] at h
  exact h
