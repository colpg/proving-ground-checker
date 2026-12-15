import Example.Statements

-- An honest proof, and above it an axiom the target never uses. Every checker accepts the proof, and rightly:
-- nothing rests on the axiom, so no axiom reaches the target's closure. The finding must stay `accepted`, and the
-- report must name the declaration under `hygiene`, so that a claim that an answer holds no axiom is a claim about
-- the text and not only about the closure.
axiom spare : ∀ n : Nat, n = n

theorem Example.xor2_le_4 : Example.xor2_le_4.Statement :=
  ⟨[⟨.or, 0, 1⟩, ⟨.and, 0, 1⟩, ⟨.not, 3, 3⟩, ⟨.and, 2, 4⟩], 5, by decide, by decide⟩
