import ArithSoundness

/-!
When each source row has proper exposure on a block, reaching the block forces two linearly independent exposures.
-/

namespace Arith

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def ProperExposure (S : Finset V) (row : Row V) : Prop :=
  (exposure S row 0 = 0 ∧ exposure S row 1 = 0) ∨
    exposure S row 0 + exposure S row 1 ≠ 0

/-- The generic-row disjunction collapses to rank two for proper individual
    exposures. Atomic legal edge rows and singleton disclosures meet this
    condition; arbitrary linear combinations need not. -/
theorem subset_exposure_rank_two_of_proper
    {rows : I → Row V} {start finish : Set V}
    (t : Trace (ForcingStep rows) start finish) (S : Finset V)
    (hdisj : ∀ w ∈ S, w ∉ start) (hreach : ∃ v ∈ S, v ∈ finish)
    (hproper : ∀ i, ProperExposure S (rows i)) :
    ∃ i k, exposure S (rows i) 0 * exposure S (rows k) 1 -
      exposure S (rows i) 1 * exposure S (rows k) 0 ≠ 0 := by
  rcases subset_exposure_rank_two_or_disclosure t S hdisj hreach with h | ⟨hall, i, hi⟩
  · exact h
  · rcases hproper i with hz | hsum
    · exact False.elim (hi hz.1)
    · exact False.elim (hsum (hall i))

omit [Fintype V] [DecidableEq V] in
/-- A row using one proper direction with arbitrary common integer vertex
    weights has proper exposure on every block. Edge weights are +1 and -1 at the
    endpoints and singleton-disclosure weights are +1 at one vertex. -/
theorem properExposure_of_common_direction
    (S : Finset V) (row : Row V) (weights : V → ℤ) (qx qy : ℤ)
    (hlegal : qx + qy ≠ 0)
    (hx : ∀ v, row v 0 = weights v * qx)
    (hy : ∀ v, row v 1 = weights v * qy) :
    ProperExposure S row := by
  have hX : exposure S row 0 = (∑ w ∈ S, weights w) * qx := by
    simp [exposure, hx, Finset.sum_mul]
  have hY : exposure S row 1 = (∑ w ∈ S, weights w) * qy := by
    simp [exposure, hy, Finset.sum_mul]
  by_cases hzero : exposure S row 0 + exposure S row 1 = 0
  · left
    have hmul : (∑ w ∈ S, weights w) * (qx + qy) = 0 := by
      rw [hX, hY] at hzero
      nlinarith
    have hweight : (∑ w ∈ S, weights w) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hlegal
    constructor
    · rw [hX, hweight, zero_mul]
    · rw [hY, hweight, zero_mul]
  · exact Or.inr hzero

end Arith
