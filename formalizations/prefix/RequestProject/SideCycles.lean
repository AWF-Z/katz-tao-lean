module
public import RequestProject.Prog22K

/-!
# Cycle ranks of the partial ladders, paths, and forest components of `[2,2,K]` programs

* `sideEdges_cycleRank_le`: a partial two-row ladder has cycle rank at most the number of cuts
  at which both rows have a contact (and `0` if the rungs are absent).
* `pathEdges_cycleRank`: a partial path is a forest.
* `no_active_forest_component`: if the first-axis direction and the second-axis direction `lb c`
  are absent, no vertex `(c, c1, i)` ever admits a counted event.
-/

@[expose] public section

namespace Forcing

namespace P22K

open Submodule Module

/-- Contacts of row `false` at cuts where row `true` also has a contact (and rungs exist). -/
def ladderF (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) {K : ℕ} :
    SIdx K → Bool
  | .inl _ => false
  | .inr p => !p.1 && (cont true p.2.val).isSome && rung.isSome

/-- Leaf-elimination rank: rung `i` has rank `2i`, contact at cut `i` has rank `2i+1`. -/
def ladderRk {K : ℕ} : SIdx K → ℕ
  | .inl i => 2 * i.val
  | .inr p => 2 * p.2.val + 1

/-- The number of cuts at which both rows of a partial ladder have a contact. -/
def bothCuts (cont : Bool → ℕ → Option (ℚ × ℚ)) (K : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin K => i.val + 1 < K ∧ (cont false i.val).isSome = true ∧
    (cont true i.val).isSome = true)).card

theorem sideEdges_cycleRank_le (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ))
    (K : ℕ) :
    cycleRank (sideEdges rung cont K) ≤
      (Finset.univ.filter (fun k : {k : SIdx K // SPresent rung cont k} =>
        ladderF rung cont k.1 = true)).card := by
  classical
  apply cycleRank_le_of_elim _ _ (fun k => ladderRk k.1)
  rintro ⟨k, hk⟩ -
  rcases k with i | ⟨c, i⟩
  · -- a rung
    have hr : rung.isSome = true := hk
    set c : Bool := !(decide (i.val + 1 < K ∧ (cont true i.val).isSome = true)) with hc
    refine ⟨(c, i), ?_, ?_⟩
    · cases hcv : c
      · right; exact ⟨rfl, by simp [sideEdges, sideEdgeOf]⟩
      · left; exact ⟨rfl, by simp [sideEdges, sideEdgeOf]⟩
    · rintro ⟨k', hk'⟩ hne hat
      rcases k' with j | ⟨c', j⟩
      · exfalso
        apply hne
        simp only [sideEdges, sideEdgeOf, Prod.mk.injEq] at hat
        have : j = i := by rcases hat with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        subst this; rfl
      · simp only [sideEdges, sideEdgeOf, Prod.mk.injEq] at hat
        rcases hat with ⟨hc', hj⟩ | ⟨hc', hj⟩
        · -- the contact of row `c` at cut `i`
          subst hc'; subst hj
          left
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, ladderF,
            hr, Bool.and_true]
          have hk'' : j.val + 1 < K ∧ (cont c j.val).isSome = true := hk'
          by_cases hcond : j.val + 1 < K ∧ (cont true j.val).isSome = true
          · have : c = false := by simp [hc, hcond]
            simp [this, hcond.2]
          · exfalso
            have : c = true := by simp [hc, hcond]
            rw [this] at hk''
            exact hcond hk''
        · -- a contact ending at `(c, i)`: cut `i - 1`
          have hj' : j.val + 1 < K := hk'.1
          have hv : j.val + 1 = i.val := by rw [← nxt_val hj', hj]
          by_cases hF : ladderF rung cont (.inr (c', j)) = true
          · left; simpa using hF
          · right
            refine ⟨by simpa using hF, ?_⟩
            simp only [ladderRk]
            omega
  · -- a contact `(c, i)`
    have hi : i.val + 1 < K := hk.1
    refine ⟨(c, i), Or.inl ⟨rfl, ?_⟩, ?_⟩
    · simp only [sideEdges, sideEdgeOf, ne_eq, Prod.mk.injEq, true_and]
      intro h
      have := nxt_val hi
      rw [h] at this
      omega
    · rintro ⟨k', hk'⟩ hne hat
      by_cases hF : ladderF rung cont k' = true
      · left; simpa using hF
      · right
        refine ⟨by simpa using hF, ?_⟩
        rcases k' with j | ⟨c', j⟩
        · simp only [sideEdges, sideEdgeOf, Prod.mk.injEq] at hat
          have : j = i := by rcases hat with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
          subst this
          simp only [ladderRk]
          omega
        · simp only [sideEdges, sideEdgeOf, Prod.mk.injEq] at hat
          rcases hat with ⟨hc', hj⟩ | ⟨hc', hj⟩
          · exfalso
            apply hne
            subst hc'; subst hj; rfl
          · have hj' : j.val + 1 < K := hk'.1
            have hv : j.val + 1 = i.val := by rw [← nxt_val hj', hj]
            simp only [ladderRk]
            omega

lemma card_ladderF_le (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) (K : ℕ) :
    (Finset.univ.filter (fun k : {k : SIdx K // SPresent rung cont k} =>
        ladderF rung cont k.1 = true)).card ≤ bothCuts cont K := by
  classical
  unfold bothCuts
  refine Finset.card_le_card_of_injOn (fun k => match k.1 with
    | .inl i => i
    | .inr p => p.2) ?_ ?_
  · rintro ⟨k, hk⟩ hkF
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hkF
    rcases k with i | ⟨c, i⟩
    · simp [ladderF] at hkF
    · simp only [ladderF, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hkF
      obtain ⟨⟨rfl, h1⟩, _⟩ := hkF
      have hk' : i.val + 1 < K ∧ (cont false i.val).isSome = true := hk
      simp [hk'.1, hk'.2, h1]
  · rintro ⟨k, hk⟩ hkF ⟨k', hk'⟩ hk'F heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hkF hk'F
    rcases k with i | ⟨c, i⟩
    · simp [ladderF] at hkF
    rcases k' with i' | ⟨c', i'⟩
    · simp [ladderF] at hk'F
    simp only [ladderF, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hkF hk'F
    obtain ⟨⟨rfl, _⟩, _⟩ := hkF
    obtain ⟨⟨rfl, _⟩, _⟩ := hk'F
    simp only at heq
    subst heq
    rfl

lemma card_ladderF_none (cont : Bool → ℕ → Option (ℚ × ℚ)) (K : ℕ) :
    (Finset.univ.filter (fun k : {k : SIdx K // SPresent none cont k} =>
        ladderF none cont k.1 = true)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨k, hk⟩ _
  rcases k with i | p <;> simp [ladderF]

/-- **Side capacity bound.**  A partial ladder has robust capacity at most the number of cuts
with contacts in both rows. -/
theorem sideEdges_capacity {rung : Option (ℚ × ℚ)} {cont : Bool → ℕ → Option (ℚ × ℚ)}
    (hr : LabOK rung) (hc : ∀ c i, LabOK (cont c i)) (K : ℕ) :
    RobustCapacity (sideEdges rung cont K) (bothCuts cont K) := by
  have h := robustCapacity_cycleRank _ (sideEdges_proper hr hc K)
  intro ops hops
  exact (h ops hops).trans ((sideEdges_cycleRank_le rung cont K).trans
    (card_ladderF_le rung cont K))

/-- A partial ladder without rungs (two paths) has robust capacity `0`. -/
theorem sideEdges_capacity_none {cont : Bool → ℕ → Option (ℚ × ℚ)}
    (hc : ∀ c i, LabOK (cont c i)) (K : ℕ) : RobustCapacity (sideEdges none cont K) 0 := by
  have h := robustCapacity_cycleRank _ (sideEdges_proper (rung := none) trivial hc K)
  intro ops hops
  have := (h ops hops).trans (sideEdges_cycleRank_le none cont K)
  rwa [card_ladderF_none] at this

/-- A partial path has robust capacity `0`. -/
theorem pathEdges_capacity {cont : ℕ → Option (ℚ × ℚ)} (hc : ∀ i, LabOK (cont i)) (K : ℕ) :
    RobustCapacity (pathEdges cont K) 0 := by
  classical
  have h := robustCapacity_cycleRank _ (pathEdges_proper hc K)
  have hrank : cycleRank (pathEdges cont K) ≤ (∅ : Finset {i : Fin K // PPresent cont i}).card := by
    apply cycleRank_le_of_elim _ _ (fun k => k.1.val)
    rintro ⟨i, hi⟩ _
    have hi' : i.val + 1 < K := hi.1
    refine ⟨i, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · simp only [pathEdges, ne_eq]
      intro h
      have := nxt_val hi'
      rw [h] at this
      omega
    · rintro ⟨j, hj⟩ hne hat
      right
      refine ⟨by simp, ?_⟩
      simp only [pathEdges] at hat
      rcases hat with h | h
      · exact absurd (Subtype.ext h) hne
      · have := nxt_val hj.1
        rw [h] at this
        simp only
        omega
  intro ops hops
  have := (h ops hops).trans hrank
  simpa using this

/-! ### Forest components of the whole program -/

/-- Rank for eliminating final-axis edges: the cut index. -/
def finalRk {K : ℕ} : EIdx K → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr p) => p.2.2.val

/-- The final-axis edges with first coordinate `c`. -/
def finalAt {K : ℕ} (c : Bool) : EIdx K → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr p) => p.1 = c

/-- If the first-axis direction and the second-axis direction `lb c` are absent, the final-axis
edges at `c` form a leaf-eliminable family. -/
lemma leafElim_component (L : Labels) (K : ℕ) (hla : L.la = none) (c : Bool)
    (hlb : L.lb c = none) :
    LeafElim (edges L K) ∅ {k | finalAt c k.1} (fun k => finalRk k.1) := by
  rintro ⟨k, hk⟩ hkc
  rcases k with p | p | ⟨c0, c1, i⟩
  · exact absurd hkc (by simp [finalAt])
  · exact absurd hkc (by simp [finalAt])
  have hc0 : c0 = c := hkc
  have hi : i.val + 1 < K := hk.1
  refine ⟨(c0, c1, i), Or.inl ⟨rfl, ?_⟩, ?_⟩
  · simp only [edges, edgeOf, ne_eq, Prod.mk.injEq, true_and]
    intro h
    have := nxt_val hi
    rw [h] at this
    omega
  · rintro ⟨k', hk'⟩ hne hat
    right
    rcases k' with ⟨c1', j⟩ | ⟨c0', j⟩ | ⟨c0', c1', j⟩
    · exfalso
      have : L.la.isSome = true := hk'
      simp [hla] at this
    · exfalso
      simp only [edges, edgeOf, Prod.mk.injEq] at hat
      have hc0' : c0' = c0 := by rcases hat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have : (L.lb c0').isSome = true := hk'
      rw [hc0', hc0, hlb] at this
      simp at this
    · simp only [edges, edgeOf, Prod.mk.injEq] at hat
      rcases hat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact absurd (by subst h1; subst h2; subst h3; rfl) hne
      · refine ⟨by simp only [Set.mem_setOf_eq, finalAt]; rw [h1, hc0], ?_⟩
        have hj : j.val + 1 < K := hk'.1
        have := nxt_val hj
        rw [h3] at this
        change j.val < i.val
        omega

/-- **No counted event in a forest component**: with the first-axis direction and `lb c`
absent, no reachable state admits a counted event at a vertex `(c, c1, i)`. -/
theorem no_active_forest_component {L : Labels} (hL : L.Allowed) (K : ℕ) (hla : L.la = none)
    (c : Bool) (hlb : L.lb c = none) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (K' : Set (Vx K)) (v : Vx K) (hv : v.1 = c) :
    ¬ (gx v - gy v ∈ GW (edges L K) R K' ∧ gx v ∉ GW (edges L K) R K') := by
  apply not_active_of_elim (edges L K) (edges_proper hL K) (reachState_GW _ R hR K') _ _
    (leafElim_component L K hla c hlb) v
  rintro ⟨k, hk⟩ hat
  obtain ⟨c0, c1, i⟩ := v
  simp only at hv
  subst hv
  rcases k with ⟨c1', j⟩ | ⟨c0', j⟩ | ⟨c0', c1', j⟩
  · exfalso
    have : L.la.isSome = true := hk
    simp [hla] at this
  · exfalso
    simp only [edges, edgeOf, Prod.mk.injEq] at hat
    have hc0' : c0' = c0 := by rcases hat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    have : (L.lb c0').isSome = true := hk
    rw [hc0', hlb] at this
    simp at this
  · simp only [edges, edgeOf, Prod.mk.injEq] at hat
    simp only [Set.mem_setOf_eq, finalAt]
    rcases hat with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

end P22K

end Forcing
