module
public import RequestProject.SideCycles

/-!
# The two matching bounds for a `[2,2,K]` program with an initial known set

Throughout, `pre` is the list of native insertions followed by the grants of the initially known
vertices `T`, so that `runSpan (edgeSpan E) pre = GW E R T` (`runSpan_pre`), and `post` is the
forcing sequence as grants.  `k = activeCount (GW E R T) post` is the number of counted
(rank-raising) forces.

* `axis0_bound` (first-axis matching, common form `la`, present):
  `2k + g₀ ≤ 2K + P₀ + P₁`, with `g₀` the number of first-axis pairs touched by `T` and `P_s` the
  counted events of the induced side-`s` process after `pre`.
* `axis1_bound` (second-axis matching, form `lb c0` depending on the pair, possibly partial):
  `2k_M + g₁ ≤ 2K + Q₀ + Q₁`, where `k_M` counts only the counted forces at vertices whose
  second-axis direction is present, and `g₁` counts second-axis pairs that are unmatched or
  touched by `T`.
* `side_inner_bound`: a side whose rungs are present satisfies `2 P + g ≤ K` (two-level matching
  bound), with `g` the rungs of that side touched by `T`.
-/

@[expose] public section

namespace Forcing

namespace P22K

open Submodule Module

variable {K : ℕ}

/-- The prefix operations: natives, then grants of the known vertices. -/
noncomputable def preOps (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K)) : List (Op (Vx K)) :=
  R.map (fun e => Op.native e.1 e.2.1 e.2.2) ++ T.toList.map Op.grant

lemma preOps_proper (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0)
    (T : Finset (Vx K)) : ∀ o ∈ preOps R T, o.Proper := by
  intro o ho
  simp only [preOps, List.mem_append, List.mem_map] at ho
  rcases ho with ⟨e, he, rfl⟩ | ⟨v, _, rfl⟩
  · exact hR e he
  · trivial

lemma post_proper (seq : List (Vx K)) : ∀ o ∈ seq.map Op.grant, o.Proper := by
  intro o ho
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 ho
  trivial

lemma grant_mem_preOps (R : List (Vx K × ℚ × ℚ)) {T : Finset (Vx K)} {v : Vx K} (hv : v ∈ T) :
    Op.grant v ∈ preOps R T := by
  simp [preOps, hv]

/-- Side spans for the first-axis split. -/
def S0 (L : Labels) (K : ℕ) : Bool → Submodule ℚ (GRow (Bool × Fin K)) :=
  fun s => cond s (edgeSpan (sideEdges (L.lb true) (L.lc true) K))
    (edgeSpan (sideEdges (L.lb false) (L.lc false) K))

lemma S0_eq (L : Labels) (K : ℕ) (s : Bool) :
    S0 L K s = edgeSpan (sideEdges (L.lb s) (L.lc s) K) := by
  cases s <;> rfl

/-- First-axis matching forms. -/
def a0 (L : Labels) : Bool × Fin K → ℚ := fun _ => (lf L.la).1
/-- First-axis matching forms. -/
def b0 (L : Labels) : Bool × Fin K → ℚ := fun _ => (lf L.la).2

/-- Side-`s` counted events of the induced first-axis process after `pre`. -/
noncomputable def P0 (L : Labels) (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K))
    (seq : List (Vx K)) (s : Bool) : ℕ :=
  activeCount (runSpan (S0 L K s) (vsideOps (a0 L) (b0 L) s (preOps R T)))
    (vsideOps (a0 L) (b0 L) s (seq.map Op.grant))

/-- First-axis pairs touched by `T`. -/
def g0 (T : Finset (Vx K)) : ℕ :=
  (Finset.univ.filter (fun u : Bool × Fin K => (false, u) ∈ T ∨ (true, u) ∈ T)).card

/-- **First-axis matching bound.** -/
theorem axis0_bound {L : Labels} (hL : L.Allowed) (hla : L.la.isSome = true)
    (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K)) (seq : List (Vx K)) :
    2 * activeCount (GW (edges L K) R (T : Set (Vx K))) (seq.map Op.grant) + g0 T ≤
      2 * K + P0 L R T seq false + P0 L R T seq true := by
  classical
  have hmatch : MatchOK (a0 L (K := K)) (b0 L) := fun _ => matchOK_of hL.la
  have hW : GW (edges L K) R (T : Set (Vx K)) =
      runSpan (VWpair (a0 L) (b0 L) (S0 L K)) (preOps R T) := by
    rw [← runSpan_pre, span_axis0]; rfl
  have hcomp := vslab_composition (a0 L) (b0 L) (S0 L K) (preOps R T) (seq.map Op.grant)
  rw [← hW, activeCountP_true (Matched (a0 L) (b0 L)) (fun v => lf_proper hL.la hla)] at hcomp
  have hsl : g0 T ≤ vslack (a0 L) (b0 L)
      (fun s => runSpan (S0 L K s) (vsideOps (a0 L) (b0 L) s (preOps R T))) := by
    apply card_le_finrank_of_singles
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    apply single_mem_VX hmatch
    right
    rcases hu with h | h
    · exact ⟨false, grant_mem_preOps R h⟩
    · exact ⟨true, grant_mem_preOps R h⟩
  have hcard : Fintype.card (Bool × Fin K) = 2 * K := by simp
  unfold P0
  omega

/-- Side spans for the second-axis split (after swapping). -/
def S1 (L : Labels) (K : ℕ) : Bool → Submodule ℚ (GRow (Bool × Fin K)) :=
  fun s => cond s (edgeSpan (sideEdges L.la (fun c0 => L.lc c0 true) K))
    (edgeSpan (sideEdges L.la (fun c0 => L.lc c0 false) K))

lemma S1_eq (L : Labels) (K : ℕ) (s : Bool) :
    S1 L K s = edgeSpan (sideEdges L.la (fun c0 => L.lc c0 s) K) := by
  cases s <;> rfl

/-- Second-axis matching forms (pair-dependent). -/
def a1 (L : Labels) : Bool × Fin K → ℚ := fun u => (lf (L.lb u.1)).1
/-- Second-axis matching forms (pair-dependent). -/
def b1 (L : Labels) : Bool × Fin K → ℚ := fun u => (lf (L.lb u.1)).2

/-- Side-`s` counted events of the induced second-axis process after `pre`. -/
noncomputable def P1 (L : Labels) (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K))
    (seq : List (Vx K)) (s : Bool) : ℕ :=
  activeCount (runSpan (S1 L K s) (vsideOps (a1 L) (b1 L) s ((preOps R T).map (Op.map (swapV K)))))
    (vsideOps (a1 L) (b1 L) s ((seq.map Op.grant).map (Op.map (swapV K))))

/-- Second-axis pairs that are unmatched or touched by `T`. -/
def g1 (L : Labels) (T : Finset (Vx K)) : ℕ :=
  (Finset.univ.filter (fun u : Bool × Fin K => L.lb u.1 = none ∨
    (u.1, false, u.2) ∈ T ∨ (u.1, true, u.2) ∈ T)).card

/-- **Second-axis (variable, possibly partial) matching bound.** -/
theorem axis1_bound {L : Labels} (hL : L.Allowed)
    (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K)) (seq : List (Vx K)) :
    2 * activeCountP (fun v : Vx K => (L.lb v.1).isSome = true)
        (GW (edges L K) R (T : Set (Vx K))) (seq.map Op.grant) + g1 L T ≤
      2 * K + P1 L R T seq false + P1 L R T seq true := by
  classical
  have hmatch : MatchOK (a1 L (K := K)) (b1 L) := fun u => matchOK_of (hL.lb u.1)
  have hW : map (pushRow (swapV K)) (GW (edges L K) R (T : Set (Vx K))) =
      runSpan (VWpair (a1 L) (b1 L) (S1 L K)) ((preOps R T).map (Op.map (swapV K))) := by
    rw [← runSpan_pre, ← runSpan_relabel, ← edgeSpan_relabel, span_axis1]; rfl
  have hp : ∀ v : Vx K, Matched (a1 L) (b1 L) (swapV K v) ↔ (L.lb v.1).isSome = true := by
    intro v
    simp only [Matched, a1, b1, swapV, Equiv.coe_fn_mk]
    constructor
    · intro h
      by_contra h'
      have : L.lb v.1 = none := by simpa using h'
      simp [this, lf] at h
    · intro h; exact lf_proper (hL.lb _) h
  have hrel := activeCountP_relabel (swapV K) _ _ hp (seq.map Op.grant)
    (GW (edges L K) R (T : Set (Vx K)))
  have hcomp := vslab_composition (a1 L) (b1 L) (S1 L K) ((preOps R T).map (Op.map (swapV K)))
    ((seq.map Op.grant).map (Op.map (swapV K)))
  rw [← hW, hrel] at hcomp
  have hsl : g1 L T ≤ vslack (a1 L) (b1 L)
      (fun s => runSpan (S1 L K s) (vsideOps (a1 L) (b1 L) s
        ((preOps R T).map (Op.map (swapV K))))) := by
    apply card_le_finrank_of_singles
    rintro ⟨c0, i⟩ hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    apply single_mem_VX hmatch
    rcases hu with h | h | h
    · left; simp [a1, b1, h, lf]
    · right
      refine ⟨false, ?_⟩
      have := List.mem_map_of_mem (f := Op.map (swapV K)) (grant_mem_preOps R h)
      simpa [Op.map, swapV] using this
    · right
      refine ⟨true, ?_⟩
      have := List.mem_map_of_mem (f := Op.map (swapV K)) (grant_mem_preOps R h)
      simpa [Op.map, swapV] using this
  have hcard : Fintype.card (Bool × Fin K) = 2 * K := by simp
  unfold P1
  omega

/-! ### Bounds for the side counts -/

lemma P0_le {L : Labels} (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (seq : List (Vx K)) (s : Bool) :
    P0 L R T seq s ≤ bothCuts (L.lc s) K := by
  unfold P0
  rw [S0_eq]
  exact side_post_le _ (sideEdges_capacity (hL.lb s) (hL.lc s) K) _ _ s _ _
    (preOps_proper R hR T) (post_proper seq)

lemma P0_none {L : Labels} (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (seq : List (Vx K)) (s : Bool)
    (hs : L.lb s = none) : P0 L R T seq s = 0 := by
  unfold P0
  rw [S0_eq, hs]
  exact Nat.le_zero.1 (side_post_le _ (sideEdges_capacity_none (hL.lc s) K) _ _ s _ _
    (preOps_proper R hR T) (post_proper seq))

lemma P1_le {L : Labels} (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (seq : List (Vx K)) (s : Bool) :
    P1 L R T seq s ≤ bothCuts (fun c0 => L.lc c0 s) K := by
  unfold P1
  rw [S1_eq]
  exact side_post_le _ (sideEdges_capacity hL.la (fun c0 i => hL.lc c0 s i) K) _ _ s _ _
    (fun o ho => by
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      exact Op.map_proper _ _ (preOps_proper R hR T o' ho'))
    (fun o ho => by
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      exact Op.map_proper _ _ (post_proper seq o' ho'))

lemma P1_none {L : Labels} (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (seq : List (Vx K)) (s : Bool)
    (hla : L.la = none) : P1 L R T seq s = 0 := by
  unfold P1
  rw [S1_eq, hla]
  exact Nat.le_zero.1 (side_post_le _ (sideEdges_capacity_none (fun c0 i => hL.lc c0 s i) K)
    _ _ s _ _
    (fun o ho => by
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      exact Op.map_proper _ _ (preOps_proper R hR T o' ho'))
    (fun o ho => by
      obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
      exact Op.map_proper _ _ (post_proper seq o' ho')))

/-- Rungs of side `c` touched by `T`. -/
def gside (T : Finset (Vx K)) (c : Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin K => (c, false, i) ∈ T ∨ (c, true, i) ∈ T)).card

/-- **Two-level matching bound** for a side whose rungs are present: the side is itself a
paired slab over two paths (forests), so `2 P + g ≤ K`. -/
theorem side_inner_bound {L : Labels} (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (seq : List (Vx K)) (c : Bool)
    (hc : (L.lb c).isSome = true) :
    2 * P0 L R T seq c + gside T c ≤ K := by
  classical
  set pre := vsideOps (a0 L) (b0 L) c (preOps R T) with hpre
  set post := vsideOps (a0 L) (b0 L) c (seq.map Op.grant) with hpost
  have hpre_p : ∀ o ∈ pre, o.Proper := vsideOps_proper _ _ c (preOps_proper R hR T)
  have hpost_p : ∀ o ∈ post, o.Proper := vsideOps_proper _ _ c (post_proper seq)
  set α : Fin K → ℚ := fun _ => (lf (L.lb c)).1
  set β : Fin K → ℚ := fun _ => (lf (L.lb c)).2
  set Sp : Bool → Submodule ℚ (GRow (Fin K)) :=
    fun c1 => cond c1 (edgeSpan (pathEdges (L.lc c true) K))
      (edgeSpan (pathEdges (L.lc c false) K))
  have hSp : ∀ c1, Sp c1 = edgeSpan (pathEdges (L.lc c c1) K) := by intro c1; cases c1 <;> rfl
  have hmatch : MatchOK α β := fun _ => matchOK_of (hL.lb c)
  have hS : S0 L K c = VWpair α β Sp := by rw [S0_eq, span_side]
  have hcomp := vslab_composition α β Sp pre post
  rw [← hS, activeCountP_true (Matched α β) (fun v => lf_proper (hL.lb c) hc)] at hcomp
  have hside : ∀ c1, activeCount (runSpan (Sp c1) (vsideOps α β c1 pre))
      (vsideOps α β c1 post) = 0 := by
    intro c1
    rw [hSp]
    exact Nat.le_zero.1 (side_post_le _ (pathEdges_capacity (hL.lc c c1) K) _ _ c1 _ _
      hpre_p hpost_p)
  have hsl : gside T c ≤ vslack α β (fun c1 => runSpan (Sp c1) (vsideOps α β c1 pre)) := by
    apply card_le_finrank_of_singles
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    apply single_mem_VX hmatch
    right
    rcases hi with h | h
    · refine ⟨false, ?_⟩
      simp only [hpre, vsideOps, List.mem_flatMap]
      exact ⟨_, grant_mem_preOps R h, by simp [vsideOp]⟩
    · refine ⟨true, ?_⟩
      simp only [hpre, vsideOps, List.mem_flatMap]
      exact ⟨_, grant_mem_preOps R h, by simp [vsideOp]⟩
  have hcard : Fintype.card (Fin K) = K := by simp
  have h0 := hside false
  have h1 := hside true
  have hP : P0 L R T seq c = activeCount (runSpan (S0 L K c) pre) post := rfl
  omega

end P22K

end Forcing
