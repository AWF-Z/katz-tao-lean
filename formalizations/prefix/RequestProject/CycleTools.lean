module
public import RequestProject.Transport

/-!
# Leaf elimination with removed edges, cycle-rank bounds, and forest components

* `cycle_zero_elim`: a cycle vanishing on a set `F` of edges vanishes on every edge of `P`
  provided the edges of `P` can be eliminated leaf by leaf (each has an endpoint at which every
  other edge is in `F` or is an edge of `P` of smaller rank).
* `cycleRank_le_card`: if every cycle vanishing on `F` is zero, the cycle rank is at most `|F|`.
* `not_active_of_elim`: in any reachable state there is no counted event at a vertex all of
  whose edges are leaf-eliminable (e.g. a vertex of a forest component).
-/

@[expose] public section

namespace Forcing

open Submodule Module

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]

/-- Leaf elimination relative to a set `F` of edges on which the cycle is known to vanish. -/
def LeafElim (E : ι → Edge V) (F P : Set ι) (rk : ι → ℕ) : Prop :=
  ∀ k ∈ P, ∃ w, (((E k).src = w ∧ (E k).dst ≠ w) ∨ ((E k).dst = w ∧ (E k).src ≠ w)) ∧
    ∀ k', k' ≠ k → ((E k').src = w ∨ (E k').dst = w) → k' ∈ F ∨ (k' ∈ P ∧ rk k' < rk k)

lemma cycle_zero_elim (E : ι → Edge V) {y : ι → ℚ} (hy : y ∈ cycleSpace E) (F P : Set ι)
    (rk : ι → ℕ) (hF : ∀ k ∈ F, y k = 0) (h : LeafElim E F P rk) : ∀ k ∈ P, y k = 0 := by
  have key : ∀ n, ∀ k ∈ P, rk k = n → y k = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk hkn
      obtain ⟨w, hw, hoth⟩ := h k hk
      refine cycle_leaf E hy k w hw fun k' hne ht => ?_
      rcases hoth k' hne ht with h' | ⟨hP, hlt⟩
      · exact hF k' h'
      · exact ih (rk k') (hkn ▸ hlt) k' hP rfl
  exact fun k hk => key _ k hk rfl

/-- If every cycle vanishing on `F` is zero, the cycle rank is at most `|F|`. -/
lemma cycleRank_le_card (E : ι → Edge V) (F : Finset ι)
    (h : ∀ y ∈ cycleSpace E, (∀ k ∈ F, y k = 0) → y = 0) : cycleRank E ≤ F.card := by
  let L : cycleSpace E →ₗ[ℚ] (F → ℚ) :=
    { toFun := fun y k => (y : ι → ℚ) k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    rw [mem_bot]
    apply Subtype.ext
    apply h y y.2
    intro k hk
    exact congrFun hy ⟨k, hk⟩
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [cycleRank] using this

/-- Leaf elimination of all edges outside `F` bounds the cycle rank by `|F|`. -/
lemma cycleRank_le_of_elim (E : ι → Edge V) (F : Finset ι) (rk : ι → ℕ)
    (h : LeafElim E (F : Set ι) {k | k ∉ F} rk) : cycleRank E ≤ F.card := by
  apply cycleRank_le_card E F
  intro y hy hF
  funext k
  by_cases hk : k ∈ F
  · exact hF k hk
  · exact cycle_zero_elim E hy _ _ rk hF h k hk

omit [DecidableEq V] [Fintype ι] in
lemma reachState_GW (E : ι → Edge V) (R : List (V × ℚ × ℚ)) [DecidableEq V]
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (K : Set V) : ReachState E (GW E R K) K :=
  ⟨{n | n ∈ R}, fun n hn => hR n hn, rfl⟩

variable [Fintype V]

/-- **No counted event at a leaf-eliminable vertex.** -/
lemma not_active_of_elim (E : ι → Edge V) (hE : ∀ k, (E k).Proper) {S : Submodule ℚ (GRow V)}
    {K : Set V} (hS : ReachState E S K) (P : Set ι) (rk : ι → ℕ) (hP : LeafElim E ∅ P rk)
    (v : V) (hv : ∀ k, ((E k).src = v ∨ (E k).dst = v) → k ∈ P) :
    ¬ (gx v - gy v ∈ S ∧ gx v ∉ S) := by
  rintro ⟨hδ, hx⟩
  obtain ⟨y, hy, k, hk, hyk⟩ := active_meets_cycle E hE hS hδ hx
  have hy' : y ∈ cycleSpace E := cycleSpaceAvoid_anti E (Set.empty_subset K) hy
  exact hyk (cycle_zero_elim E hy' ∅ P rk (fun _ h => absurd h (Set.notMem_empty _)) hP k (hv k hk))


/-! ### Relabeling counted events at selected vertices -/

section RelabelP

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype V] [Fintype V']

lemma activeCountP_relabel (σ : V ≃ V') (p : V → Prop) (p' : V' → Prop)
    (hp : ∀ v, p' (σ v) ↔ p v) (ops : List (Op V)) :
    ∀ S : Submodule ℚ (GRow V),
      activeCountP p' (map (pushRow σ) S) (ops.map (Op.map σ)) = activeCountP p S ops := by
  classical
  induction ops with
  | nil => intro S; rfl
  | cons o os ih =>
    intro S
    simp only [List.map_cons, activeCountP, stepSpan_relabel, ih]
    congr 1
    cases o with
    | native => simp [IsActiveP, Op.map]
    | grant v =>
      have hiff : IsActiveP p' (map (pushRow σ) S) (Op.map σ (.grant v)) ↔
          IsActiveP p S (.grant v) := by
        simp only [IsActiveP, Op.map]
        rw [← pushRow_gx, ← pushRow_gy, ← map_sub, mem_map_relabel, mem_map_relabel, hp]
      by_cases h : IsActiveP p S (.grant v)
      · rw [if_pos (hiff.2 h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

omit [Fintype V] [Fintype V'] [DecidableEq V'] in
lemma activeCountP_true (p : V → Prop) (hp : ∀ v, p v) (ops : List (Op V)) :
    ∀ S : Submodule ℚ (GRow V), activeCountP p S ops = activeCount S ops := by
  classical
  induction ops with
  | nil => intro S; rfl
  | cons o os ih =>
    intro S
    simp only [activeCountP, activeCount, ih]
    congr 1
    cases o with
    | native => simp [IsActiveP, IsActive]
    | grant v => simp [IsActiveP, IsActive, hp v]

end RelabelP

/-! ### Recognizing a paired-slab edge span -/

section SlabSpan

variable {U : Type*} [DecidableEq U] [Fintype U]

omit [Fintype U] in
lemma vmatching_row (α β : U → ℚ) (u : U) :
    (⟨(true, u), (false, u), α u, β u⟩ : Edge (Bool × U)).row =
      ((embedRow true ∘ₗ vpForm α β - embedRow false ∘ₗ vpForm α β :
        (U → ℚ) →ₗ[ℚ] GRow (Bool × U)) (Pi.single u 1)) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, vpForm_single, embed_gsing]
  simp only [Edge.row, gsing]
  module

/-- A family consisting of matching edges `(true,u) — (false,u)` with forms `(α u, β u)` and of
lifted side edges spans exactly `VWpair α β` of the two side edge spans, provided every side edge
occurs and every pair with a nonzero form is matched. -/
lemma edgeSpan_eq_VWpair {ι ι0 ι1 : Type*} (E : ι → Edge (Bool × U)) (α β : U → ℚ)
    (E0 : ι0 → Edge U) (E1 : ι1 → Edge U)
    (h1 : ∀ k, (∃ u, E k = ⟨(true, u), (false, u), α u, β u⟩) ∨
      (∃ k0, E k = liftEdge false (E0 k0)) ∨ (∃ k1, E k = liftEdge true (E1 k1)))
    (h2 : ∀ k0, ∃ k, E k = liftEdge false (E0 k0))
    (h3 : ∀ k1, ∃ k, E k = liftEdge true (E1 k1))
    (h4 : ∀ u, (∃ k, E k = ⟨(true, u), (false, u), α u, β u⟩) ∨ (α u = 0 ∧ β u = 0)) :
    edgeSpan E = VWpair α β (fun s => cond s (edgeSpan E1) (edgeSpan E0)) := by
  apply le_antisymm
  · rw [edgeSpan, span_le]
    rintro _ ⟨k, rfl⟩
    change (E k).row ∈ _
    rcases h1 k with ⟨u, hu⟩ | ⟨k0, hk⟩ | ⟨k1, hk⟩
    · rw [hu, vmatching_row]
      exact VRung_le_VWpair α β _ ⟨_, rfl⟩
    · rw [hk, liftEdge_row]
      exact map_le_VWpair α β _ false (mem_map_of_mem (subset_span ⟨k0, rfl⟩))
    · rw [hk, liftEdge_row]
      exact map_le_VWpair α β _ true (mem_map_of_mem (subset_span ⟨k1, rfl⟩))
  · refine sup_le (sup_le ?_ ?_) ?_
    · simp only [cond_false, edgeSpan, map_span, span_le]
      rintro _ ⟨_, ⟨k0, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := h2 k0
      exact subset_span ⟨k, by show (E k).row = _; rw [hk, liftEdge_row]⟩
    · simp only [cond_true, edgeSpan, map_span, span_le]
      rintro _ ⟨_, ⟨k1, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := h3 k1
      exact subset_span ⟨k, by show (E k).row = _; rw [hk, liftEdge_row]⟩
    · rintro _ ⟨ρ, rfl⟩
      rw [pi_eq_sum_univ ρ, map_sum]
      refine sum_mem fun u _ => ?_
      rw [map_smul]
      refine smul_mem _ _ ?_
      have : (fun j : U => if u = j then (1 : ℚ) else 0) = Pi.single u 1 := by
        funext j; simp [Pi.single_apply, eq_comm]
      rw [this, ← vmatching_row]
      rcases h4 u with ⟨k, hk⟩ | ⟨ha, hb⟩
      · rw [← hk]; exact subset_span ⟨k, rfl⟩
      · have : (⟨(true, u), (false, u), α u, β u⟩ : Edge (Bool × U)).row = 0 := by
          simp [Edge.row, ha, hb]
        rw [this]; exact zero_mem _

end SlabSpan

end Forcing
