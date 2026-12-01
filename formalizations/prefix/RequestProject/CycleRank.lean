module
public import RequestProject.Graph

/-!
# Cycle rank bounds the robust capacity of every proper-edge graph

The cycle space of an edge family `E : ι → Edge V` is the space of edge weightings
`y : ι → ℚ` whose signed sum at every vertex vanishes (`∂ y = 0`); its dimension is the cycle
rank (first Betti number) `|E| - |V| + #components`.  For a set `K` of known (deleted)
vertices, `cycleSpaceAvoid E K` consists of the cycles using no edge that touches `K`, i.e. the
cycle space of the induced graph on the unknown vertices.

Main results.

* `active_meets_cycle`: in any state reachable by proper singleton insertions and grants, a
  counted event at `v` produces a cycle of the current unknown induced graph using an edge at
  `v`.  (Proof: if not, an explicit potential argument perturbs a solution at `v` so that
  `x_v ≠ y_v`, contradicting `x_v - y_v ∈ S`.)
* `robustCapacity_cycleRank`: every proper-edge graph has robust capacity at most its cycle
  rank.
* `robustCapacity_forest`, `forest_no_active`: a graph with trivial cycle space (a forest) has
  robust capacity `0`; in every reachable state, `x_v - y_v ∈ S` implies `x_v ∈ S`.  This
  extends the path lemma of `RequestProject/PathLemma.lean` to arbitrary forests, robustly.
-/

@[expose] public section

namespace Forcing

open Submodule Module Matrix

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]

/-- Signed incidence of edge `k` at vertex `w`. -/
def incid (E : ι → Edge V) (k : ι) (w : V) : ℚ :=
  (if (E k).src = w then 1 else 0) - (if (E k).dst = w then 1 else 0)

/-- Edge `k` touches the vertex set `K`. -/
def Touches (E : ι → Edge V) (K : Set V) (k : ι) : Prop := (E k).src ∈ K ∨ (E k).dst ∈ K

/-- Cycles (`∂ y = 0`) using no edge that touches `K`: the cycle space of the graph induced on
the complement of `K`. -/
def cycleSpaceAvoid (E : ι → Edge V) (K : Set V) : Submodule ℚ (ι → ℚ) where
  carrier := {y | (∀ w, ∑ k, y k * incid E k w = 0) ∧ ∀ k, Touches E K k → y k = 0}
  add_mem' := by
    rintro y y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨fun w => ?_, fun k hk => ?_⟩
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1 w, h1' w, add_zero]
    · simp [h2 k hk, h2' k hk]
  zero_mem' := ⟨fun w => by simp, fun k _ => rfl⟩
  smul_mem' := by
    rintro t y ⟨h1, h2⟩
    refine ⟨fun w => ?_, fun k hk => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1 w, mul_zero]
    · simp [h2 k hk]

/-- The cycle space of the whole graph. -/
def cycleSpace (E : ι → Edge V) : Submodule ℚ (ι → ℚ) := cycleSpaceAvoid E ∅

/-- The cycle rank (first Betti number) of the graph. -/
noncomputable def cycleRank (E : ι → Edge V) : ℕ := finrank ℚ (cycleSpace E)

lemma cycleSpaceAvoid_anti (E : ι → Edge V) {K K' : Set V} (h : K ⊆ K') :
    cycleSpaceAvoid E K' ≤ cycleSpaceAvoid E K :=
  fun _ hy => ⟨hy.1, fun k hk => hy.2 k (hk.imp (fun h' => h h') (fun h' => h h'))⟩

lemma mem_cycleSpace_iff (E : ι → Edge V) (y : ι → ℚ) :
    y ∈ cycleSpace E ↔ ∀ w, ∑ k, y k * incid E k w = 0 := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, fun k hk => by simp [Touches] at hk⟩

/-- States reachable by proper singleton insertions and grants of the vertices of `K`. -/
def ReachState (E : ι → Edge V) (S : Submodule ℚ (GRow V)) (K : Set V) : Prop :=
  ∃ N : Set (V × ℚ × ℚ), (∀ n ∈ N, n.2.1 + n.2.2 ≠ 0) ∧
    S = span ℚ (Set.range (fun k => (E k).row) ∪ {f | ∃ n ∈ N, f = gsing n.1 n.2.1 n.2.2} ∪
      knownRows K)

omit [Fintype ι] in
lemma reachState_init (E : ι → Edge V) : ReachState E (edgeSpan E) ∅ :=
  ⟨∅, by simp, by simp [edgeSpan, knownRows]⟩

omit [Fintype ι] in
lemma reachState_step (E : ι → Edge V) {S : Submodule ℚ (GRow V)} {K : Set V}
    (h : ReachState E S K) (o : Op V) (ho : o.Proper) :
    ReachState E (stepSpan S o) (match o with | .native .. => K | .grant v => insert v K) := by
  obtain ⟨N, hN, rfl⟩ := h
  cases o with
  | native v a b =>
    refine ⟨insert (v, a, b) N, ?_, ?_⟩
    · rintro n (rfl | hn)
      · exact ho
      · exact hN n hn
    · simp only [stepSpan, ← span_union]
      congr 1
      ext f
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (((h | ⟨n, hn, rfl⟩) | h) | rfl)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨n, Or.inr hn, rfl⟩)
        · exact Or.inr h
        · exact Or.inl (Or.inr ⟨_, Or.inl rfl, rfl⟩)
      · rintro ((h | ⟨n, rfl | hn, rfl⟩) | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inr rfl
        · exact Or.inl (Or.inl (Or.inr ⟨n, hn, rfl⟩))
        · exact Or.inl (Or.inr h)
  | grant v =>
    refine ⟨N, hN, ?_⟩
    simp only [stepSpan, ← span_union]
    congr 1
    ext f
    simp only [knownRows, Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ((h | ⟨w, hw, h⟩) | h | h)
      · exact Or.inl h
      · exact Or.inr ⟨w, Or.inr hw, h⟩
      · exact Or.inr ⟨v, Or.inl rfl, Or.inl h⟩
      · exact Or.inr ⟨v, Or.inl rfl, Or.inr h⟩
    · rintro (h | ⟨w, rfl | hw, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr ⟨w, hw, h⟩)

variable [Fintype V]

/-- **Active events need a cycle.**  In a state reachable by proper singleton insertions and
grants of the vertices of `K`, if `x_v - y_v ∈ S` but `x_v ∉ S`, then some cycle of the graph
induced on the unknown vertices uses an edge at `v` with nonzero weight. -/
theorem active_meets_cycle (E : ι → Edge V) (hE : ∀ k, (E k).Proper) {S : Submodule ℚ (GRow V)}
    {K : Set V} (hS : ReachState E S K) {v : V} (hδ : gx v - gy v ∈ S) (hx : gx v ∉ S) :
    ∃ y ∈ cycleSpaceAvoid E K, ∃ k, ((E k).src = v ∨ (E k).dst = v) ∧ y k ≠ 0 := by
  classical
  obtain ⟨N, hN, rfl⟩ := hS
  by_contra H
  push_neg at H
  set G : Set (GRow V) := Set.range (fun k => (E k).row) ∪
    {f | ∃ n ∈ N, f = gsing n.1 n.2.1 n.2.2} ∪ knownRows K with hG
  obtain ⟨z, hz, hzv⟩ := exists_sep' G hx
  rw [gx_dot] at hzv
  have hzS : ∀ f ∈ span ℚ G, f ⬝ᵥ z = 0 := fun f hf => dot_eq_zero_of_mem_span' G z hz hf
  have htv : z (v, true) = z (v, false) := by
    have := hzS _ hδ
    rw [sub_dotProduct, gx_dot, gy_dot] at this
    linarith
  have hedge : ∀ k, (E k).a * (z ((E k).src, false) - z ((E k).dst, false)) +
      (E k).b * (z ((E k).src, true) - z ((E k).dst, true)) = 0 := fun k => by
    have := hz _ (Or.inl (Or.inl ⟨k, rfl⟩))
    rwa [edge_dot] at this
  have hnat : ∀ n ∈ N, n.2.1 * z (n.1, false) + n.2.2 * z (n.1, true) = 0 := fun n hn => by
    have := hz _ (Or.inl (Or.inr ⟨n, hn, rfl⟩))
    rwa [gsing_dot] at this
  have hknx : ∀ w ∈ K, z (w, false) = 0 := fun w hw => by
    have := hz (gx w) (Or.inr ⟨w, hw, Or.inl rfl⟩)
    rwa [gx_dot] at this
  have hkny : ∀ w ∈ K, z (w, true) = 0 := fun w hw => by
    have := hz (gy w) (Or.inr ⟨w, hw, Or.inr rfl⟩)
    rwa [gy_dot] at this
  set φ : ι → ℚ := fun k => (E k).a * z ((E k).src, false) + (E k).b * z ((E k).src, true)
    with hφ
  have hφdst : ∀ k, (E k).a * z ((E k).dst, false) + (E k).b * z ((E k).dst, true) = φ k := by
    intro k
    have := hedge k
    simp only [hφ]
    linarith
  have hφv : ∀ k, incid E k v ≠ 0 → φ k ≠ 0 := by
    intro k hk
    by_cases hs : (E k).src = v
    · have : φ k = ((E k).a + (E k).b) * z (v, false) := by
        simp only [hφ, hs, htv]; ring
      rw [this]
      exact mul_ne_zero (hE k) hzv
    · by_cases hd : (E k).dst = v
      · have : φ k = ((E k).a + (E k).b) * z (v, false) := by
          rw [← hφdst k, hd, htv]; ring
        rw [this]
        exact mul_ne_zero (hE k) hzv
      · simp [incid, hs, hd] at hk
  let B : (V → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun c k => if φ k ≠ 0 then c (E k).src - c (E k).dst else 0
      map_add' := by
        intro c c'
        funext k
        simp only [Pi.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro r c
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hB : ∀ c k, B c k = if φ k ≠ 0 then c (E k).src - c (E k).dst else 0 := fun _ _ => rfl
  set κv : ι → ℚ := fun k => if φ k ≠ 0 then -(E k).a * incid E k v / φ k else 0 with hκv
  have hκ : κv ∈ LinearMap.range B := by
    by_contra hκ
    have hκ' : κv ∉ span ℚ (LinearMap.range B : Set (ι → ℚ)) := by rwa [Submodule.span_eq]
    obtain ⟨y, hy, hyκ⟩ := exists_sep' _ hκ'
    set y' : ι → ℚ := fun k => if φ k ≠ 0 then y k else 0 with hy'def
    have hy' : y' ∈ cycleSpaceAvoid E K := by
      refine ⟨fun w => ?_, fun k hk => ?_⟩
      · have := hy (B (fun u => if u = w then 1 else 0)) ⟨_, rfl⟩
        rw [← this]
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hy'def, hB, incid]
        split_ifs <;> ring
      · simp only [hy'def]
        rw [if_neg]
        push_neg
        rcases hk with hk | hk
        · simp only [hφ]; rw [hknx _ hk, hkny _ hk]; ring
        · rw [← hφdst k, hknx _ hk, hkny _ hk]; ring
    apply hyκ
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hκv]
    split_ifs with hφk
    · by_cases hi : incid E k v = 0
      · simp [hi]
      · have hkv : (E k).src = v ∨ (E k).dst = v := by
          by_contra hh
          push_neg at hh
          simp [incid, hh.1, hh.2] at hi
        have := H y' hy' k hkv
        simp only [hy'def, if_pos hφk] at this
        simp [this]
    · simp
  obtain ⟨c, hc⟩ := hκ
  have hck : ∀ k, φ k ≠ 0 → c (E k).src - c (E k).dst = -(E k).a * incid E k v / φ k := by
    intro k hk
    have := congrFun hc k
    rw [hB, if_pos hk] at this
    simpa [hκv, hk] using this
  set z' : GRow V := fun p => c p.1 * z p + gx v p with hz'def
  have hgx : ∀ p : V × Bool, gx v p = if p.1 = v ∧ p.2 = false then 1 else 0 := by
    rintro ⟨w, bit⟩
    simp only [gx, Pi.single_apply, Prod.mk.injEq]
  have hz' : ∀ g ∈ G, g ⬝ᵥ z' = 0 := by
    intro g hg
    simp only [hG, Set.mem_union, Set.mem_range, Set.mem_setOf_eq, knownRows] at hg
    rcases hg with ((⟨k, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨w, hw, rfl | rfl⟩)
    · have hrow : (E k).row ⬝ᵥ z' = (c (E k).src - c (E k).dst) * φ k +
          (E k).a * incid E k v := by
        rw [edge_dot]
        simp only [hz'def, hgx, incid, and_true, Bool.true_eq_false, and_false, if_false,
          add_zero]
        have := hφdst k
        simp only [hφ] at this ⊢
        split_ifs <;> linear_combination (-(c (E k).dst)) * this
      rw [hrow]
      by_cases hk : φ k ≠ 0
      · rw [hck k hk]
        field_simp
        ring
      · push_neg at hk
        have : incid E k v = 0 := by
          by_contra hi
          exact hφv k hi hk
        rw [hk, this]
        ring
    · rw [gsing_dot]
      have hnv : n.1 ≠ v := by
        intro hv
        have := hnat n hn
        rw [hv, htv] at this
        have h2 : (n.2.1 + n.2.2) * z (v, false) = 0 := by linarith
        rcases mul_eq_zero.mp h2 with h | h
        · exact hN n hn h
        · exact hzv h
      simp only [hz'def, hgx, hnv, if_false, add_zero, and_true, Bool.true_eq_false,
        and_false]
      have := hnat n hn
      linear_combination (c n.1) * this
    · rw [gx_dot]
      have hwv : w ≠ v := fun h => hzv (h ▸ hknx w hw)
      simp [hz'def, hgx, hwv, hknx w hw]
    · rw [gy_dot]
      have hwv : w ≠ v := fun h => hzv (h ▸ hknx w hw)
      simp [hz'def, hgx, hwv, hkny w hw]
  have := dot_eq_zero_of_mem_span' G z' hz' hδ
  rw [sub_dotProduct, gx_dot, gy_dot] at this
  simp only [hz'def, hgx, and_true, if_true, and_false, Bool.true_eq_false, if_false,
    add_zero, htv] at this
  linarith

/-- Potential form: from any reachable state, the number of counted events is at most the
cycle rank of the graph induced on the currently unknown vertices. -/
theorem activeCount_le_cycleSpaceAvoid (E : ι → Edge V) (hE : ∀ k, (E k).Proper) :
    ∀ (ops : List (Op V)) (S : Submodule ℚ (GRow V)) (K : Set V), ReachState E S K →
      (∀ o ∈ ops, o.Proper) → activeCount S ops ≤ finrank ℚ (cycleSpaceAvoid E K) := by
  classical
  intro ops
  induction ops with
  | nil => intro S K _ _; simp [activeCount]
  | cons o os ih =>
    intro S K hS hops
    have ho := hops o (List.mem_cons_self ..)
    have hos : ∀ o' ∈ os, o'.Proper := fun o' h => hops o' (List.mem_cons_of_mem _ h)
    have hS' := reachState_step E hS o ho
    cases o with
    | native v a b =>
      dsimp only at hS'
      have := ih _ _ hS' hos
      simp only [activeCount, IsActive, if_false, zero_add]
      convert this using 2
    | grant v =>
      dsimp only at hS'
      have h1 := ih _ _ hS' hos
      have hmono := Submodule.finrank_mono (cycleSpaceAvoid_anti E (Set.subset_insert v K))
      simp only [activeCount]
      split_ifs with hact
      · obtain ⟨y, hy, k, hk, hyk⟩ := active_meets_cycle E hE hS hact.1 hact.2
        have hy' : y ∉ cycleSpaceAvoid E (insert v K) := by
          intro h
          apply hyk
          apply h.2 k
          rcases hk with hk | hk
          · exact Or.inl (hk ▸ Set.mem_insert v K)
          · exact Or.inr (hk ▸ Set.mem_insert v K)
        have hlt : cycleSpaceAvoid E (insert v K) < cycleSpaceAvoid E K :=
          lt_of_le_of_ne (cycleSpaceAvoid_anti E (Set.subset_insert v K))
            (fun h => hy' (h ▸ hy))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · omega

/-- **Cycle-rank capacity.**  Every proper-edge graph has robust capacity at most its cycle
rank: arbitrary proper singleton insertions and arbitrary grants never allow more counted
events than the cycle rank. -/
theorem robustCapacity_cycleRank (E : ι → Edge V) (hE : ∀ k, (E k).Proper) :
    RobustCapacity E (cycleRank E) := fun ops hops =>
  activeCount_le_cycleSpaceAvoid E hE ops _ _ (reachState_init E) hops

/-- **Forests have robust capacity `0`.** -/
theorem robustCapacity_forest (E : ι → Edge V) (hE : ∀ k, (E k).Proper)
    (hforest : cycleSpace E = ⊥) : RobustCapacity E 0 := by
  have := robustCapacity_cycleRank E hE
  rwa [cycleRank, hforest, finrank_bot] at this

omit [Fintype V] [Fintype ι] in
/-- Every robust run from the bare edge span is a reachable state. -/
lemma reachState_run (E : ι → Edge V) :
    ∀ (ops : List (Op V)) (S : Submodule ℚ (GRow V)) (K : Set V), ReachState E S K →
      (∀ o ∈ ops, o.Proper) → ∃ K', K ⊆ K' ∧ ReachState E (runSpan S ops) K' := by
  intro ops
  induction ops with
  | nil => intro S K h _; exact ⟨K, subset_rfl, h⟩
  | cons o os ih =>
    intro S K hS hops
    have hS' := reachState_step E hS o (hops o (List.mem_cons_self ..))
    obtain ⟨K', hK', h'⟩ := ih _ _ hS' (fun o' h => hops o' (List.mem_cons_of_mem _ h))
    refine ⟨K', ?_, h'⟩
    cases o with
    | native => exact hK'
    | grant v => exact (Set.subset_insert v K).trans hK'

/-- **Forest lemma** (robust generalization of the path lemma): on a forest with proper edge
labels, in every state reached by proper singleton insertions and grants, `x_v - y_v ∈ S`
implies `x_v ∈ S`. -/
theorem forest_no_active (E : ι → Edge V) (hE : ∀ k, (E k).Proper) (hforest : cycleSpace E = ⊥)
    (ops : List (Op V)) (hops : ∀ o ∈ ops, o.Proper) (v : V)
    (hδ : gx v - gy v ∈ runSpan (edgeSpan E) ops) : gx v ∈ runSpan (edgeSpan E) ops := by
  by_contra hx
  obtain ⟨K, -, hK⟩ := reachState_run E ops _ _ (reachState_init E) hops
  obtain ⟨y, hy, k, -, hyk⟩ := active_meets_cycle E hE hK hδ hx
  have : y ∈ cycleSpace E := cycleSpaceAvoid_anti E (Set.empty_subset K) hy
  rw [hforest, Submodule.mem_bot] at this
  exact hyk (by rw [this]; rfl)

omit [Fintype V] in
/-- A leaf criterion for cycles: if edge `k` has an endpoint `w` (not a loop there) at which
every other edge carries weight `0`, then `y k = 0`. -/
lemma cycle_leaf (E : ι → Edge V) {y : ι → ℚ} (hy : y ∈ cycleSpace E) (k : ι) (w : V)
    (hk : ((E k).src = w ∧ (E k).dst ≠ w) ∨ ((E k).dst = w ∧ (E k).src ≠ w))
    (hothers : ∀ k', k' ≠ k → ((E k').src = w ∨ (E k').dst = w) → y k' = 0) : y k = 0 := by
  have h := hy.1 w
  rw [Finset.sum_eq_single k] at h
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa [incid, h1, h2] using h
    · simpa [incid, h1, h2] using h
  · intro k' _ hk'
    by_cases ht : (E k').src = w ∨ (E k').dst = w
    · rw [hothers k' hk' ht, zero_mul]
    · push_neg at ht
      simp [incid, ht.1, ht.2]
  · intro h'; exact absurd (Finset.mem_univ k) h'

omit [Fintype V] in
/-- **Leaf-elimination criterion for forests.**  If every edge `k` has an endpoint `w` (not a
loop there) such that every other edge at `w` has smaller rank, the cycle space is trivial. -/
theorem cycleSpace_eq_bot_of_rank (E : ι → Edge V) (rk : ι → ℕ)
    (h : ∀ k, ∃ w, (((E k).src = w ∧ (E k).dst ≠ w) ∨ ((E k).dst = w ∧ (E k).src ≠ w)) ∧
      ∀ k', k' ≠ k → ((E k').src = w ∨ (E k').dst = w) → rk k' < rk k) :
    cycleSpace E = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [mem_bot]
  have key : ∀ n, ∀ k, rk k = n → y k = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk
      obtain ⟨w, hw, hoth⟩ := h k
      exact cycle_leaf E hy k w hw fun k' hne ht => ih (rk k') (hk ▸ hoth k' hne ht) k' rfl
  funext k
  exact key _ k rfl

end Forcing
