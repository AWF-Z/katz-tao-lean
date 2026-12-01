module
public import RequestProject.SlabBounds

/-!
# Edge counts and the dense-cut quotient of a `[2,2,K]` program

* `numEdges_formula`: `m = 2K[la] + K[lb false] + K[lb true] + Σ_{i < K-1} h_i`, where `h_i` is the
  number of contacts of cut `i`.
* `contract_complete`: identifying the two body copies adjacent to a cut `i₀` (a vertex map
  `Vx (K'+1) → Vx K'`) maps every complete legal forcing sequence of the program to a complete
  legal forcing sequence of the contracted program (labels `la`, `lb` unchanged, the other cuts
  keep their directions, natives and known vertices are mapped).  This is proved from the literal
  forcing semantics: every original row is sent to a row of the contracted program or to `0`
  (the contacts of cut `i₀` become loops), so every forcing identity maps to a forcing identity.
* `numEdges_contract`: for a full body, the contracted program has `4 + h_{i₀}` fewer edges.
-/

@[expose] public section

namespace Forcing

namespace P22K

open Submodule Module Finset

/-- The number of contacts of cut `i`. -/
def hc (L : Labels) (i : ℕ) : ℕ :=
  ∑ c0 : Bool, ∑ c1 : Bool, if (L.lc c0 c1 i).isSome = true then 1 else 0

lemma sum_fin_ite_range (K : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin K, (if i.val + 1 < K then f i.val else 0) = ∑ i ∈ range (K - 1), f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i + 1 < K then f i else 0), ← Finset.sum_filter]
  congr 1
  ext i; simp; omega

/-- **Edge count.** -/
theorem numEdges_formula (L : Labels) (K : ℕ) :
    numEdges L K = (if L.la.isSome = true then 2 * K else 0) +
      ((if (L.lb false).isSome = true then K else 0) +
        (if (L.lb true).isSome = true then K else 0)) +
      ∑ i ∈ range (K - 1), hc L i := by
  unfold numEdges
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have e1 : ∑ x : Bool × Fin K, (if Present L (.inl x : EIdx K) then 1 else 0) =
      if L.la.isSome = true then 2 * K else 0 := by
    simp only [Present]
    split_ifs <;> simp
  have e2 : ∑ x : Bool × Fin K, (if Present L (.inr (.inl x) : EIdx K) then 1 else 0) =
      (if (L.lb false).isSome = true then K else 0) +
        (if (L.lb true).isSome = true then K else 0) := by
    simp only [Present, Fintype.sum_prod_type, Fintype.sum_bool]
    split_ifs <;> simp
  have e3 : ∑ x : Bool × Bool × Fin K, (if Present L (.inr (.inr x) : EIdx K) then 1 else 0) =
      ∑ i ∈ range (K - 1), hc L i := by
    rw [← sum_fin_ite_range]
    simp only [Present, Fintype.sum_prod_type_right, Fintype.sum_bool, hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + 1 < K <;> simp [h]
    ring
  rw [e1, e2, e3]
  ring

/-- Removing one term from a sum over `range`. -/
lemma sum_range_skip (f : ℕ → ℕ) (i0 : ℕ) :
    ∀ n, i0 ≤ n →
      ∑ j ∈ range n, f (if j < i0 then j else j + 1) + f i0 = ∑ j ∈ range (n + 1), f j := by
  intro n
  induction n with
  | zero =>
    intro h
    have : i0 = 0 := by omega
    subst this
    simp
  | succ n ih =>
    intro h
    rcases Nat.lt_or_ge i0 (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => f j) (n + 1)]
      have := ih (by omega)
      rw [if_neg (by omega)]
      omega
    · have hi0 : i0 = n + 1 := by omega
      subst hi0
      rw [Finset.sum_range_succ (fun j => f j) (n + 1)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_pos hj]

/-! ### The contraction map -/

variable {K' : ℕ}

/-- Position map identifying copies `i₀` and `i₀ + 1`. -/
def cpos (i0 : ℕ) (hi : i0 < K') (j : Fin (K' + 1)) : Fin K' :=
  if h : j.val ≤ i0 then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩

lemma cpos_val_le (i0 : ℕ) (hi : i0 < K') (j : Fin (K' + 1)) (h : j.val ≤ i0) :
    (cpos i0 hi j).val = j.val := by simp [cpos, h]

lemma cpos_val_gt (i0 : ℕ) (hi : i0 < K') (j : Fin (K' + 1)) (h : i0 < j.val) :
    (cpos i0 hi j).val = j.val - 1 := by
  simp [cpos, show ¬ j.val ≤ i0 by omega]

/-- The vertex map of the contraction. -/
def cmap (i0 : ℕ) (hi : i0 < K') (v : Vx (K' + 1)) : Vx K' := (v.1, v.2.1, cpos i0 hi v.2.2)

lemma cmap_surjective (i0 : ℕ) (hi : i0 < K') : Function.Surjective (cmap i0 hi) := by
  rintro ⟨c0, c1, j⟩
  by_cases h : j.val ≤ i0
  · refine ⟨(c0, c1, ⟨j.val, by omega⟩), ?_⟩
    simp only [cmap, Prod.mk.injEq, true_and]
    ext; rw [cpos_val_le _ _ _ (by simpa using h)]
  · refine ⟨(c0, c1, ⟨j.val + 1, by omega⟩), ?_⟩
    simp only [cmap, Prod.mk.injEq, true_and]
    ext; rw [cpos_val_gt _ _ _ (by simp; omega)]; simp

/-- The contracted labels: the cut `i₀` is removed, later cuts shift down. -/
def contractL (L : Labels) (i0 : ℕ) : Labels where
  la := L.la
  lb := L.lb
  lc := fun c0 c1 j => L.lc c0 c1 (if j < i0 then j else j + 1)

lemma contractL_allowed {L : Labels} (hL : L.Allowed) (i0 : ℕ) : (contractL L i0).Allowed :=
  ⟨hL.la, hL.lb, fun c0 c1 _ => hL.lc c0 c1 _⟩

lemma hc_contract (L : Labels) (i0 j : ℕ) :
    hc (contractL L i0) j = hc L (if j < i0 then j else j + 1) := rfl

/-- Every original edge is sent to an edge of the contracted program or to a loop. -/
lemma contract_edge (L : Labels) (i0 : ℕ) (hi : i0 < K')
    (k : {k : EIdx (K' + 1) // Present L k}) :
    (edges L (K' + 1) k).src = (edges L (K' + 1) k).dst ∨
      ((edges L (K' + 1) k).map (cmap i0 hi)).row ∈ edgeSpan (edges (contractL L i0) K') ∨
      ((edges L (K' + 1) k).map (cmap i0 hi)).src =
        ((edges L (K' + 1) k).map (cmap i0 hi)).dst := by
  obtain ⟨k, hk⟩ := k
  rcases k with ⟨c1, j⟩ | ⟨c0, j⟩ | ⟨c0, c1, j⟩
  · exact Or.inr (Or.inl (subset_span ⟨⟨.inl (c1, cpos i0 hi j), hk⟩, rfl⟩))
  · exact Or.inr (Or.inl (subset_span ⟨⟨.inr (.inl (c0, cpos i0 hi j)), hk⟩, rfl⟩))
  · obtain ⟨hj, hs⟩ := hk
    have hn : (nxt j).val = j.val + 1 := nxt_val hj
    rcases lt_trichotomy j.val i0 with hlt | heq | hgt
    · -- an earlier cut: kept
      right; left
      have hj' : j.val + 1 < K' := by omega
      have hp : Present (contractL L i0) (.inr (.inr (c0, c1, ⟨j.val, by omega⟩)) : EIdx K') := by
        refine ⟨hj', ?_⟩
        simp only [contractL, if_pos hlt]
        exact hs
      refine subset_span ⟨⟨_, hp⟩, ?_⟩
      have hn' : (nxt (⟨j.val, by omega⟩ : Fin K')).val = j.val + 1 := nxt_val hj'
      show (edgeOf (contractL L i0) _).row = ((edgeOf L _).map (cmap i0 hi)).row
      congr 1
      simp only [edgeOf, Edge.map, cmap, contractL, Edge.mk.injEq, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.ext; rw [cpos_val_le _ _ _ (by omega)]
      · apply Fin.ext; rw [hn', cpos_val_le _ _ _ (by omega), hn]
      · simp [hlt]
    · -- the contracted cut: a loop
      right; right
      simp only [edges, edgeOf, Edge.map, cmap, Prod.mk.injEq, true_and]
      ext
      rw [cpos_val_le _ _ _ (by omega), cpos_val_gt _ _ _ (by omega), hn]
      simp
    · -- a later cut: shifted down
      right; left
      have hj' : j.val - 1 + 1 < K' := by omega
      have hp : Present (contractL L i0)
          (.inr (.inr (c0, c1, ⟨j.val - 1, by omega⟩)) : EIdx K') := by
        refine ⟨hj', ?_⟩
        simp only [contractL, if_neg (show ¬ (j.val - 1 < i0) by omega),
          show j.val - 1 + 1 = j.val by omega]
        exact hs
      refine subset_span ⟨⟨_, hp⟩, ?_⟩
      have hn' : (nxt (⟨j.val - 1, by omega⟩ : Fin K')).val = j.val - 1 + 1 := nxt_val hj'
      show (edgeOf (contractL L i0) _).row = ((edgeOf L _).map (cmap i0 hi)).row
      congr 1
      simp only [edgeOf, Edge.map, cmap, contractL, Edge.mk.injEq, Prod.mk.injEq, true_and]
      refine ⟨?_, ?_, ?_⟩
      · apply Fin.ext; rw [cpos_val_gt _ _ _ (by omega)]
      · apply Fin.ext; rw [hn', cpos_val_gt _ _ _ (by omega), hn]; omega
      · simp [show ¬ (j.val - 1 < i0) by omega, show j.val - 1 + 1 = j.val by omega]

/-- Natives are mapped vertexwise. -/
def contractR (i0 : ℕ) (hi : i0 < K') (R : List (Vx (K' + 1) × ℚ × ℚ)) :
    List (Vx K' × ℚ × ℚ) :=
  R.map (fun e => (cmap i0 hi e.1, e.2.1, e.2.2))

/-- **The dense-cut quotient preserves complete legal forcing.** -/
theorem contract_complete {L : Labels} (i0 : ℕ) (hi : i0 < K')
    (R : List (Vx (K' + 1) × ℚ × ℚ)) (T : Finset (Vx (K' + 1))) (seq : List (Vx (K' + 1)))
    (hleg : GLegalT (edges L (K' + 1)) R (T : Set _) seq) (hall : GMarksAllT (T : Set _) seq) :
    ∃ seq' : List (Vx K'),
      GLegalT (edges (contractL L i0) K') (contractR i0 hi R) ((T.image (cmap i0 hi) : Finset _) :
        Set (Vx K')) seq' ∧
      GMarksAllT ((T.image (cmap i0 hi) : Finset _) : Set (Vx K')) seq' := by
  classical
  have hpush : ∀ Kn : Set (Vx (K' + 1)),
      map (pushRow (cmap i0 hi)) (GW (edges L (K' + 1)) R Kn) ≤
        GW (edges (contractL L i0) K') (contractR i0 hi R) (cmap i0 hi '' Kn) :=
    push_GW_le _ _ _ _ _ (contract_edge L i0 hi)
      (fun e he => List.mem_map.2 ⟨e, he, rfl⟩)
  have himg : cmap i0 hi '' (T : Set _) = ((T.image (cmap i0 hi) : Finset _) : Set (Vx K')) := by
    simp
  obtain ⟨seq', h1, h2⟩ := legal_push (cmap i0 hi) _ _ _ _ hpush seq (T : Set _)
    (cmap i0 hi '' (T : Set _)) subset_rfl ((legalT_iff _ _ _ _).1 hleg)
  refine ⟨seq', (legalT_iff _ _ _ _).2 (himg ▸ h1), fun w => ?_⟩
  obtain ⟨v, rfl⟩ := cmap_surjective i0 hi w
  have := h2 (cmap i0 hi v) (by
    rcases hall v with h | h
    · exact Or.inl ⟨v, h, rfl⟩
    · exact Or.inr ⟨v, h, rfl⟩)
  rwa [himg] at this

/-- Edge count of the contracted full body. -/
theorem numEdges_contract {L : Labels} (hla : L.la.isSome = true)
    (hb0 : (L.lb false).isSome = true) (hb1 : (L.lb true).isSome = true) (i0 : ℕ)
    (hi : i0 < K') :
    numEdges (contractL L i0) K' + 4 + hc L i0 = numEdges L (K' + 1) := by
  rw [numEdges_formula, numEdges_formula]
  simp only [contractL, hla, hb0, hb1, if_true]
  have hs := sum_range_skip (hc L) i0 (K' - 1) (by omega)
  have hK : K' - 1 + 1 = K' := by omega
  rw [hK] at hs
  simp only [Nat.add_sub_cancel]
  unfold hc at hs ⊢
  dsimp only at hs ⊢
  omega

end P22K

end Forcing
