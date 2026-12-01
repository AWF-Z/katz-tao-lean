module
public import RequestProject.Contract22K

/-!
# Every legal `[2,2,K]` program has score at least `27/16`

For every `K`, every allowed (absent or proper) choice of prefix directions, every list `R` of
proper native rows (repetitions allowed, any vertices), every initially known set `T` and every
legal forcing sequence (literal semantics `GLegalT`) that marks all `4K` vertices,

  `27 (4K - |T|) ≤ 16 (m + r)`   (`main_22K`),

where `m` is the number of original edges and `r = |R|`.  Consequently the score
`(m + r)/(4K - |T|)` is at least `27/16` whenever `|T| < 4K` (`score_ge_27_16`), and no such
program has score `≤ 67/40` (`no_score_67_40`).

The proof splits according to the labels present:
* full four-edge body, sparse cuts: both matching bounds (`fullbody_sparse`, strict);
* full body, a cut with `≥ 3` contacts: the dense-cut quotient and induction on `K`
  (`fullbody`, strict);
* exactly one second-axis direction: first-axis bound plus the two-level bound
  (`case_one_lb`);
* first axis only, or second axis only: matching between forests (`case_la_only`,
  `case_lb_only`);
* no first axis and one second-axis direction: partial variable matching plus the forest
  component (`case_one_lb_no_la`);
* nothing but final-axis edges: a forest (`case_forest`).
-/

@[expose] public section

namespace Forcing

namespace P22K

open Submodule Module Finset

variable {K : ℕ}

/-! ### Counting identities -/

lemma bool_ne_iff (a b : Bool) : ¬ a = b ↔ a = !b := by cases a <;> cases b <;> decide

lemma card_split {U : Type*} [Fintype U] [DecidableEq U] (T : Finset (Bool × U)) :
    T.card = (univ.filter (fun u => (false, u) ∈ T ∨ (true, u) ∈ T)).card +
      (univ.filter (fun u => (false, u) ∈ T ∧ (true, u) ∈ T)).card := by
  have h1 : T.card = ∑ p : Bool × U, if p ∈ T then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext p; simp
  rw [h1, Fintype.sum_prod_type, Fintype.sum_bool, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases ha : (false, u) ∈ T <;> by_cases hb : (true, u) ∈ T <;> simp [ha, hb]

lemma card_filter_fst (c : Bool) (p : Fin K → Prop) [DecidablePred p] :
    (univ.filter (fun u : Bool × Fin K => u.1 = c ∧ p u.2)).card = (univ.filter p).card := by
  have e : (univ.filter (fun u : Bool × Fin K => u.1 = c ∧ p u.2)) =
      (univ.filter p).map ⟨fun i => (c, i), fun a b h => by simpa using h⟩ := by
    ext ⟨a, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨i, h, rfl, rfl⟩
    · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, hj⟩
  rw [e, Finset.card_map]

lemma card_fst_eq (c : Bool) : (univ.filter (fun u : Bool × Fin K => u.1 = c)).card = K := by
  have := card_filter_fst (K := K) c (fun _ => True)
  simpa using this

/-- Both endpoints of a body pair are known. -/
def s0all (T : Finset (Vx K)) : ℕ :=
  (univ.filter (fun u : Bool × Fin K => (false, u) ∈ T ∧ (true, u) ∈ T)).card

/-- Second-axis pairs touched by `T`. -/
def g1all (T : Finset (Vx K)) : ℕ :=
  (univ.filter (fun u : Bool × Fin K => (u.1, false, u.2) ∈ T ∨ (u.1, true, u.2) ∈ T)).card

/-- Second-axis pairs with both endpoints known. -/
def s1all (T : Finset (Vx K)) : ℕ :=
  (univ.filter (fun u : Bool × Fin K => (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card

lemma t_axis0 (T : Finset (Vx K)) : T.card = g0 T + s0all T := card_split T

lemma t_axis1 (T : Finset (Vx K)) : T.card = g1all T + s1all T := by
  have := card_split (T.map (swapV K).toEmbedding)
  rw [Finset.card_map] at this
  rw [this]
  simp only [Finset.mem_map_equiv]
  rfl

lemma card_T_le (T : Finset (Vx K)) : T.card ≤ 4 * K := by
  have := Finset.card_le_univ T
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
  omega

/-! ### The rank requirement -/

/-- A potential body edge with both endpoints known. -/
def bothKnown (T : Finset (Vx K)) : EIdx K → Prop
  | .inl p => (true, p.1, p.2) ∈ T ∧ (false, p.1, p.2) ∈ T
  | .inr (.inl p) => (p.1, true, p.2) ∈ T ∧ (p.1, false, p.2) ∈ T
  | .inr (.inr _) => False

instance (T : Finset (Vx K)) : DecidablePred (bothKnown T) := fun k => by
  rcases k with _ | _ | _ <;> unfold bothKnown <;> infer_instance

/-- **Rank requirement.**  `8K + s₀ + s₁ ≤ m + r + 2t + k`, where `s₀, s₁` count the present
first- and second-axis edges with both endpoints known and `k` the counted forces. -/
theorem rank_requirement (L : Labels) (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    8 * K + (univ.filter (fun u : Bool × Fin K => L.la.isSome = true ∧
        (false, u) ∈ T ∧ (true, u) ∈ T)).card +
      (univ.filter (fun u : Bool × Fin K => (L.lb u.1).isSome = true ∧
        (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card ≤
      numEdges L K + R.length + 2 * T.card +
        activeCount (GW (edges L K) R (T : Set (Vx K))) (seq.map Op.grant) := by
  classical
  set F : Finset {k : EIdx K // Present L k} := univ.filter (fun k => bothKnown T k.1)
  have hF : ∀ k ∈ F, (edges L K k).src ∈ T ∧ (edges L K k).dst ∈ T := by
    rintro ⟨k, hk⟩ hkF
    simp only [F, mem_filter, mem_univ, true_and] at hkF
    rcases k with p | p | p
    · exact ⟨hkF.1, hkF.2⟩
    · exact ⟨hkF.1, hkF.2⟩
    · exact hkF.elim
  have h := rank_count (edges L K) R T seq hleg hall F hF
  have hV : Fintype.card (Vx K) = 4 * K := by simp; ring
  have hFc : F.card = (univ.filter (fun k : EIdx K => Present L k ∧ bothKnown T k)).card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext k
    simp only [F, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨k', hk'⟩, hb, rfl⟩; exact ⟨hk', hb⟩
    · rintro ⟨hk, hb⟩; exact ⟨⟨k, hk⟩, hb, rfl⟩
  have hsplit : (univ.filter (fun k : EIdx K => Present L k ∧ bothKnown T k)).card =
      (univ.filter (fun u : Bool × Fin K => L.la.isSome = true ∧
        (false, u) ∈ T ∧ (true, u) ∈ T)).card +
      (univ.filter (fun u : Bool × Fin K => (L.lb u.1).isSome = true ∧
        (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [Present, bothKnown, and_false, if_false, Finset.sum_const_zero, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : L.la.isSome = true <;> by_cases h2 : (false, u) ∈ T <;>
        by_cases h3 : (true, u) ∈ T <;> simp [h1, h2, h3]
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : (L.lb u.1).isSome = true <;> by_cases h2 : (u.1, false, u.2) ∈ T <;>
        by_cases h3 : (u.1, true, u.2) ∈ T <;> simp [h1, h2, h3]
  unfold numEdges
  omega

/-! ### Case: full body, sparse cuts -/

lemma sparse_cut (a b c d : Bool)
    (h : (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
      (if d then 1 else 0) ≤ 2) :
    (if a && b then 1 else 0) + (if c && d then 1 else 0) + (if a && c then 1 else 0) +
      (if b && d then 1 else 0) ≤ 1 := by
  revert h; revert a b c d; decide

lemma bothCuts_eq (cont : Bool → ℕ → Option (ℚ × ℚ)) :
    bothCuts cont K = ∑ i : Fin K, (if i.val + 1 < K then
      (if ((cont false i.val).isSome && (cont true i.val).isSome) = true then 1 else 0) else 0) := by
  unfold bothCuts
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val + 1 < K <;> simp [h]

lemma bothCuts_sum_le (L : Labels) (hs : ∀ i, i + 1 < K → hc L i ≤ 2) :
    bothCuts (L.lc false) K + bothCuts (L.lc true) K + bothCuts (fun c0 => L.lc c0 false) K +
      bothCuts (fun c0 => L.lc c0 true) K ≤ K - 1 := by
  rw [bothCuts_eq, bothCuts_eq, bothCuts_eq, bothCuts_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hK : K - 1 = ∑ i : Fin K, (if i.val + 1 < K then 1 else 0) := by
    rw [sum_fin_ite_range K (fun _ => 1)]; simp
  rw [hK]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i.val + 1 < K
  · simp only [h, if_true]
    have := hs i.val h
    unfold hc at this
    simp only [Fintype.sum_bool] at this
    generalize (L.lc false false i.val).isSome = a at this ⊢
    generalize (L.lc false true i.val).isSome = b at this ⊢
    generalize (L.lc true false i.val).isSome = c at this ⊢
    generalize (L.lc true true i.val).isSome = d at this ⊢
    revert this; revert a b c d; decide
  · simp [h]

/-- **Full body, sparse cuts: strict `27/16`.** -/
theorem fullbody_sparse {L : Labels} (hL : L.Allowed) (hla : L.la.isSome = true)
    (hb0 : (L.lb false).isSome = true) (hb1 : (L.lb true).isSome = true)
    (hsparse : ∀ i, i + 1 < K → hc L i ≤ 2) (hK : 1 ≤ K)
    (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) < 16 * ((numEdges L K : ℤ) + R.length) := by
  classical
  have hrank := rank_requirement L R T seq hleg hall
  have hb : ∀ c, (L.lb c).isSome = true := fun c => by cases c <;> assumption
  have hs0 : (univ.filter (fun u : Bool × Fin K => L.la.isSome = true ∧
      (false, u) ∈ T ∧ (true, u) ∈ T)).card = s0all T := by
    unfold s0all; congr 1; ext u; simp [hla]
  have hs1 : (univ.filter (fun u : Bool × Fin K => (L.lb u.1).isSome = true ∧
      (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card = s1all T := by
    unfold s1all; congr 1; ext u; simp [hb]
  have hg1 : g1 L T = g1all T := by
    unfold g1 g1all; congr 1; ext u
    have : L.lb u.1 ≠ none := by have := hb u.1; intro h; simp [h] at this
    simp [this]
  have h0 := axis0_bound hL hla R T seq
  have h1 := axis1_bound hL R T seq
  rw [activeCountP_true (fun v : Vx K => (L.lb v.1).isSome = true) (fun v => hb v.1)] at h1
  have p00 := P0_le hL R hR T seq false
  have p01 := P0_le hL R hR T seq true
  have p10 := P1_le hL R hR T seq false
  have p11 := P1_le hL R hR T seq true
  have hsum := bothCuts_sum_le L hsparse
  have ht0 := t_axis0 T
  have ht1 := t_axis1 T
  rw [hs0, hs1] at hrank
  rw [hg1] at h1
  omega

/-! ### Case: full body, induction on `K` with the dense-cut quotient -/

/-- **Full body: strict `27/16`**, for every `K ≥ 1` (dense cuts allowed). -/
theorem fullbody : ∀ (n : ℕ) {L : Labels}, L.Allowed → L.la.isSome = true →
    (L.lb false).isSome = true → (L.lb true).isSome = true →
    ∀ (R : List (Vx (n + 1) × ℚ × ℚ)), (∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) →
    ∀ (T : Finset (Vx (n + 1))) (seq : List (Vx (n + 1))),
      GLegalT (edges L (n + 1)) R (T : Set _) seq → GMarksAllT (T : Set _) seq →
      27 * (4 * ((n + 1 : ℕ) : ℤ) - T.card) < 16 * ((numEdges L (n + 1) : ℤ) + R.length) := by
  intro n
  induction n with
  | zero =>
    intro L hL hla hb0 hb1 R hR T seq hleg hall
    exact fullbody_sparse hL hla hb0 hb1 (fun i hi => by omega) le_rfl R hR T seq hleg hall
  | succ n ih =>
    intro L hL hla hb0 hb1 R hR T seq hleg hall
    by_cases hd : ∃ i0, i0 + 1 < n + 2 ∧ 3 ≤ hc L i0
    · obtain ⟨i0, hi0, h3⟩ := hd
      have hi : i0 < n + 1 := by omega
      obtain ⟨seq', hleg', hall'⟩ := contract_complete (L := L) i0 hi R T seq hleg hall
      have hR' : ∀ e ∈ contractR i0 hi R, e.2.1 + e.2.2 ≠ 0 := by
        intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact hR e' he'
      have hih := ih (contractL_allowed hL i0) hla hb0 hb1 _ hR' _ seq' hleg' hall'
      have hm := numEdges_contract (K' := n + 1) hla hb0 hb1 i0 hi
      have hr : (contractR i0 hi R).length = R.length := by simp [contractR]
      have ht : (T.image (cmap i0 hi)).card ≤ T.card := Finset.card_image_le
      rw [hr] at hih
      push_cast at hih ⊢
      omega
    · push_neg at hd
      exact fullbody_sparse hL hla hb0 hb1 (fun i hi => by have := hd i hi; omega) (by omega)
        R hR T seq hleg hall

/-! ### Case: first axis present, exactly one second-axis direction -/

theorem case_one_lb {L : Labels} (hL : L.Allowed) (hla : L.la.isSome = true) (c : Bool)
    (hbc : (L.lb c).isSome = true) (hbn : L.lb (!c) = none)
    (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) ≤ 16 * ((numEdges L K : ℤ) + R.length) := by
  classical
  have hrank := rank_requirement L R T seq hleg hall
  have hs0 : (univ.filter (fun u : Bool × Fin K => L.la.isSome = true ∧
      (false, u) ∈ T ∧ (true, u) ∈ T)).card = s0all T := by
    unfold s0all; congr 1; ext u; simp [hla]
  have hs1 : (univ.filter (fun u : Bool × Fin K => (L.lb u.1).isSome = true ∧
      (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card =
      (univ.filter (fun i : Fin K => (c, false, i) ∈ T ∧ (c, true, i) ∈ T)).card := by
    rw [← card_filter_fst c]
    congr 1; ext ⟨c0, i⟩
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hc0 : c0 = c := by
        by_contra hne
        rw [(bool_ne_iff _ _).1 hne, hbn] at h1; simp at h1
      subst hc0
      exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨hbc, h2⟩
  -- known vertices on side `c`
  set Tc : Finset (Bool × Fin K) := univ.filter (fun p => (c, p) ∈ T)
  have hTc : Tc.card = gside T c +
      (univ.filter (fun i : Fin K => (c, false, i) ∈ T ∧ (c, true, i) ∈ T)).card := by
    rw [card_split Tc]
    simp only [Tc, mem_filter, mem_univ, true_and]
    rfl
  have hTcle : Tc.card ≤ T.card := by
    rw [← Finset.card_map ⟨fun p => (c, p), fun a b h => by simpa using h⟩]
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_map] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    simp only [Tc, Finset.mem_filter] at hp
    exact hp.2
  have h0 := axis0_bound hL hla R T seq
  have hn := P0_none hL R hR T seq (!c) hbn
  have hin := side_inner_bound hL R hR T seq c hbc
  have hP : P0 L R T seq false + P0 L R T seq true = P0 L R T seq c + P0 L R T seq (!c) := by
    cases c <;> simp [add_comm]
  have ht0 := t_axis0 T
  rw [hs0, hs1] at hrank
  omega

/-! ### Case: first axis only -/

theorem case_la_only {L : Labels} (hL : L.Allowed) (hla : L.la.isSome = true)
    (hb0 : L.lb false = none) (hb1 : L.lb true = none)
    (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) ≤ 16 * ((numEdges L K : ℤ) + R.length) := by
  classical
  have hrank := rank_requirement L R T seq hleg hall
  have hs0 : (univ.filter (fun u : Bool × Fin K => L.la.isSome = true ∧
      (false, u) ∈ T ∧ (true, u) ∈ T)).card = s0all T := by
    unfold s0all; congr 1; ext u; simp [hla]
  have h0 := axis0_bound hL hla R T seq
  have n0 := P0_none hL R hR T seq false hb0
  have n1 := P0_none hL R hR T seq true hb1
  have ht0 := t_axis0 T
  rw [hs0] at hrank
  omega

/-! ### Case: second axis only (both directions) -/

theorem case_lb_only {L : Labels} (hL : L.Allowed) (hla : L.la = none)
    (hb0 : (L.lb false).isSome = true) (hb1 : (L.lb true).isSome = true)
    (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) ≤ 16 * ((numEdges L K : ℤ) + R.length) := by
  classical
  have hrank := rank_requirement L R T seq hleg hall
  have hb : ∀ c, (L.lb c).isSome = true := fun c => by cases c <;> assumption
  have hs1 : (univ.filter (fun u : Bool × Fin K => (L.lb u.1).isSome = true ∧
      (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card = s1all T := by
    unfold s1all; congr 1; ext u; simp [hb]
  have hg1 : g1 L T = g1all T := by
    unfold g1 g1all; congr 1; ext u
    have : L.lb u.1 ≠ none := by have := hb u.1; intro h; simp [h] at this
    simp [this]
  have h1 := axis1_bound hL R T seq
  rw [activeCountP_true (fun v : Vx K => (L.lb v.1).isSome = true) (fun v => hb v.1)] at h1
  have n0 := P1_none hL R hR T seq false hla
  have n1 := P1_none hL R hR T seq true hla
  have ht1 := t_axis1 T
  rw [hs1] at hrank
  rw [hg1] at h1
  omega

/-! ### Case: no first axis, exactly one second-axis direction -/

theorem case_one_lb_no_la {L : Labels} (hL : L.Allowed) (hla : L.la = none) (c : Bool)
    (hbc : (L.lb c).isSome = true) (hbn : L.lb (!c) = none)
    (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) ≤ 16 * ((numEdges L K : ℤ) + R.length) := by
  classical
  have hrank := rank_requirement L R T seq hleg hall
  have hla' : ¬ L.la.isSome = true := by simp [hla]
  have hs0 : (univ.filter (fun u : Bool × Fin K => L.la.isSome = true ∧
      (false, u) ∈ T ∧ (true, u) ∈ T)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro u _; simp [hla]
  have h1 := axis1_bound hL R T seq
  have n0 := P1_none hL R hR T seq false hla
  have n1 := P1_none hL R hR T seq true hla
  -- no counted event in the forest component
  have hsplit := activeCount_eq_add_P (fun v : Vx K => (L.lb v.1).isSome = true)
    (seq.map Op.grant) (GW (edges L K) R (T : Set (Vx K)))
  have hzero := activeCountP_eq_zero (edges L K) R (fun v : Vx K => ¬ (L.lb v.1).isSome = true)
    (fun K' v hv => no_active_forest_component hL K hla v.1 (by simpa using hv) R hR K' v rfl)
    seq (T : Set (Vx K))
  -- the matched pairs are those with first coordinate `c`
  have hM : ∀ u : Bool × Fin K, (L.lb u.1).isSome = true ↔ u.1 = c := by
    intro u
    constructor
    · intro h
      by_contra hne
      have : u.1 = !c := (bool_ne_iff _ _).1 hne
      rw [this, hbn] at h; simp at h
    · rintro h; rw [h]; exact hbc
  have hN : ∀ u : Bool × Fin K, L.lb u.1 = none ↔ ¬ u.1 = c := by
    intro u
    rw [← hM]
    cases h : L.lb u.1 <;> simp
  -- split the counts by the first coordinate of the pair
  have ht1 := t_axis1 T
  unfold g1all s1all at ht1
  set G1 := univ.filter (fun u : Bool × Fin K => (u.1, false, u.2) ∈ T ∨ (u.1, true, u.2) ∈ T)
    with hG1
  set S1 := univ.filter (fun u : Bool × Fin K => (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)
    with hS1
  have e1 := Finset.card_filter_add_card_filter_not (s := G1) (fun u => u.1 = c)
  have e2 := Finset.card_filter_add_card_filter_not (s := S1) (fun u => u.1 = c)
  have b1 : (G1.filter (fun u => ¬ u.1 = c)).card ≤ K := by
    refine (Finset.card_le_card ?_).trans (card_fst_eq (K := K) (!c)).le
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact (bool_ne_iff _ _).1 hu.2
  have b2 : (S1.filter (fun u => ¬ u.1 = c)).card ≤ K := by
    refine (Finset.card_le_card ?_).trans (card_fst_eq (K := K) (!c)).le
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    exact (bool_ne_iff _ _).1 hu.2
  have hg1 : g1 L T = K + (G1.filter (fun u => u.1 = c)).card := by
    have e3 := Finset.card_filter_add_card_filter_not
      (s := univ.filter (fun u : Bool × Fin K => L.lb u.1 = none ∨
        (u.1, false, u.2) ∈ T ∨ (u.1, true, u.2) ∈ T)) (fun u => u.1 = c)
    unfold g1
    rw [← e3, add_comm]
    congr 1
    · refine Eq.trans ?_ (card_fst_eq (K := K) (!c))
      congr 1; ext u
      simp only [mem_filter, mem_univ, true_and, hN, bool_ne_iff]
      tauto
    · congr 1; ext u
      simp only [G1, mem_filter, mem_univ, true_and, hN]
      tauto
  have hs1 : (univ.filter (fun u : Bool × Fin K => (L.lb u.1).isSome = true ∧
      (u.1, false, u.2) ∈ T ∧ (u.1, true, u.2) ∈ T)).card = (S1.filter (fun u => u.1 = c)).card := by
    congr 1; ext u
    simp only [S1, mem_filter, mem_univ, true_and, hM]
    tauto
  rw [hs0, hs1] at hrank
  omega

/-! ### Case: only final-axis edges -/

theorem case_forest {L : Labels} (hL : L.Allowed) (hla : L.la = none)
    (hb0 : L.lb false = none) (hb1 : L.lb true = none)
    (R : List (Vx K × ℚ × ℚ)) (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K))
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) ≤ 16 * ((numEdges L K : ℤ) + R.length) := by
  classical
  have hrank := rank_requirement L R T seq hleg hall
  have hb : ∀ c, L.lb c = none := fun c => by cases c <;> assumption
  have hzero := activeCountP_eq_zero (edges L K) R (fun _ : Vx K => True)
    (fun K' v _ => no_active_forest_component hL K hla v.1 (hb v.1) R hR K' v rfl)
    seq (T : Set (Vx K))
  rw [activeCountP_true _ (fun _ => trivial)] at hzero
  have ht := card_T_le T
  omega

/-! ### The main theorem -/

/-- **Every legal `[2,2,K]` program satisfies `27 (4K - t) ≤ 16 (m + r)`.** -/
theorem main_22K (K : ℕ) (L : Labels) (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (seq : List (Vx K))
    (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq) (hall : GMarksAllT (T : Set (Vx K)) seq) :
    27 * (4 * (K : ℤ) - T.card) ≤ 16 * ((numEdges L K : ℤ) + R.length) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have : T.card = 0 := by have := card_T_le T; omega
    rw [this]; push_cast; positivity
  have hsome : ∀ l : Option (ℚ × ℚ), l.isSome = true ∨ l = none := by
    intro l; cases l <;> simp
  rcases hsome L.la with hla | hla <;> rcases hsome (L.lb false) with hb0 | hb0 <;>
    rcases hsome (L.lb true) with hb1 | hb1
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    exact (fullbody n hL hla hb0 hb1 R hR T seq hleg hall).le
  · exact case_one_lb hL hla false hb0 hb1 R hR T seq hleg hall
  · exact case_one_lb hL hla true hb1 hb0 R hR T seq hleg hall
  · exact case_la_only hL hla hb0 hb1 R hR T seq hleg hall
  · exact case_lb_only hL hla hb0 hb1 R hR T seq hleg hall
  · exact case_one_lb_no_la hL hla false hb0 hb1 R hR T seq hleg hall
  · exact case_one_lb_no_la hL hla true hb1 hb0 R hR T seq hleg hall
  · exact case_forest hL hla hb0 hb1 R hR T seq hleg hall

/-- The finite score `(m + r) / (4K - t)`. -/
noncomputable def score (K : ℕ) (L : Labels) (R : List (Vx K × ℚ × ℚ)) (T : Finset (Vx K)) : ℚ :=
  ((numEdges L K : ℚ) + R.length) / (4 * (K : ℚ) - T.card)

/-- **Score at least `27/16`** for every legal complete `[2,2,K]` program with a positive
denominator. -/
theorem score_ge_27_16 (K : ℕ) (L : Labels) (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (hpos : T.card < 4 * K)
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    (27 / 16 : ℚ) ≤ score K L R T := by
  have h := main_22K K L hL R hR T seq hleg hall
  have hd : (0 : ℚ) < 4 * (K : ℚ) - T.card := by
    have : (T.card : ℚ) < 4 * K := by exact_mod_cast hpos
    linarith
  unfold score
  rw [le_div_iff₀ hd]
  have h' : (27 : ℚ) * (4 * (K : ℚ) - T.card) ≤ 16 * ((numEdges L K : ℚ) + R.length) := by
    exact_mod_cast h
  linarith

/-- **No `[2,2,K]` program reaches the target `67/40`** (`27/16 - 67/40 = 1/80`). -/
theorem no_score_67_40 (K : ℕ) (L : Labels) (hL : L.Allowed) (R : List (Vx K × ℚ × ℚ))
    (hR : ∀ e ∈ R, e.2.1 + e.2.2 ≠ 0) (T : Finset (Vx K)) (hpos : T.card < 4 * K)
    (seq : List (Vx K)) (hleg : GLegalT (edges L K) R (T : Set (Vx K)) seq)
    (hall : GMarksAllT (T : Set (Vx K)) seq) :
    ¬ score K L R T ≤ 67 / 40 := by
  have := score_ge_27_16 K L hL R hR T hpos seq hleg hall
  intro h
  linarith

end P22K

end Forcing
