module
public import RequestProject.Slab

/-!
# The paired-slab theorem with variable (and partial) matching directions

This generalizes `RequestProject/Slab.lean` (which is left unchanged).  The matching between
the two sides `Bool × U` now carries a form `α u x + β u y` that may depend arbitrarily on the
pair `u`.  A pair may also be *unmatched*, encoded by `α u = β u = 0` (no matching row).  The
hypothesis on the forms is

  `∀ u, α u + β u ≠ 0 ∨ (α u = 0 ∧ β u = 0)`  (`MatchOK α β`).

No normalization and no genericity are used: the only place where properness is needed is that
`α u x + β u y` and `x - y` together give `x` at a matched pair.

* `vslab_dichotomy`: as `slab_dichotomy`, for a matched pair with its own form.
* `vslab_composition`: for any prefix `pre` and continuation `post` of proper operations,
  `σ(after pre) + 2 · #(counted events of post at matched vertices)
     ≤ |U| + #(side-false counted events of post) + #(side-true counted events of post)`.
  The side processes are the induced ones: a grant at the partner of a matched pair becomes the
  proper singleton `α u x_u + β u y_u`; a grant at the partner of an unmatched pair is invisible.
-/

@[expose] public section

namespace Forcing

open Submodule Module Matrix

/-! ### Counting active events at a subset of vertices -/

section CountP

variable {V : Type*} [DecidableEq V]

/-- A counted event at a vertex satisfying `p`. -/
def IsActiveP (p : V → Prop) (S : Submodule ℚ (GRow V)) : Op V → Prop
  | .native .. => False
  | .grant v => p v ∧ gx v - gy v ∈ S ∧ gx v ∉ S

open Classical in
/-- The number of counted events at vertices satisfying `p`. -/
noncomputable def activeCountP (p : V → Prop) (S : Submodule ℚ (GRow V)) : List (Op V) → ℕ
  | [] => 0
  | o :: os => (if IsActiveP p S o then 1 else 0) + activeCountP p (stepSpan S o) os

lemma activeCount_eq_add_P (p : V → Prop) :
    ∀ (ops : List (Op V)) (S : Submodule ℚ (GRow V)),
      activeCount S ops = activeCountP p S ops + activeCountP (fun v => ¬ p v) S ops := by
  classical
  intro ops
  induction ops with
  | nil => intro S; simp [activeCount, activeCountP]
  | cons o os ih =>
    intro S
    simp only [activeCount, activeCountP, ih]
    cases o with
    | native v a b => simp [IsActive, IsActiveP]
    | grant v =>
      simp only [IsActive, IsActiveP]
      by_cases hp : p v <;> by_cases h : (gx v - gy v ∈ S ∧ gx v ∉ S) <;> simp [hp, h] <;> omega

lemma activeCountP_append (p : V → Prop) (S : Submodule ℚ (GRow V)) (a b : List (Op V)) :
    activeCountP p S (a ++ b) = activeCountP p S a + activeCountP p (runSpan S a) b := by
  induction a generalizing S with
  | nil => simp [activeCountP, runSpan]
  | cons o os ih =>
    simp only [List.cons_append, activeCountP, runSpan, ih]
    omega

end CountP

variable {U : Type*} [DecidableEq U]

/-! ### Variable matching forms -/

/-- Admissible matching forms: each pair is matched by a proper form or unmatched. -/
def MatchOK (α β : U → ℚ) : Prop := ∀ u, α u + β u ≠ 0 ∨ (α u = 0 ∧ β u = 0)

/-- `P ρ = Σ_u ρ_u (α u x_u + β u y_u)`. -/
def vpForm (α β : U → ℚ) : (U → ℚ) →ₗ[ℚ] GRow U where
  toFun ρ p := ρ p.1 * (if p.2 then β p.1 else α p.1)
  map_add' _ _ := by funext p; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma vpForm_single (α β : U → ℚ) (u : U) : vpForm α β (Pi.single u 1) = gsing u (α u) (β u) := by
  funext ⟨u', b⟩
  cases b <;> by_cases h : u' = u <;> simp [vpForm, gsing, gx, gy, h]

/-- The span of the matching rows. -/
def VRung (α β : U → ℚ) : Submodule ℚ (GRow (Bool × U)) :=
  LinearMap.range (embedRow true ∘ₗ vpForm α β - embedRow false ∘ₗ vpForm α β)

/-- The global span determined by two side spans. -/
def VWpair (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) : Submodule ℚ (GRow (Bool × U)) :=
  map (embedRow false) (C false) ⊔ map (embedRow true) (C true) ⊔ VRung α β

/-- `X_s = {ρ | P ρ ∈ C_s}`. -/
def VXside (α β : U → ℚ) (C : Submodule ℚ (GRow U)) : Submodule ℚ (U → ℚ) := C.comap (vpForm α β)

/-- The intersection slack. -/
noncomputable def vslack (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) : ℕ :=
  finrank ℚ ↥(VXside α β (C false) ⊓ VXside α β (C true))

omit [DecidableEq U] in
lemma VXinter_symm (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool) :
    VXside α β (C false) ⊓ VXside α β (C true) = VXside α β (C s) ⊓ VXside α β (C (!s)) := by
  cases s
  · rfl
  · exact inf_comm _ _

omit [DecidableEq U] in
lemma mem_VRung (α β : U → ℚ) (s : Bool) (r : GRow (Bool × U)) :
    r ∈ VRung α β ↔ ∃ ρ, r = embedRow s (vpForm α β ρ) - embedRow (!s) (vpForm α β ρ) := by
  constructor
  · rintro ⟨ρ, rfl⟩
    cases s
    · exact ⟨-ρ, by simp only [map_neg, LinearMap.sub_apply, LinearMap.comp_apply,
        Bool.not_false]; abel⟩
    · exact ⟨ρ, by simp⟩
  · rintro ⟨ρ, rfl⟩
    cases s
    · exact ⟨-ρ, by simp only [map_neg, LinearMap.sub_apply, LinearMap.comp_apply,
        Bool.not_false]; abel⟩
    · exact ⟨ρ, by simp⟩

omit [DecidableEq U] in
lemma VWpair_decomp (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool)
    {f : GRow (Bool × U)} (hf : f ∈ VWpair α β C) :
    ∃ cs ∈ C s, ∃ co ∈ C (!s), ∃ ρ, f = embedRow s cs + embedRow (!s) co +
      (embedRow s (vpForm α β ρ) - embedRow (!s) (vpForm α β ρ)) := by
  obtain ⟨g, hg, r, hr, rfl⟩ := mem_sup.1 hf
  obtain ⟨g0, hg0, g1, hg1, rfl⟩ := mem_sup.1 hg
  obtain ⟨c0, hc0, rfl⟩ := mem_map.1 hg0
  obtain ⟨c1, hc1, rfl⟩ := mem_map.1 hg1
  obtain ⟨ρ, rfl⟩ := (mem_VRung α β s r).1 hr
  cases s
  · exact ⟨c0, hc0, c1, hc1, ρ, rfl⟩
  · exact ⟨c1, hc1, c0, hc0, ρ, by simp only [Bool.not_true]; abel⟩

omit [DecidableEq U] in
lemma map_le_VWpair (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool) :
    map (embedRow s) (C s) ≤ VWpair α β C := by
  cases s
  · exact le_sup_left.trans le_sup_left
  · exact le_sup_right.trans le_sup_left

omit [DecidableEq U] in
lemma VRung_le_VWpair (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) :
    VRung α β ≤ VWpair α β C :=
  le_sup_right

omit [DecidableEq U] in
lemma VWpair_mono (α β : U → ℚ) {C C' : Bool → Submodule ℚ (GRow U)} (h : ∀ t, C t ≤ C' t) :
    VWpair α β C ≤ VWpair α β C' :=
  sup_le_sup (sup_le_sup (map_mono (h false)) (map_mono (h true))) le_rfl

variable [Fintype U]

omit [DecidableEq U] in
lemma vslack_mono (α β : U → ℚ) {C C' : Bool → Submodule ℚ (GRow U)} (h : ∀ t, C t ≤ C' t) :
    vslack α β C ≤ vslack α β C' :=
  Submodule.finrank_mono (inf_le_inf (comap_mono (h false)) (comap_mono (h true)))

omit [DecidableEq U] in
lemma vslack_le_card (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U)) :
    vslack α β C ≤ Fintype.card U := by
  have := Submodule.finrank_le (VXside α β (C false) ⊓ VXside α β (C true))
  simpa using this

/-- **Slack dichotomy with variable matching forms.**  Let `(s, u)` be a vertex of a matched
pair (`α u + β u ≠ 0`) with `x - y ∈ VWpair C` and `x ∉ VWpair C`, and let the new side spaces
contain the old ones, `x_u, y_u` on side `s`, and the partner row `α u x_u + β u y_u` on the
other side.  Then the slack rises by at least one, by at least two unless `x_u - y_u ∈ C s`, and
in that exceptional case the event is a counted event for the side space `C s` alone. -/
theorem vslab_dichotomy {α β : U → ℚ} (C C' : Bool → Submodule ℚ (GRow U))
    (hmono : ∀ t, C t ≤ C' t) (s : Bool) (u : U) (hαβ : α u + β u ≠ 0)
    (hxs : gx u ∈ C' s) (hys : gy u ∈ C' s)
    (hpo : gsing u (α u) (β u) ∈ C' (!s))
    (hδ : gx (s, u) - gy (s, u) ∈ VWpair α β C) (hx : gx (s, u) ∉ VWpair α β C) :
    vslack α β C + 1 ≤ vslack α β C' ∧
      (gx u - gy u ∉ C s → vslack α β C + 2 ≤ vslack α β C') ∧
      (gx u - gy u ∈ C s → IsActive (C s) (.grant u)) := by
  obtain ⟨cs, hcs, co, hco, ρ, hf⟩ := VWpair_decomp α β C s hδ
  have hδe : gx (s, u) - gy (s, u) = embedRow s (gx u - gy u) := by
    simp [embed_gx, embed_gy]
  have hro := congrArg (resRow (!s)) hf
  have hrs := congrArg (resRow s) hf
  rw [hδe] at hro hrs
  have hro' : resRow (!s) (embedRow (!s) co) = co := by
    simpa using res_embed_self (!s) co
  have hro'' : resRow (!s) (embedRow (!s) (vpForm α β ρ)) = vpForm α β ρ := by
    simpa using res_embed_self (!s) (vpForm α β ρ)
  have hrs' : resRow s (embedRow (!s) co) = 0 := by
    simpa using res_embed_ne (!s) co
  have hrs'' : resRow s (embedRow (!s) (vpForm α β ρ)) = 0 := by
    simpa using res_embed_ne (!s) (vpForm α β ρ)
  simp only [map_add, map_sub, res_embed_ne, res_embed_self, hro', hro'', hrs', hrs'',
    sub_self, sub_zero, zero_add, add_zero, zero_sub] at hro hrs
  have hPco : vpForm α β ρ = co := by
    have := congrArg (· + vpForm α β ρ) hro
    simpa using this
  have hdiff : gx u - gy u = cs + vpForm α β ρ := hrs
  set eu : U → ℚ := Pi.single u 1 with heu
  have hPeu : vpForm α β eu = gsing u (α u) (β u) := vpForm_single α β u
  set I := VXside α β (C s) ⊓ VXside α β (C (!s)) with hI
  set I' := VXside α β (C' s) ⊓ VXside α β (C' (!s)) with hI'
  have hII' : I ≤ I' := inf_le_inf (comap_mono (hmono s)) (comap_mono (hmono (!s)))
  have hρI' : ρ ∈ I' := by
    refine ⟨?_, ?_⟩
    · show vpForm α β ρ ∈ C' s
      have : vpForm α β ρ = (gx u - gy u) - cs := by rw [hdiff]; abel
      rw [this]
      exact sub_mem (sub_mem hxs hys) (hmono s hcs)
    · show vpForm α β ρ ∈ C' (!s)
      rw [hPco]
      exact hmono _ hco
  have heuI' : eu ∈ I' := by
    refine ⟨?_, ?_⟩
    · show vpForm α β eu ∈ C' s
      rw [hPeu, gsing]
      exact add_mem (smul_mem _ _ hxs) (smul_mem _ _ hys)
    · show vpForm α β eu ∈ C' (!s)
      rw [hPeu]
      exact hpo
  have hxW : embedRow s (gsing u (α u) (β u)) ∈ VWpair α β C → False := by
    intro h
    apply hx
    have hcomb : gx (s, u) = (α u + β u)⁻¹ • (embedRow s (gsing u (α u) (β u)) +
        β u • (gx (s, u) - gy (s, u))) := by
      rw [embed_gsing, gsing, show α u • gx (s, u) + β u • gy (s, u) +
        β u • (gx (s, u) - gy (s, u)) = (α u + β u) • gx (s, u) by module, smul_smul,
        inv_mul_cancel₀ hαβ, one_smul]
    rw [hcomb]
    exact smul_mem _ _ (add_mem h (smul_mem _ _ hδ))
  have heu' : eu ∉ I ⊔ span ℚ {ρ} := by
    intro h
    obtain ⟨j, hj, r, hr, hjr⟩ := mem_sup.1 h
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 hr
    apply hxW
    rw [← hPeu, ← hjr, map_add, map_add, map_smul, map_smul]
    refine add_mem (map_le_VWpair α β C s (mem_map_of_mem hj.1)) (smul_mem _ _ ?_)
    have : embedRow s (vpForm α β ρ) = (gx (s, u) - gy (s, u)) - embedRow s cs := by
      rw [hδe, ← map_sub, hdiff]; congr 1; abel
    rw [this]
    exact sub_mem hδ (map_le_VWpair α β C s (mem_map_of_mem hcs))
  have heuI : eu ∉ I := fun h => heu' (mem_sup_left h)
  have hsl : vslack α β C = finrank ℚ I := by rw [vslack, VXinter_symm α β C s]
  have hsl' : vslack α β C' = finrank ℚ I' := by rw [vslack, VXinter_symm α β C' s]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsl, hsl']
    exact finrank_add_one_of_mem hII' heuI' heuI
  · intro hnot
    have hρI : ρ ∉ I := by
      intro h
      apply hnot
      rw [hdiff]
      exact add_mem hcs h.1
    rw [hsl, hsl']
    exact finrank_add_two_of_mem hII' hρI' heuI' hρI heu'
  · intro hin
    refine ⟨hin, fun h => hx ?_⟩
    rw [← embed_gx]
    exact map_le_VWpair α β C s (mem_map_of_mem h)

/-! ### Induced side processes -/

/-- How one global operation is seen by side `s`. -/
def vsideOp (α β : U → ℚ) (s : Bool) : Op (Bool × U) → List (Op U)
  | .native (s', u) a b => if s' = s then [.native u a b] else []
  | .grant (s', u) => if s' = s then [.grant u] else
      if α u + β u ≠ 0 then [.native u (α u) (β u)] else []

/-- The induced side process. -/
def vsideOps (α β : U → ℚ) (s : Bool) (ops : List (Op (Bool × U))) : List (Op U) :=
  ops.flatMap (vsideOp α β s)

omit [Fintype U] [DecidableEq U] in
lemma vsideOps_proper (α β : U → ℚ) (s : Bool) {ops : List (Op (Bool × U))}
    (h : ∀ o ∈ ops, o.Proper) : ∀ o ∈ vsideOps α β s ops, o.Proper := by
  intro o ho
  simp only [vsideOps, List.mem_flatMap] at ho
  obtain ⟨o', ho', hmem⟩ := ho
  have hp := h o' ho'
  rcases o' with ⟨⟨s', u⟩, a, b⟩ | ⟨⟨s', u⟩⟩
  · simp only [vsideOp] at hmem
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact hp
    · simp at hmem
  · simp only [vsideOp] at hmem
    split_ifs at hmem with h1 h2
    · simp only [List.mem_singleton] at hmem
      subst hmem
      trivial
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact h2
    · simp at hmem

omit [Fintype U] [DecidableEq U] in
lemma vsideOps_append (α β : U → ℚ) (s : Bool) (a b : List (Op (Bool × U))) :
    vsideOps α β s (a ++ b) = vsideOps α β s a ++ vsideOps α β s b := by
  simp [vsideOps, List.flatMap_append]

omit [Fintype U] in
/-- The global span after one operation is the pair span of the updated side spans. -/
lemma stepSpan_VWpair (α β : U → ℚ) (C : Bool → Submodule ℚ (GRow U))
    (o : Op (Bool × U)) :
    stepSpan (VWpair α β C) o = VWpair α β (fun s => runSpan (C s) (vsideOp α β s o)) := by
  rcases o with ⟨⟨s', u⟩, a, b⟩ | ⟨⟨s', u⟩⟩
  · apply le_antisymm
    · refine sup_le (VWpair_mono α β fun t => le_runSpan _ _) ?_
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← embed_gsing]
      refine map_le_VWpair α β _ s' (mem_map_of_mem ?_)
      simp only [vsideOp, if_pos, runSpan, stepSpan]
      exact mem_sup_right (mem_span_singleton_self _)
    · have key : ∀ t, map (embedRow t) (runSpan (C t) (vsideOp α β t (.native (s', u) a b))) ≤
          stepSpan (VWpair α β C) (.native (s', u) a b) := by
        intro t
        by_cases ht : s' = t
        · subst ht
          simp only [vsideOp, if_pos, runSpan, stepSpan, Submodule.map_sup, map_span,
            Set.image_singleton, embed_gsing]
          exact sup_le_sup_right (map_le_VWpair α β C s') _
        · simp only [vsideOp, ht, if_false, runSpan, stepSpan]
          exact (map_le_VWpair α β C t).trans le_sup_left
      exact sup_le (sup_le (key false) (key true)) ((VRung_le_VWpair α β C).trans le_sup_left)
  · apply le_antisymm
    · refine sup_le (VWpair_mono α β fun t => le_runSpan _ _) ?_
      rw [span_le]
      rintro f (rfl | rfl) <;> rw [SetLike.mem_coe]
      · rw [← embed_gx]
        refine map_le_VWpair α β _ s' (mem_map_of_mem ?_)
        simp only [vsideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert _ _))
      · rw [← embed_gy]
        refine map_le_VWpair α β _ s' (mem_map_of_mem ?_)
        simp only [vsideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))
    · have hgx : gx (s', u) ∈ stepSpan (VWpair α β C) (.grant (s', u)) :=
        mem_sup_right (subset_span (Set.mem_insert _ _))
      have hgy : gy (s', u) ∈ stepSpan (VWpair α β C) (.grant (s', u)) :=
        mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))
      have hW : VWpair α β C ≤ stepSpan (VWpair α β C) (.grant (s', u)) := le_sup_left
      have key : ∀ t, map (embedRow t) (runSpan (C t) (vsideOp α β t (.grant (s', u)))) ≤
          stepSpan (VWpair α β C) (.grant (s', u)) := by
        intro t
        by_cases ht : s' = t
        · subst ht
          simp only [vsideOp, if_pos, runSpan, stepSpan, Submodule.map_sup, map_span]
          refine sup_le ((map_le_VWpair α β C s').trans hW) ?_
          rw [span_le]
          rintro _ ⟨g, hg, rfl⟩
          rcases hg with rfl | hg
          · rw [embed_gx]; exact hgx
          · rw [Set.mem_singleton_iff.1 hg, embed_gy]; exact hgy
        · by_cases hm : α u + β u ≠ 0
          · simp only [vsideOp, ht, if_false, hm, if_true, ne_eq, not_false_eq_true, runSpan,
              stepSpan, Submodule.map_sup, map_span, Set.image_singleton, embed_gsing]
            refine sup_le ((map_le_VWpair α β C t).trans hW) ?_
            rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
            have hrung : gsing (true, u) (α u) (β u) - gsing (false, u) (α u) (β u) ∈
                VRung α β := by
              refine ⟨Pi.single u 1, ?_⟩
              simp [vpForm_single, embed_gsing]
            have hown : gsing (s', u) (α u) (β u) ∈ stepSpan (VWpair α β C) (.grant (s', u)) := by
              rw [gsing]; exact add_mem (smul_mem _ _ hgx) (smul_mem _ _ hgy)
            have hr' := hW (VRung_le_VWpair α β C hrung)
            cases s' <;> cases t <;> simp at ht
            · have : gsing (true, u) (α u) (β u) =
                  gsing (false, u) (α u) (β u) +
                    (gsing (true, u) (α u) (β u) - gsing (false, u) (α u) (β u)) := by abel
              rw [this]; exact add_mem hown hr'
            · have : gsing (false, u) (α u) (β u) =
                  gsing (true, u) (α u) (β u) -
                    (gsing (true, u) (α u) (β u) - gsing (false, u) (α u) (β u)) := by abel
              rw [this]; exact sub_mem hown hr'
          · have hm' : ¬ (α u + β u ≠ 0) := hm
            simp only [vsideOp, ht, if_false, hm', runSpan]
            exact (map_le_VWpair α β C t).trans hW
      exact sup_le (sup_le (key false) (key true)) ((VRung_le_VWpair α β C).trans hW)

omit [Fintype U] in
lemma runSpan_VWpair (α β : U → ℚ) (ops : List (Op (Bool × U))) :
    ∀ C : Bool → Submodule ℚ (GRow U),
      runSpan (VWpair α β C) ops = VWpair α β (fun s => runSpan (C s) (vsideOps α β s ops)) := by
  induction ops with
  | nil => intro C; rfl
  | cons o os ih =>
    intro C
    rw [runSpan, stepSpan_VWpair, ih]
    congr 1
    funext s
    simp [vsideOps, List.flatMap_cons, runSpan_append]

/-- The matched vertices. -/
def Matched (α β : U → ℚ) (v : Bool × U) : Prop := α v.2 + β v.2 ≠ 0

open Classical in
/-- One global operation: twice the matched counted indicator plus the old slack is at most the
new slack plus the counted indicators of the two induced side operations. -/
lemma vslab_step_ineq {α β : U → ℚ} (C : Bool → Submodule ℚ (GRow U))
    (o : Op (Bool × U)) :
    vslack α β C + 2 * (if IsActiveP (Matched α β) (VWpair α β C) o then 1 else 0) ≤
      vslack α β (fun s => runSpan (C s) (vsideOp α β s o)) +
        activeCount (C false) (vsideOp α β false o) +
          activeCount (C true) (vsideOp α β true o) := by
  have hmono : ∀ t, C t ≤ (fun s => runSpan (C s) (vsideOp α β s o)) t :=
    fun t => le_runSpan _ _
  have hsm := vslack_mono α β hmono
  rcases o with ⟨⟨s', u⟩, a, b⟩ | ⟨⟨s', u⟩⟩
  · simp only [IsActiveP, if_false]
    omega
  · by_cases hact : IsActiveP (Matched α β) (VWpair α β C) (.grant (s', u))
    · rw [if_pos hact]
      obtain ⟨hm, hδ, hx⟩ := hact
      have hm' : α u + β u ≠ 0 := hm
      have hxs : gx u ∈ runSpan (C s') (vsideOp α β s' (.grant (s', u))) := by
        simp only [vsideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert _ _))
      have hys : gy u ∈ runSpan (C s') (vsideOp α β s' (.grant (s', u))) := by
        simp only [vsideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))
      have hpo : gsing u (α u) (β u) ∈
          runSpan (C (!s')) (vsideOp α β (!s') (.grant (s', u))) := by
        have : s' ≠ !s' := by cases s' <;> simp
        simp only [vsideOp, this, if_false, hm', ne_eq, not_false_eq_true, if_true, runSpan,
          stepSpan]
        exact mem_sup_right (mem_span_singleton_self _)
      obtain ⟨h1, h2, h3⟩ := vslab_dichotomy C _ hmono s' u hm' hxs hys hpo hδ hx
      have hside : (if IsActive (C s') (.grant u) then 1 else 0) ≤
          activeCount (C false) (vsideOp α β false (.grant (s', u))) +
            activeCount (C true) (vsideOp α β true (.grant (s', u))) := by
        cases s' <;> simp [vsideOp, activeCount]
      by_cases hd : gx u - gy u ∈ C s'
      · rw [if_pos (h3 hd)] at hside
        omega
      · have := h2 hd
        omega
    · rw [if_neg hact]
      omega

/-- Accumulated form along any list of operations. -/
lemma vslab_run_ineq (α β : U → ℚ) (ops : List (Op (Bool × U))) :
    ∀ C : Bool → Submodule ℚ (GRow U),
      vslack α β C + 2 * activeCountP (Matched α β) (VWpair α β C) ops ≤
        vslack α β (fun s => runSpan (C s) (vsideOps α β s ops)) +
          activeCount (C false) (vsideOps α β false ops) +
            activeCount (C true) (vsideOps α β true ops) := by
  classical
  induction ops with
  | nil => intro C; simp [activeCountP, activeCount, vsideOps, runSpan]
  | cons o os ih =>
    intro C
    have hstep := vslab_step_ineq (α := α) (β := β) C o
    have hih := ih (fun s => runSpan (C s) (vsideOp α β s o))
    have e1 : ∀ s, vsideOps α β s (o :: os) = vsideOp α β s o ++ vsideOps α β s os := by
      intro s; simp [vsideOps, List.flatMap_cons]
    simp only [activeCountP, stepSpan_VWpair, e1, activeCount_append, runSpan_append]
    omega

/-- **Variable-matching paired-slab composition theorem** (subspace level).  For arbitrary
initial side spaces `S`, any prefix `pre` and any continuation `post` (no properness needed for
this inequality),
`σ(after pre) + 2 · #(matched counted events of post) ≤ |U| + (side counts of post)`. -/
theorem vslab_composition (α β : U → ℚ) (S : Bool → Submodule ℚ (GRow U))
    (pre post : List (Op (Bool × U))) :
    vslack α β (fun s => runSpan (S s) (vsideOps α β s pre)) +
        2 * activeCountP (Matched α β) (runSpan (VWpair α β S) pre) post ≤
      Fintype.card U +
        activeCount (runSpan (S false) (vsideOps α β false pre)) (vsideOps α β false post) +
        activeCount (runSpan (S true) (vsideOps α β true pre)) (vsideOps α β true post) := by
  rw [runSpan_VWpair]
  have hrun := vslab_run_ineq α β post (fun s => runSpan (S s) (vsideOps α β s pre))
  have hcard := vslack_le_card α β
    (fun s => runSpan (runSpan (S s) (vsideOps α β s pre)) (vsideOps α β s post))
  simp only at hrun hcard
  omega

omit [Fintype U] in
/-- A side count after a prefix is bounded by a robust capacity of the side graph. -/
lemma side_post_le {ι : Type*} (E : ι → Edge U) {B : ℕ} (hB : RobustCapacity E B)
    (α β : U → ℚ) (s : Bool) (pre post : List (Op (Bool × U)))
    (hpre : ∀ o ∈ pre, o.Proper) (hpost : ∀ o ∈ post, o.Proper) :
    activeCount (runSpan (edgeSpan E) (vsideOps α β s pre)) (vsideOps α β s post) ≤ B := by
  have hall : ∀ o ∈ pre ++ post, o.Proper := by
    intro o ho
    rcases List.mem_append.1 ho with h | h
    · exact hpre o h
    · exact hpost o h
  have := hB _ (vsideOps_proper α β s hall)
  rw [vsideOps_append, activeCount_append] at this
  omega

/-! ### Lower bound for the slack from granted vertices -/

omit [Fintype U] in
lemma mem_runSpan_of_mem {V : Type*} [DecidableEq V] (S : Submodule ℚ (GRow V))
    (ops : List (Op V)) {o : Op V} (ho : o ∈ ops) {f : GRow V} (hf : f ∈ opRows o) :
    f ∈ runSpan S ops := by
  rw [runSpan_eq]
  exact mem_sup_right (subset_span ⟨o, ho, hf⟩)

omit [Fintype U] in
/-- If `(s, u)` is granted in `pre`, then `e_u` lies in both `X` spaces after `pre`; for an
unmatched pair `e_u` always lies in both. -/
lemma single_mem_VX {α β : U → ℚ} (hαβ : MatchOK α β) (S : Bool → Submodule ℚ (GRow U))
    (pre : List (Op (Bool × U))) (u : U)
    (h : (α u = 0 ∧ β u = 0) ∨ ∃ s, Op.grant (s, u) ∈ pre) :
    (Pi.single u 1 : U → ℚ) ∈ VXside α β (runSpan (S false) (vsideOps α β false pre)) ⊓
      VXside α β (runSpan (S true) (vsideOps α β true pre)) := by
  have hzero : α u = 0 ∧ β u = 0 → ∀ t, gsing u (α u) (β u) ∈
      runSpan (S t) (vsideOps α β t pre) := by
    rintro ⟨ha, hb⟩ t
    rw [ha, hb, gsing]; simp
  have key : ∀ t, (Pi.single u 1 : U → ℚ) ∈ VXside α β (runSpan (S t) (vsideOps α β t pre)) := by
    intro t
    rw [VXside, mem_comap, vpForm_single]
    rcases h with h0 | ⟨s, hs⟩
    · exact hzero h0 t
    · by_cases hst : s = t
      · subst hst
        have hmem : Op.grant u ∈ vsideOps α β s pre := by
          simp only [vsideOps, List.mem_flatMap]
          exact ⟨_, hs, by simp [vsideOp]⟩
        have hxu := mem_runSpan_of_mem (S s) _ hmem (f := gx u) (Set.mem_insert _ _)
        have hyu := mem_runSpan_of_mem (S s) _ hmem (f := gy u) (Set.mem_insert_of_mem _ rfl)
        rw [gsing]
        exact add_mem (smul_mem _ _ hxu) (smul_mem _ _ hyu)
      · by_cases hm : α u + β u ≠ 0
        · have hmem : Op.native u (α u) (β u) ∈ vsideOps α β t pre := by
            simp only [vsideOps, List.mem_flatMap]
            exact ⟨_, hs, by simp [vsideOp, hst, hm]⟩
          exact mem_runSpan_of_mem (S t) _ hmem rfl
        · exact hzero ((hαβ u).resolve_left hm) t
  exact ⟨key false, key true⟩

/-- Linear independence bookkeeping: if `e_u ∈ I` for every `u ∈ G`, then `|G| ≤ dim I`. -/
lemma card_le_finrank_of_singles (I : Submodule ℚ (U → ℚ)) (G : Finset U)
    (h : ∀ u ∈ G, (Pi.single u 1 : U → ℚ) ∈ I) : G.card ≤ finrank ℚ I := by
  classical
  have hli : LinearIndependent ℚ (fun u : G => (Pi.single (u : U) (1 : ℚ) : U → ℚ)) := by
    have := (Pi.basisFun ℚ U).linearIndependent
    have h2 := this.comp (fun u : G => (u : U)) Subtype.val_injective
    convert h2 using 1
    funext u
    simp [Pi.basisFun_apply]
  have hle : span ℚ (Set.range (fun u : G => (Pi.single (u : U) (1 : ℚ) : U → ℚ))) ≤ I := by
    rw [span_le]
    rintro _ ⟨u, rfl⟩
    exact h u u.2
  have h1 := finrank_span_eq_card hli
  have h2 := Submodule.finrank_mono hle
  simp only [Fintype.card_coe] at h1
  omega

end Forcing
