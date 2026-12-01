module
public import RequestProject.CycleRank

/-!
# The robust paired-slab capacity theorem

A *paired slab* has two sides indexed by the same finite set `U`: the vertex type is
`Bool × U`.  Side `s` carries an arbitrary family of proper edges `E_s` (internal to side `s`),
and the full matching joins `(true, u)` and `(false, u)` for every `u`, all matching edges
carrying one common proper form `α x + β y` (`α + β ≠ 0`).  No normalization of the common
form is needed: we work with the general `(α, β)` directly.

## Subspace-level statement (`slab_dichotomy`)

Rows of one side are `GRow U`; `embedRow s` places them on side `s`.  For side subspaces
`C false, C true` the global span is
`Wpair C = embed_false (C false) + embed_true (C true) + Rung`, where `Rung` is spanned by the
matching rows.  With `P ρ = Σ_u ρ_u (α x_u + β y_u)` (`pForm`),
`X_s = {ρ | P ρ ∈ C s}` and the *intersection slack* is `σ(C) = dim (X_false ∩ X_true) ≤ |U|`.

* `slack_mono`: enlarging the side spaces never decreases `σ`.
* `slab_dichotomy`: suppose a vertex `(s, u)` has `x - y ∈ Wpair C` but `x ∉ Wpair C`, and the
  update adds `x_u, y_u` to side `s` and the partner row `α x_u + β y_u` to the other side
  (plus anything else).  Then `σ` rises by at least one; by at least two unless
  `x_u - y_u ∈ C s`; and in that exceptional case the event is a counted (active) event of the
  side system `C s` alone.

## Graph-level statement (`slab_composition`)

The global robust process on the slab graph (arbitrary proper singleton insertions, arbitrary
grants) induces, on each side, a robust process of the side graph: a side-`s` native stays a
native, a grant of `(s, u)` is a grant of `u`, a grant of `(!s, u)` becomes the proper partner
singleton `α x_u + β y_u`.  If `B_s` is a robust capacity of side `s`, then for every uncounted
prefix `pre` and every continuation `post`,
`σ(after pre) + 2 · #counted(post) ≤ |U| + B_false + B_true`.
-/

@[expose] public section

namespace Forcing

open Submodule Module Matrix

variable {U : Type*} [DecidableEq U]

/-! ### Embedding and restricting side rows -/

/-- Place a side row on side `s`. -/
def embedRow (s : Bool) : GRow U →ₗ[ℚ] GRow (Bool × U) where
  toFun f p := if p.1.1 = s then f (p.1.2, p.2) else 0
  map_add' f g := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Restrict a global row to side `s`. -/
def resRow (s : Bool) : GRow (Bool × U) →ₗ[ℚ] GRow U where
  toFun f p := f ((s, p.1), p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq U] in
lemma res_embed_self (s : Bool) (f : GRow U) : resRow s (embedRow s f) = f := by
  funext p
  simp [resRow, embedRow]

omit [DecidableEq U] in
lemma res_embed_ne (s : Bool) (f : GRow U) : resRow (!s) (embedRow s f) = 0 := by
  funext p
  cases s <;> simp [resRow, embedRow]

lemma embed_gx (s : Bool) (u : U) : embedRow s (gx u) = gx (s, u) := by
  funext ⟨⟨s', u'⟩, b⟩
  simp only [embedRow, gx, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  by_cases h : s' = s <;> simp [h]

lemma embed_gy (s : Bool) (u : U) : embedRow s (gy u) = gy (s, u) := by
  funext ⟨⟨s', u'⟩, b⟩
  simp only [embedRow, gy, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  by_cases h : s' = s <;> simp [h]

lemma embed_gsing (s : Bool) (u : U) (a b : ℚ) :
    embedRow s (gsing u a b) = gsing (s, u) a b := by
  simp [gsing, embed_gx, embed_gy]

/-- An edge of side `s`, placed in the slab. -/
def liftEdge (s : Bool) (e : Edge U) : Edge (Bool × U) := ⟨(s, e.src), (s, e.dst), e.a, e.b⟩

lemma liftEdge_row (s : Bool) (e : Edge U) : (liftEdge s e).row = embedRow s e.row := by
  simp [Edge.row, liftEdge, embed_gx, embed_gy]

/-! ### Common matching form and the intersection slack -/

/-- `P ρ = Σ_u ρ_u (α x_u + β y_u)`. -/
def pForm (α β : ℚ) : (U → ℚ) →ₗ[ℚ] GRow U where
  toFun ρ p := ρ p.1 * (if p.2 then β else α)
  map_add' _ _ := by funext p; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma pForm_single (α β : ℚ) (u : U) : pForm α β (Pi.single u 1) = gsing u α β := by
  funext ⟨u', b⟩
  cases b <;> by_cases h : u' = u <;> simp [pForm, gsing, gx, gy, h]

/-- The span of the matching rows `α (x_(true,u) - x_(false,u)) + β (y_(true,u) - y_(false,u))`. -/
def Rung (α β : ℚ) : Submodule ℚ (GRow (Bool × U)) :=
  LinearMap.range (embedRow true ∘ₗ pForm α β - embedRow false ∘ₗ pForm α β)

/-- The global span determined by two side spans. -/
def Wpair (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) : Submodule ℚ (GRow (Bool × U)) :=
  map (embedRow false) (C false) ⊔ map (embedRow true) (C true) ⊔ Rung α β

/-- `X_s = {ρ | P ρ ∈ C_s}`. -/
def Xside (α β : ℚ) (C : Submodule ℚ (GRow U)) : Submodule ℚ (U → ℚ) := C.comap (pForm α β)

/-- The intersection slack `σ = dim (X_false ∩ X_true)`. -/
noncomputable def slack (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) : ℕ :=
  finrank ℚ ↥(Xside α β (C false) ⊓ Xside α β (C true))

omit [DecidableEq U] in
lemma Xinter_symm (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool) :
    Xside α β (C false) ⊓ Xside α β (C true) = Xside α β (C s) ⊓ Xside α β (C (!s)) := by
  cases s
  · rfl
  · exact inf_comm _ _

omit [DecidableEq U] in
lemma mem_Rung (α β : ℚ) (s : Bool) (r : GRow (Bool × U)) :
    r ∈ Rung α β ↔ ∃ ρ, r = embedRow s (pForm α β ρ) - embedRow (!s) (pForm α β ρ) := by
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
lemma Wpair_decomp (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool)
    {f : GRow (Bool × U)} (hf : f ∈ Wpair α β C) :
    ∃ cs ∈ C s, ∃ co ∈ C (!s), ∃ ρ, f = embedRow s cs + embedRow (!s) co +
      (embedRow s (pForm α β ρ) - embedRow (!s) (pForm α β ρ)) := by
  obtain ⟨g, hg, r, hr, rfl⟩ := mem_sup.1 hf
  obtain ⟨g0, hg0, g1, hg1, rfl⟩ := mem_sup.1 hg
  obtain ⟨c0, hc0, rfl⟩ := mem_map.1 hg0
  obtain ⟨c1, hc1, rfl⟩ := mem_map.1 hg1
  obtain ⟨ρ, rfl⟩ := (mem_Rung α β s r).1 hr
  cases s
  · exact ⟨c0, hc0, c1, hc1, ρ, rfl⟩
  · exact ⟨c1, hc1, c0, hc0, ρ, by simp only [Bool.not_true]; abel⟩

omit [DecidableEq U] in
lemma map_le_Wpair (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool) :
    map (embedRow s) (C s) ≤ Wpair α β C := by
  cases s
  · exact le_sup_left.trans le_sup_left
  · exact le_sup_right.trans le_sup_left

omit [DecidableEq U] in
lemma Rung_le_Wpair (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) : Rung α β ≤ Wpair α β C :=
  le_sup_right

omit [DecidableEq U] in
lemma Wpair_mono (α β : ℚ) {C C' : Bool → Submodule ℚ (GRow U)} (h : ∀ t, C t ≤ C' t) :
    Wpair α β C ≤ Wpair α β C' :=
  sup_le_sup (sup_le_sup (map_mono (h false)) (map_mono (h true))) le_rfl

variable [Fintype U]

omit [DecidableEq U] in
lemma slack_mono (α β : ℚ) {C C' : Bool → Submodule ℚ (GRow U)} (h : ∀ t, C t ≤ C' t) :
    slack α β C ≤ slack α β C' :=
  Submodule.finrank_mono (inf_le_inf (comap_mono (h false)) (comap_mono (h true)))

omit [DecidableEq U] in
lemma slack_le_card (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) :
    slack α β C ≤ Fintype.card U := by
  have := Submodule.finrank_le (Xside α β (C false) ⊓ Xside α β (C true))
  simpa using this

lemma finrank_add_one_of_mem {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {I J : Submodule ℚ M} (hIJ : I ≤ J) {a : M} (ha : a ∈ J) (ha' : a ∉ I) :
    finrank ℚ I + 1 ≤ finrank ℚ J := by
  have hlt : I < J := lt_of_le_of_ne hIJ (fun h => ha' (h ▸ ha))
  exact Submodule.finrank_lt_finrank_of_lt hlt

lemma finrank_add_two_of_mem {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    {I J : Submodule ℚ M} (hIJ : I ≤ J) {a b : M} (ha : a ∈ J) (hb : b ∈ J) (ha' : a ∉ I)
    (hb' : b ∉ I ⊔ span ℚ {a}) : finrank ℚ I + 2 ≤ finrank ℚ J := by
  have h1 := finrank_add_one_of_mem (I := I) (J := I ⊔ span ℚ {a}) le_sup_left
    (mem_sup_right (mem_span_singleton_self a)) ha'
  have h2 := finrank_add_one_of_mem (I := I ⊔ span ℚ {a}) (J := J)
    (sup_le hIJ ((span_singleton_le_iff_mem _ _).2 ha)) hb hb'
  omega

/-- **Slack dichotomy** (subspace level).  Let a vertex `(s, u)` satisfy
`x - y ∈ Wpair C` and `x ∉ Wpair C`, and let the new side spaces `C'` contain the old ones,
contain `x_u, y_u` on side `s`, and contain the partner row `α x_u + β y_u` on the other side.
Then the slack rises by at least one, by at least two unless `x_u - y_u ∈ C s`, and in that
exceptional case the event is a counted event for the side space `C s` alone. -/
theorem slab_dichotomy {α β : ℚ} (hαβ : α + β ≠ 0) (C C' : Bool → Submodule ℚ (GRow U))
    (hmono : ∀ t, C t ≤ C' t) (s : Bool) (u : U) (hxs : gx u ∈ C' s) (hys : gy u ∈ C' s)
    (hpo : gsing u α β ∈ C' (!s))
    (hδ : gx (s, u) - gy (s, u) ∈ Wpair α β C) (hx : gx (s, u) ∉ Wpair α β C) :
    slack α β C + 1 ≤ slack α β C' ∧
      (gx u - gy u ∉ C s → slack α β C + 2 ≤ slack α β C') ∧
      (gx u - gy u ∈ C s → IsActive (C s) (.grant u)) := by
  obtain ⟨cs, hcs, co, hco, ρ, hf⟩ := Wpair_decomp α β C s hδ
  have hδe : gx (s, u) - gy (s, u) = embedRow s (gx u - gy u) := by
    simp [embed_gx, embed_gy]
  have hro := congrArg (resRow (!s)) hf
  have hrs := congrArg (resRow s) hf
  rw [hδe] at hro hrs
  have hro' : resRow (!s) (embedRow (!s) co) = co := by
    simpa using res_embed_self (!s) co
  have hro'' : resRow (!s) (embedRow (!s) (pForm α β ρ)) = pForm α β ρ := by
    simpa using res_embed_self (!s) (pForm α β ρ)
  have hrs' : resRow s (embedRow (!s) co) = 0 := by
    simpa using res_embed_ne (!s) co
  have hrs'' : resRow s (embedRow (!s) (pForm α β ρ)) = 0 := by
    simpa using res_embed_ne (!s) (pForm α β ρ)
  simp only [map_add, map_sub, res_embed_ne, res_embed_self, hro', hro'', hrs', hrs'',
    sub_self, sub_zero, zero_add, add_zero, zero_sub] at hro hrs
  have hPco : pForm α β ρ = co := by
    have := congrArg (· + pForm α β ρ) hro
    simpa using this
  have hdiff : gx u - gy u = cs + pForm α β ρ := hrs
  set eu : U → ℚ := Pi.single u 1 with heu
  have hPeu : pForm α β eu = gsing u α β := pForm_single α β u
  -- the new intersection, viewed from side `s`
  set I := Xside α β (C s) ⊓ Xside α β (C (!s)) with hI
  set I' := Xside α β (C' s) ⊓ Xside α β (C' (!s)) with hI'
  have hII' : I ≤ I' := inf_le_inf (comap_mono (hmono s)) (comap_mono (hmono (!s)))
  have hρI' : ρ ∈ I' := by
    refine ⟨?_, ?_⟩
    · show pForm α β ρ ∈ C' s
      have : pForm α β ρ = (gx u - gy u) - cs := by rw [hdiff]; abel
      rw [this]
      exact sub_mem (sub_mem hxs hys) (hmono s hcs)
    · show pForm α β ρ ∈ C' (!s)
      rw [hPco]
      exact hmono _ hco
  have heuI' : eu ∈ I' := by
    refine ⟨?_, ?_⟩
    · show pForm α β eu ∈ C' s
      rw [hPeu, gsing]
      exact add_mem (smul_mem _ _ hxs) (smul_mem _ _ hys)
    · show pForm α β eu ∈ C' (!s)
      rw [hPeu]
      exact hpo
  -- `x_(s,u)` would follow from the partner row
  have hxW : embedRow s (gsing u α β) ∈ Wpair α β C → False := by
    intro h
    apply hx
    have hcomb : gx (s, u) = (α + β)⁻¹ • (embedRow s (gsing u α β) +
        β • (gx (s, u) - gy (s, u))) := by
      rw [embed_gsing, gsing, show α • gx (s, u) + β • gy (s, u) + β • (gx (s, u) - gy (s, u)) =
        (α + β) • gx (s, u) by module, smul_smul, inv_mul_cancel₀ hαβ, one_smul]
    rw [hcomb]
    exact smul_mem _ _ (add_mem h (smul_mem _ _ hδ))
  have heu' : eu ∉ I ⊔ span ℚ {ρ} := by
    intro h
    obtain ⟨j, hj, r, hr, hjr⟩ := mem_sup.1 h
    obtain ⟨t, rfl⟩ := mem_span_singleton.1 hr
    apply hxW
    rw [← hPeu, ← hjr, map_add, map_add, map_smul, map_smul]
    refine add_mem (map_le_Wpair α β C s (mem_map_of_mem hj.1)) (smul_mem _ _ ?_)
    have : embedRow s (pForm α β ρ) = (gx (s, u) - gy (s, u)) - embedRow s cs := by
      rw [hδe, ← map_sub, hdiff]; congr 1; abel
    rw [this]
    exact sub_mem hδ (map_le_Wpair α β C s (mem_map_of_mem hcs))
  have heuI : eu ∉ I := fun h => heu' (mem_sup_left h)
  have hsl : slack α β C = finrank ℚ I := by rw [slack, Xinter_symm α β C s]
  have hsl' : slack α β C' = finrank ℚ I' := by rw [slack, Xinter_symm α β C' s]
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
    exact map_le_Wpair α β C s (mem_map_of_mem h)

/-! ### The slab graph and its side processes -/

variable {ι0 ι1 : Type*}

/-- The slab graph: side-`false` edges `E0`, side-`true` edges `E1`, and the full matching
`(true, u) — (false, u)` with the common form `α x + β y`. -/
def slabEdges (E0 : ι0 → Edge U) (E1 : ι1 → Edge U) (α β : ℚ) :
    ι0 ⊕ ι1 ⊕ U → Edge (Bool × U)
  | .inl k => liftEdge false (E0 k)
  | .inr (.inl k) => liftEdge true (E1 k)
  | .inr (.inr u) => ⟨(true, u), (false, u), α, β⟩

/-- The bare side spans. -/
def sideInit (E0 : ι0 → Edge U) (E1 : ι1 → Edge U) : Bool → Submodule ℚ (GRow U) :=
  fun s => cond s (edgeSpan E1) (edgeSpan E0)

omit [Fintype U] in
lemma matching_row (α β : ℚ) (u : U) :
    (⟨(true, u), (false, u), α, β⟩ : Edge (Bool × U)).row =
      ((embedRow true ∘ₗ pForm α β - embedRow false ∘ₗ pForm α β :
        (U → ℚ) →ₗ[ℚ] GRow (Bool × U)) (Pi.single u 1)) := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, pForm_single, embed_gsing]
  simp only [Edge.row, gsing]
  module

lemma edgeSpan_slab (E0 : ι0 → Edge U) (E1 : ι1 → Edge U) (α β : ℚ) :
    edgeSpan (slabEdges E0 E1 α β) = Wpair α β (sideInit E0 E1) := by
  apply le_antisymm
  · rw [edgeSpan, span_le]
    rintro _ ⟨k, rfl⟩
    rcases k with k | k | u
    · simp only [slabEdges, liftEdge_row, SetLike.mem_coe]
      exact map_le_Wpair α β _ false (mem_map_of_mem (subset_span ⟨k, rfl⟩))
    · simp only [slabEdges, liftEdge_row, SetLike.mem_coe]
      exact map_le_Wpair α β _ true (mem_map_of_mem (subset_span ⟨k, rfl⟩))
    · simp only [slabEdges, SetLike.mem_coe]
      rw [matching_row]
      exact Rung_le_Wpair α β _ ⟨_, rfl⟩
  · refine sup_le (sup_le ?_ ?_) ?_
    · simp only [sideInit, cond_false, edgeSpan, map_span, span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact subset_span ⟨.inl k, by simp [slabEdges, liftEdge_row]⟩
    · simp only [sideInit, cond_true, edgeSpan, map_span, span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact subset_span ⟨.inr (.inl k), by simp [slabEdges, liftEdge_row]⟩
    · rintro _ ⟨ρ, rfl⟩
      rw [pi_eq_sum_univ ρ, map_sum]
      refine sum_mem fun u _ => ?_
      rw [map_smul]
      refine smul_mem _ _ ?_
      have : (fun j : U => if u = j then (1 : ℚ) else 0) = Pi.single u 1 := by
        funext j; simp [Pi.single_apply, eq_comm]
      rw [this, ← matching_row]
      exact subset_span ⟨.inr (.inr u), rfl⟩

/-- How one global operation is seen by side `s`: a side-`s` native stays a native, a grant of
`(s, u)` is a grant of `u`, and a grant of the partner `(!s, u)` becomes the proper singleton
`α x_u + β y_u` (because the matching row is present). -/
def sideOp (α β : ℚ) (s : Bool) : Op (Bool × U) → List (Op U)
  | .native (s', u) a b => if s' = s then [.native u a b] else []
  | .grant (s', u) => if s' = s then [.grant u] else [.native u α β]

/-- The induced side process. -/
def sideOps (α β : ℚ) (s : Bool) (ops : List (Op (Bool × U))) : List (Op U) :=
  ops.flatMap (sideOp α β s)

omit [Fintype U] [DecidableEq U] in
lemma sideOps_proper {α β : ℚ} (hαβ : α + β ≠ 0) (s : Bool) {ops : List (Op (Bool × U))}
    (h : ∀ o ∈ ops, o.Proper) : ∀ o ∈ sideOps α β s ops, o.Proper := by
  intro o ho
  simp only [sideOps, List.mem_flatMap] at ho
  obtain ⟨o', ho', hmem⟩ := ho
  have hp := h o' ho'
  rcases o' with ⟨⟨s', u⟩, a, b⟩ | ⟨⟨s', u⟩⟩
  · simp only [sideOp] at hmem
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact hp
    · simp at hmem
  · simp only [sideOp] at hmem
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      trivial
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact hαβ

omit [Fintype U] in
/-- The global span after one operation is the pair span of the updated side spans. -/
lemma stepSpan_Wpair (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) (o : Op (Bool × U)) :
    stepSpan (Wpair α β C) o = Wpair α β (fun s => runSpan (C s) (sideOp α β s o)) := by
  rcases o with ⟨⟨s', u⟩, a, b⟩ | ⟨⟨s', u⟩⟩
  · -- singleton insertion
    apply le_antisymm
    · refine sup_le (Wpair_mono α β fun t => le_runSpan _ _) ?_
      rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, ← embed_gsing]
      refine map_le_Wpair α β _ s' (mem_map_of_mem ?_)
      simp only [sideOp, if_pos, runSpan, stepSpan]
      exact mem_sup_right (mem_span_singleton_self _)
    · have key : ∀ t, map (embedRow t) (runSpan (C t) (sideOp α β t (.native (s', u) a b))) ≤
          stepSpan (Wpair α β C) (.native (s', u) a b) := by
        intro t
        by_cases ht : s' = t
        · subst ht
          simp only [sideOp, if_pos, runSpan, stepSpan, Submodule.map_sup, map_span, Set.image_singleton,
            embed_gsing]
          exact sup_le_sup_right (map_le_Wpair α β C s') _
        · simp only [sideOp, ht, if_false, runSpan, stepSpan]
          exact (map_le_Wpair α β C t).trans le_sup_left
      exact sup_le (sup_le (key false) (key true)) ((Rung_le_Wpair α β C).trans le_sup_left)
  · -- grant
    apply le_antisymm
    · refine sup_le (Wpair_mono α β fun t => le_runSpan _ _) ?_
      rw [span_le]
      rintro f (rfl | rfl) <;> rw [SetLike.mem_coe]
      · rw [← embed_gx]
        refine map_le_Wpair α β _ s' (mem_map_of_mem ?_)
        simp only [sideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert _ _))
      · rw [← embed_gy]
        refine map_le_Wpair α β _ s' (mem_map_of_mem ?_)
        simp only [sideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))
    · have hgx : gx (s', u) ∈ stepSpan (Wpair α β C) (.grant (s', u)) :=
        mem_sup_right (subset_span (Set.mem_insert _ _))
      have hgy : gy (s', u) ∈ stepSpan (Wpair α β C) (.grant (s', u)) :=
        mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))
      have hW : Wpair α β C ≤ stepSpan (Wpair α β C) (.grant (s', u)) := le_sup_left
      have key : ∀ t, map (embedRow t) (runSpan (C t) (sideOp α β t (.grant (s', u)))) ≤
          stepSpan (Wpair α β C) (.grant (s', u)) := by
        intro t
        by_cases ht : s' = t
        · subst ht
          simp only [sideOp, if_pos, runSpan, stepSpan, Submodule.map_sup, map_span]
          refine sup_le ((map_le_Wpair α β C s').trans hW) ?_
          rw [span_le]
          rintro _ ⟨g, hg, rfl⟩
          rcases hg with rfl | hg
          · rw [embed_gx]; exact hgx
          · rw [Set.mem_singleton_iff.1 hg, embed_gy]; exact hgy
        · simp only [sideOp, ht, if_false, runSpan, stepSpan, Submodule.map_sup, map_span,
            Set.image_singleton, embed_gsing]
          refine sup_le ((map_le_Wpair α β C t).trans hW) ?_
          rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe]
          -- the partner row is the own row minus a matching row
          have hrung : gsing (true, u) α β - gsing (false, u) α β ∈ Rung α β := by
            refine ⟨Pi.single u 1, ?_⟩
            simp [pForm_single, embed_gsing]
          have hown : gsing (s', u) α β ∈ stepSpan (Wpair α β C) (.grant (s', u)) := by
            rw [gsing]; exact add_mem (smul_mem _ _ hgx) (smul_mem _ _ hgy)
          have hr' := hW (Rung_le_Wpair α β C hrung)
          cases s' <;> cases t <;> simp at ht
          · have : gsing (true, u) α β =
                gsing (false, u) α β + (gsing (true, u) α β - gsing (false, u) α β) := by abel
            rw [this]; exact add_mem hown hr'
          · have : gsing (false, u) α β =
                gsing (true, u) α β - (gsing (true, u) α β - gsing (false, u) α β) := by abel
            rw [this]; exact sub_mem hown hr'
      exact sup_le (sup_le (key false) (key true)) ((Rung_le_Wpair α β C).trans hW)

omit [Fintype U] in
lemma runSpan_Wpair (α β : ℚ) (ops : List (Op (Bool × U))) :
    ∀ C : Bool → Submodule ℚ (GRow U),
      runSpan (Wpair α β C) ops = Wpair α β (fun s => runSpan (C s) (sideOps α β s ops)) := by
  induction ops with
  | nil => intro C; rfl
  | cons o os ih =>
    intro C
    rw [runSpan, stepSpan_Wpair, ih]
    congr 1
    funext s
    simp [sideOps, List.flatMap_cons, runSpan_append]

open Classical in
/-- One global operation: twice the counted indicator plus the old slack is at most the new
slack plus the counted indicators of the two induced side operations. -/
lemma slab_step_ineq {α β : ℚ} (hαβ : α + β ≠ 0) (C : Bool → Submodule ℚ (GRow U))
    (o : Op (Bool × U)) :
    slack α β C + 2 * (if IsActive (Wpair α β C) o then 1 else 0) ≤
      slack α β (fun s => runSpan (C s) (sideOp α β s o)) +
        activeCount (C false) (sideOp α β false o) + activeCount (C true) (sideOp α β true o) := by
  have hmono : ∀ t, C t ≤ (fun s => runSpan (C s) (sideOp α β s o)) t :=
    fun t => le_runSpan _ _
  have hsm := slack_mono α β hmono
  rcases o with ⟨⟨s', u⟩, a, b⟩ | ⟨⟨s', u⟩⟩
  · simp only [IsActive, if_false]
    omega
  · by_cases hact : IsActive (Wpair α β C) (.grant (s', u))
    · rw [if_pos hact]
      have hxs : gx u ∈ runSpan (C s') (sideOp α β s' (.grant (s', u))) := by
        simp only [sideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert _ _))
      have hys : gy u ∈ runSpan (C s') (sideOp α β s' (.grant (s', u))) := by
        simp only [sideOp, if_pos, runSpan, stepSpan]
        exact mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))
      have hpo : gsing u α β ∈ runSpan (C (!s')) (sideOp α β (!s') (.grant (s', u))) := by
        have : s' ≠ !s' := by cases s' <;> simp
        simp only [sideOp, this, if_false, runSpan, stepSpan]
        exact mem_sup_right (mem_span_singleton_self _)
      obtain ⟨h1, h2, h3⟩ := slab_dichotomy hαβ C _ hmono s' u hxs hys hpo hact.1 hact.2
      have hside : (if IsActive (C s') (.grant u) then 1 else 0) ≤
          activeCount (C false) (sideOp α β false (.grant (s', u))) +
            activeCount (C true) (sideOp α β true (.grant (s', u))) := by
        cases s' <;> simp [sideOp, activeCount]
      by_cases hd : gx u - gy u ∈ C s'
      · rw [if_pos (h3 hd)] at hside
        omega
      · have := h2 hd
        omega
    · rw [if_neg hact]
      omega

/-- Accumulated form along any list of operations. -/
lemma slab_run_ineq {α β : ℚ} (hαβ : α + β ≠ 0) (ops : List (Op (Bool × U))) :
    ∀ C : Bool → Submodule ℚ (GRow U),
      slack α β C + 2 * activeCount (Wpair α β C) ops ≤
        slack α β (fun s => runSpan (C s) (sideOps α β s ops)) +
          activeCount (C false) (sideOps α β false ops) +
            activeCount (C true) (sideOps α β true ops) := by
  classical
  induction ops with
  | nil => intro C; simp [activeCount, sideOps, runSpan]
  | cons o os ih =>
    intro C
    have hstep := slab_step_ineq hαβ C o
    have hih := ih (fun s => runSpan (C s) (sideOp α β s o))
    have e1 : ∀ s, sideOps α β s (o :: os) = sideOp α β s o ++ sideOps α β s os := by
      intro s; simp [sideOps, List.flatMap_cons]
    simp only [activeCount, stepSpan_Wpair, e1, activeCount_append, runSpan_append]
    omega

/-- **Robust paired-slab composition theorem.**  Let side `false` and side `true` have robust
capacities `B0` and `B1`, and let the matching carry a common proper form `α x + β y`.  For any
uncounted prefix `pre` of proper operations (e.g. the initial singleton rows and any grants)
and any continuation `post` of proper operations (arbitrary proper singleton insertions and
arbitrary grants; only active grants are counted),
`σ(after pre) + 2 · #counted(post) ≤ |U| + B0 + B1`,
where `σ` is the intersection slack of the side spans reached after `pre`. -/
theorem slab_composition (E0 : ι0 → Edge U) (E1 : ι1 → Edge U) {α β : ℚ} (hαβ : α + β ≠ 0)
    {B0 B1 : ℕ} (h0 : RobustCapacity E0 B0) (h1 : RobustCapacity E1 B1)
    (pre post : List (Op (Bool × U))) (hpre : ∀ o ∈ pre, o.Proper)
    (hpost : ∀ o ∈ post, o.Proper) :
    slack α β (fun s => runSpan (sideInit E0 E1 s) (sideOps α β s pre)) +
        2 * activeCount (runSpan (edgeSpan (slabEdges E0 E1 α β)) pre) post ≤
      Fintype.card U + B0 + B1 := by
  rw [edgeSpan_slab, runSpan_Wpair]
  set Cpre := fun s => runSpan (sideInit E0 E1 s) (sideOps α β s pre) with hCpre
  have hrun := slab_run_ineq hαβ post Cpre
  have hcard := slack_le_card α β (fun s => runSpan (Cpre s) (sideOps α β s post))
  have hall : ∀ o ∈ pre ++ post, o.Proper := by
    intro o ho
    rcases List.mem_append.1 ho with h | h
    · exact hpre o h
    · exact hpost o h
  have hs0 := h0 _ (sideOps_proper hαβ false hall)
  have hs1 := h1 _ (sideOps_proper hαβ true hall)
  simp only [sideOps, List.flatMap_append] at hs0 hs1
  rw [activeCount_append] at hs0 hs1
  simp only [hCpre, sideInit, cond_false, cond_true, sideOps] at hrun hcard ⊢
  omega

/-- **Robust slab capacity.**  `RobustCapacity` of the slab graph is at most
`(|U| + B0 + B1) / 2`. -/
theorem slab_robustCapacity (E0 : ι0 → Edge U) (E1 : ι1 → Edge U) {α β : ℚ} (hαβ : α + β ≠ 0)
    {B0 B1 : ℕ} (h0 : RobustCapacity E0 B0) (h1 : RobustCapacity E1 B1) :
    RobustCapacity (slabEdges E0 E1 α β) ((Fintype.card U + B0 + B1) / 2) := by
  intro ops hops
  have := slab_composition E0 E1 hαβ h0 h1 [] ops (by simp) hops
  simp only [runSpan] at this
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- After any grant `(s, u)`, the basis vector `e_u` lies in both `X_s`, so the slack is
positive. -/
lemma slack_pos_after_grant (α β : ℚ) (C : Bool → Submodule ℚ (GRow U)) (s : Bool) (u : U) :
    1 ≤ slack α β (fun t => runSpan (C t) (sideOp α β t (.grant (s, u)))) := by
  have hsym := Xinter_symm α β (fun t => runSpan (C t) (sideOp α β t (.grant (s, u)))) s
  simp only at hsym
  rw [slack, hsym]
  have hne : s ≠ !s := by cases s <;> simp
  have hmem : (Pi.single u 1 : U → ℚ) ∈
      Xside α β (runSpan (C s) (sideOp α β s (.grant (s, u)))) ⊓
        Xside α β (runSpan (C (!s)) (sideOp α β (!s) (.grant (s, u)))) := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [Xside, Submodule.mem_comap, pForm_single, gsing]
      simp only [sideOp, if_pos, runSpan, stepSpan]
      exact add_mem (smul_mem _ _ (mem_sup_right (subset_span (Set.mem_insert _ _))))
        (smul_mem _ _ (mem_sup_right (subset_span (Set.mem_insert_of_mem _ rfl))))
    · rw [Xside, Submodule.mem_comap, pForm_single]
      simp only [sideOp, hne, if_false, runSpan, stepSpan]
      exact mem_sup_right (mem_span_singleton_self _)
  by_contra h
  push_neg at h
  have h0 : finrank ℚ ↥(Xside α β (runSpan (C s) (sideOp α β s (.grant (s, u)))) ⊓
      Xside α β (runSpan (C (!s)) (sideOp α β (!s) (.grant (s, u))))) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at h0
  rw [h0, mem_bot] at hmem
  have := congrFun hmem u
  simp at this

end Forcing
