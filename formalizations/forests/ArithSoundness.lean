import Mathlib

/-!
Integer certificates for staged forcing and the dual obstruction from translations.
-/

namespace Arith

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

abbrev Row (V : Type*) := V → Fin 2 → ℤ

def combination (rows : I → Row V) (coefficients : I → ℤ) : Row V :=
  ∑ i, coefficients i • rows i

def differenceRow (v : V) : Row V :=
  fun w j => if w = v then (if j = 0 then 1 else -1) else 0

def supportedOn (known : Set V) (row : Row V) : Prop :=
  ∀ w, w ∉ known → ∀ j, row w j = 0

def OfficiallyForces (known : Set V) (row : Row V) (v : V) : Prop :=
  ∃ a : ℤ, a ≠ 0 ∧ row v 0 = a ∧ row v 1 = -a ∧
    ∀ w, w ∉ known → w ≠ v → ∀ j, row w j = 0

omit [Fintype V] [DecidableEq V] in
theorem combination_in_integer_span (rows : I → Row V) (coefficients : I → ℤ) :
    combination rows coefficients ∈ Submodule.span ℤ (Set.range rows) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i, rfl⟩

omit [Fintype V] in
theorem checked_identity_forces
    (known : Set V) (rows : I → Row V) (coefficients : I → ℤ)
    (correction : Row V) (v : V) (a : ℤ)
    (ha : a ≠ 0) (hv : v ∉ known)
    (hsupport : supportedOn known correction)
    (hidentity : combination rows coefficients + correction = a • differenceRow v) :
    OfficiallyForces known (combination rows coefficients) v := by
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · have h := congrFun (congrFun hidentity v) 0
    simpa [differenceRow, hsupport v hv 0] using h
  · have h := congrFun (congrFun hidentity v) 1
    simpa [differenceRow, hsupport v hv 1] using h
  · intro w hw hwv j
    have h := congrFun (congrFun hidentity w) j
    simpa [differenceRow, hwv, hsupport w hw j] using h

omit [Fintype V] in
/-- Exact dual obstruction: a nonzero output cannot belong to the selected span
    modulo known coordinates when a linear functional annihilates both. -/
theorem dual_obstructs_forcing
    (L : (Row V) →ₗ[ℤ] ℤ) (row correction : Row V) (v : V) (a : ℤ)
    (ha : a ≠ 0) (hrow : L row = 0) (hcorrection : L correction = 0)
    (houtput : L (differenceRow v) ≠ 0)
    (hidentity : row + correction = a • differenceRow v) : False := by
  have h := congrArg L hidentity
  simp only [map_add, map_smul, hrow, hcorrection, zero_add, smul_eq_mul] at h
  exact (mul_ne_zero ha houtput) h.symm

omit [Fintype V] [DecidableEq V] in
theorem dual_annihilates_combination
    (L : (Row V) →ₗ[ℤ] ℤ) (rows : I → Row V) (coefficients : I → ℤ)
    (hrows : ∀ i, L (rows i) = 0) : L (combination rows coefficients) = 0 := by
  simp only [combination, map_sum, map_zsmul, hrows, smul_zero, Finset.sum_const_zero]

/-- A translation perpendicular to a legal rank-one direction has a nonzero
    distinguished output. The condition qx+qy≠0 is exactly the legal-direction
    condition and cannot be dropped. -/
theorem perpendicular_output_nonzero (qx qy : ℤ) (hlegal : qx + qy ≠ 0) :
    qy - (-qx) ≠ 0 := by
  simpa [sub_neg_eq_add, add_comm] using hlegal

theorem collinear_direction_annihilates_translation
    (a b qx qy : ℤ) (hparallel : a * qy - b * qx = 0) :
    a * qy + b * (-qx) = 0 := by
  nlinarith

def blockTranslation (block : Finset V) (qx qy : ℤ) : Row V :=
  fun v j => if v ∈ block then (if j = 0 then qy else -qx) else 0

omit [Fintype V] in
theorem block_translation_zero_outside
    (block : Finset V) (qx qy : ℤ) (v : V) (hv : v ∉ block) (j : Fin 2) :
    blockTranslation block qx qy v j = 0 := by
  simp [blockTranslation, hv]

omit [Fintype V] in
theorem block_translation_distinguishes_inside
    (block : Finset V) (qx qy : ℤ) (hlegal : qx + qy ≠ 0)
    (v : V) (hv : v ∈ block) :
    blockTranslation block qx qy v 0 - blockTranslation block qx qy v 1 ≠ 0 := by
  simpa [blockTranslation, hv] using perpendicular_output_nonzero qx qy hlegal

/-- The arithmetic step used when comparing two compatible integer assignments.
    A nonunit multiplier is sufficient because the integers have no zero divisors. -/
theorem nonunit_multiple_sound (a x y : ℤ) (ha : a ≠ 0)
    (h : a * (x - y) = 0) : x = y := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha)

/-- Abstract staged trace with the same boundary notion used by macros.
    Each successor is a legal single-vertex extension under the original rows. -/
inductive Trace (legal : Set V → V → Prop) : Set V → Set V → Prop
  | refl (known : Set V) : Trace legal known known
  | step {start known : Set V} {v : V} :
      Trace legal start known → v ∉ known → legal known v →
      Trace legal start (insert v known)

omit [Fintype V] [DecidableEq V] in
theorem trace_composition {legal : Set V → V → Prop} {start boundary finish : Set V}
    (first : Trace legal start boundary) (second : Trace legal boundary finish) :
    Trace legal start finish := by
  induction second with
  | refl => exact first
  | step previous fresh valid ih => exact Trace.step ih fresh valid


/-! ## Semantic soundness of the closure rule

A row `r` is read as the integer linear constraint `x ↦ ∑ w, ∑ j, r w j * x w j`
on assignments `x : Row V`.  `pairingFunctional x` is that pairing viewed as a
linear functional in the row argument. -/

/-- The integer pairing `r ↦ ∑ w, ∑ j, r w j * x w j` of rows against an
    assignment (or translation) `x`. -/
def pairingFunctional (x : Row V) : Row V →ₗ[ℤ] ℤ where
  toFun r := ∑ w, ∑ j, r w j * x w j
  map_add' r s := by
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c r := by
    simp [mul_assoc, Finset.mul_sum, mul_add]

omit [DecidableEq V] in
theorem pairing_sub_right (x y r : Row V) :
    pairingFunctional (x - y) r = pairingFunctional x r - pairingFunctional y r := by
  simp [pairingFunctional, mul_sub, Finset.sum_sub_distrib]

theorem pairing_differenceRow (x : Row V) (v : V) :
    pairingFunctional x (differenceRow v) = x v 0 - x v 1 := by
  simp [pairingFunctional, differenceRow, Fin.sum_univ_two, sub_eq_add_neg,
    Finset.sum_add_distrib]

omit [DecidableEq V] in
theorem pairing_supported_eq_zero (known : Set V) (x correction : Row V)
    (hsupport : supportedOn known correction) (hx : ∀ w ∈ known, ∀ j, x w j = 0) :
    pairingFunctional x correction = 0 := by
  simp only [pairingFunctional, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro w _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hw : w ∈ known
  · simp [hx w hw j]
  · simp [hsupport w hw j]

/-- The official single-vertex closure rule, as replayed from an integer
    certificate: coefficients for the source rows, a correction supported on the
    known vertices and an arbitrary nonzero integer multiplier `a`. -/
def ForcingStep (rows : I → Row V) (known : Set V) (v : V) : Prop :=
  ∃ (coefficients : I → ℤ) (correction : Row V) (a : ℤ), a ≠ 0 ∧
    supportedOn known correction ∧
    combination rows coefficients + correction = a • differenceRow v

omit [Fintype V] in
/-- A replayed certificate step satisfies the official forcing predicate. -/
theorem forcingStep_officiallyForces {rows : I → Row V} {known : Set V} {v : V}
    (hv : v ∉ known) (h : ForcingStep rows known v) :
    ∃ coefficients : I → ℤ, OfficiallyForces known (combination rows coefficients) v := by
  obtain ⟨c, corr, a, ha, hs, hid⟩ := h
  exact ⟨c, checked_identity_forces known rows c corr v a ha hv hs hid⟩

/-- **Closure-rule soundness, homogeneous form, for any nonzero integer
    multiple.**  Every integer translation annihilated by all source rows and
    vanishing on the known vertices has equal coordinates at the forced vertex. -/
theorem forcingStep_sound {rows : I → Row V} {known : Set V} {v : V}
    (h : ForcingStep rows known v) (x : Row V)
    (hx : ∀ i, pairingFunctional x (rows i) = 0)
    (hknown : ∀ w ∈ known, ∀ j, x w j = 0) :
    x v 0 = x v 1 := by
  obtain ⟨c, corr, a, ha, hs, hid⟩ := h
  have h1 := congrArg (pairingFunctional x) hid
  rw [map_add, dual_annihilates_combination _ rows c hx,
    pairing_supported_eq_zero known x corr hs hknown, map_zsmul,
    pairing_differenceRow, zero_add, smul_eq_mul] at h1
  exact sub_eq_zero.mp (((mul_eq_zero.mp h1.symm).resolve_left ha))

/-- **Closure-rule soundness, affine form.**  Two integer assignments satisfying
    the same right-hand sides for every source row and agreeing on the known
    vertices have the same coordinate difference at the forced vertex.  The
    multiplier only has to be nonzero; it need not be a unit. -/
theorem forcingStep_sound_affine {rows : I → Row V} {known : Set V} {v : V}
    (h : ForcingStep rows known v) (x y : Row V)
    (hrows : ∀ i, pairingFunctional x (rows i) = pairingFunctional y (rows i))
    (hknown : ∀ w ∈ known, ∀ j, x w j = y w j) :
    x v 0 - x v 1 = y v 0 - y v 1 := by
  have := forcingStep_sound h (x - y)
    (fun i => by rw [pairing_sub_right, hrows i, sub_self])
    (fun w hw j => by simp [hknown w hw j])
  simp only [Pi.sub_apply] at this
  linarith

/-! ## Labelled dual cuts -/

/-- A labelled dual cut: an integer label on every vertex coordinate that is
    annihilated by every source row and vanishes on the known vertices. -/
def ValidDualCut (rows : I → Row V) (known : Set V) (label : Row V) : Prop :=
  (∀ i, pairingFunctional label (rows i) = 0) ∧ ∀ w ∈ known, ∀ j, label w j = 0

/-- **Labelled dual-cut validity.**  A valid labelled cut that distinguishes the
    two coordinates of `v` certifies that no integer certificate (with any
    nonzero multiplier) forces `v` from `known`. -/
theorem validDualCut_blocks {rows : I → Row V} {known : Set V} {label : Row V}
    (hcut : ValidDualCut rows known label) {v : V} (hv : label v 0 ≠ label v 1) :
    ¬ ForcingStep rows known v := by
  intro h
  obtain ⟨c, corr, a, ha, hs, hid⟩ := h
  exact dual_obstructs_forcing (pairingFunctional label) (combination rows c) corr v a ha
    (dual_annihilates_combination _ rows c hcut.1)
    (pairing_supported_eq_zero known label corr hs hcut.2)
    (by rw [pairing_differenceRow]; exact sub_ne_zero.mpr hv) hid

/-! ## Exact trace composition and trace soundness -/

omit [Fintype V] [DecidableEq V] in
/-- **Exact trace composition** of three staged traces: consecutive traces must
    meet at exactly the same boundary set. -/
theorem trace_composition_three {legal : Set V → V → Prop} {s b₁ b₂ f : Set V}
    (t₁ : Trace legal s b₁) (t₂ : Trace legal b₁ b₂) (t₃ : Trace legal b₂ f) :
    Trace legal s f :=
  trace_composition (trace_composition t₁ t₂) t₃

omit [Fintype V] [DecidableEq V] in
/-- Traces only enlarge the known set. -/
theorem trace_subset {legal : Set V → V → Prop} {s f : Set V}
    (t : Trace legal s f) : s ⊆ f := by
  induction t with
  | refl => exact le_rfl
  | step _ _ _ ih => exact ih.trans (Set.subset_insert _ _)

/-- **Trace soundness for diagonal-free translations.**  If a translation is
    annihilated by all source rows, vanishes on the start set, and vanishes at
    every vertex where its two coordinates agree, then it vanishes on every set
    reachable by a forcing trace. -/
theorem trace_preserves_vanishing {rows : I → Row V} {s f : Set V}
    (t : Trace (ForcingStep rows) s f) (x : Row V)
    (hx : ∀ i, pairingFunctional x (rows i) = 0)
    (hdiag : ∀ v, x v 0 = x v 1 → ∀ j, x v j = 0)
    (hstart : ∀ w ∈ s, ∀ j, x w j = 0) :
    ∀ w ∈ f, ∀ j, x w j = 0 := by
  induction t with
  | refl => exact hstart
  | @step known v _ _ valid ih =>
    intro w hw j
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hdiag w (forcingStep_sound valid x hx ih) j
    · exact ih w hw j

/-! ## Subset-translation obstruction -/

/-- The two coordinate sums of a row over a vertex block (its exposure). -/
def exposure (block : Finset V) (row : Row V) (j : Fin 2) : ℤ :=
  ∑ w ∈ block, row w j

theorem pairing_blockTranslation (block : Finset V) (qx qy : ℤ) (row : Row V) :
    pairingFunctional (blockTranslation block qx qy) row =
      qy * exposure block row 0 - qx * exposure block row 1 := by
  simp only [pairingFunctional, LinearMap.coe_mk, AddHom.coe_mk, exposure,
    blockTranslation, Fin.sum_univ_two]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ block)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun w => w ∉ block))
    (fun w hw => by simp [(Finset.mem_filter.mp hw).2])]
  rw [add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  apply Finset.sum_congr rfl
  intro w hw
  simp [hw]
  ring

/-- **Subset-translation obstruction.**  Let a forcing trace start at `start`
    and reach some vertex of a block `S` disjoint from `start`.  Then for every
    legal direction `(qx, qy)` (i.e. `qx + qy ≠ 0`) some source row has nonzero
    pairing `qy * Σ_S row·0 - qx * Σ_S row·1` with the block translation. -/
theorem subset_translation_obstruction {rows : I → Row V} {start finish : Set V}
    (t : Trace (ForcingStep rows) start finish) (S : Finset V)
    (hdisj : ∀ w ∈ S, w ∉ start) (hreach : ∃ v ∈ S, v ∈ finish)
    (qx qy : ℤ) (hlegal : qx + qy ≠ 0) :
    ∃ i, qy * exposure S (rows i) 0 - qx * exposure S (rows i) 1 ≠ 0 := by
  by_contra hno
  push_neg at hno
  obtain ⟨v, hvS, hvf⟩ := hreach
  have hx : ∀ i, pairingFunctional (blockTranslation S qx qy) (rows i) = 0 := fun i => by
    rw [pairing_blockTranslation]; exact hno i
  have hdiag : ∀ w, blockTranslation S qx qy w 0 = blockTranslation S qx qy w 1 →
      ∀ j, blockTranslation S qx qy w j = 0 := by
    intro w hw j
    by_cases hwS : w ∈ S
    · exact absurd (sub_eq_zero.mpr hw)
        (block_translation_distinguishes_inside S qx qy hlegal w hwS)
    · exact block_translation_zero_outside S qx qy w hwS j
  have hstart : ∀ w ∈ start, ∀ j, blockTranslation S qx qy w j = 0 := by
    intro w hw j
    exact block_translation_zero_outside S qx qy w (fun hwS => hdisj w hwS hw) j
  have h0 := trace_preserves_vanishing t _ hx hdiag hstart v hvf
  exact block_translation_distinguishes_inside S qx qy hlegal v hvS (by rw [h0 0, h0 1]; simp)

omit [Fintype V] [DecidableEq V] in
/-- Pure integer lemma: exposure vectors meeting every legal line have rank two
    or lie on the direction `(1, -1)` without all vanishing. -/
theorem exposure_rank_of_legal_lines (e0 e1 : I → ℤ)
    (key : ∀ qx qy : ℤ, qx + qy ≠ 0 → ∃ i, qy * e0 i - qx * e1 i ≠ 0) :
    (∃ i k, e0 i * e1 k - e1 i * e0 k ≠ 0) ∨
      ((∀ i, e0 i + e1 i = 0) ∧ ∃ i, e0 i ≠ 0) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hdet, hdisc⟩ := hcon
  by_cases hall : ∀ i, e0 i = 0 ∧ e1 i = 0
  · obtain ⟨i, hi⟩ := key 1 0 (by norm_num)
    exact hi (by rw [(hall i).2]; ring)
  · push_neg at hall
    obtain ⟨k, hk⟩ := hall
    by_cases hsum : e0 k + e1 k = 0
    · have hk0 : e0 k ≠ 0 := fun h0 => hk h0 (by linarith)
      have hline : ∀ i, e0 i + e1 i = 0 := by
        intro i
        have hd := hdet k i
        have hk1 : e1 k = -e0 k := by linarith
        rw [hk1] at hd
        have : e0 k * (e0 i + e1 i) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hk0
      exact hk0 (hdisc hline k)
    · obtain ⟨i, hi⟩ := key (e0 k) (e1 k) hsum
      exact hi (by linarith [hdet k i])

/-- **Rank form of the obstruction.**  Under the hypotheses of
    `subset_translation_obstruction`, the integer exposure vectors
    `(Σ_S row·0, Σ_S row·1)` of the source rows either have rank two (two of them
    with nonzero determinant), or they all lie on the disclosure direction
    `(1, -1)` and at least one of them is nonzero. -/
theorem subset_exposure_rank_two_or_disclosure {rows : I → Row V} {start finish : Set V}
    (t : Trace (ForcingStep rows) start finish) (S : Finset V)
    (hdisj : ∀ w ∈ S, w ∉ start) (hreach : ∃ v ∈ S, v ∈ finish) :
    (∃ i k, exposure S (rows i) 0 * exposure S (rows k) 1 -
        exposure S (rows i) 1 * exposure S (rows k) 0 ≠ 0) ∨
      ((∀ i, exposure S (rows i) 0 + exposure S (rows i) 1 = 0) ∧
        ∃ i, exposure S (rows i) 0 ≠ 0) := by
  exact exposure_rank_of_legal_lines _ _ (subset_translation_obstruction t S hdisj hreach)

/-- The disclosure alternative cannot be dropped: a single vertex can be forced
    by its own difference row, whose exposure `(1, -1)` has rank one. -/
theorem disclosure_alternative_needed :
    ∃ (rows : Unit → Row (Fin 1)),
      Trace (ForcingStep rows) ∅ Set.univ ∧
      ∀ i k, exposure {0} (rows i) 0 * exposure {0} (rows k) 1 -
        exposure {0} (rows i) 1 * exposure {0} (rows k) 0 = 0 := by
  refine ⟨fun _ => differenceRow 0, ?_, ?_⟩
  · have hstep : ForcingStep (fun _ : Unit => differenceRow (0 : Fin 1)) ∅ 0 :=
      ⟨fun _ => 1, 0, 1, one_ne_zero, fun _ _ _ => rfl, by
        simp [combination]⟩
    have := Trace.step (Trace.refl (legal := ForcingStep _) ∅) (Set.notMem_empty 0) hstep
    have huniv : insert (0 : Fin 1) (∅ : Set (Fin 1)) = Set.univ := by
      ext w; simp [Fin.fin_one_eq_zero w]
    rwa [huniv] at this
  · intro i k; simp [exposure, differenceRow]

/-! ## Prefix-constant lifting by a coordinate map -/

omit [Fintype V] in
/-- A translation that is constant on a block of a coordinate space `U` lifts
    along any coordinate map `φ : V → U` to the block translation of the
    preimage block. -/
theorem blockTranslation_comap {U : Type*} [DecidableEq U] (φ : V → U)
    (B : Finset U) (blockV : Finset V) (hblock : ∀ v, v ∈ blockV ↔ φ v ∈ B)
    (qx qy : ℤ) :
    blockTranslation blockV qx qy = fun v j => blockTranslation B qx qy (φ v) j := by
  funext v j
  simp [blockTranslation, hblock v]

/-- The prefix slab `{v | level v < k}` for a level (coordinate) map. -/
def prefixSlab (level : V → ℕ) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => level v < k)

/-- The prefix-slab translation is the lift, along `level`, of the
    prefix-constant translation on `ℕ`. -/
theorem prefixSlab_translation_lift (level : V → ℕ) (k : ℕ) (qx qy : ℤ) :
    blockTranslation (prefixSlab level k) qx qy =
      fun v j => blockTranslation (Finset.range k) qx qy (level v) j := by
  classical
  exact blockTranslation_comap level (Finset.range k) (prefixSlab level k)
    (fun v => by simp [prefixSlab]) qx qy

/-- **Prefix-slab obstruction**, the specialisation of the subset-translation
    obstruction obtained through the level coordinate map. -/
theorem prefix_slab_obstruction {rows : I → Row V} {start finish : Set V}
    (t : Trace (ForcingStep rows) start finish) (level : V → ℕ) (k : ℕ)
    (hdisj : ∀ w, level w < k → w ∉ start) (hreach : ∃ v, level v < k ∧ v ∈ finish)
    (qx qy : ℤ) (hlegal : qx + qy ≠ 0) :
    ∃ i, qy * exposure (prefixSlab level k) (rows i) 0 -
      qx * exposure (prefixSlab level k) (rows i) 1 ≠ 0 :=
  subset_translation_obstruction t (prefixSlab level k)
    (fun w hw => hdisj w (Finset.mem_filter.mp hw).2)
    (by obtain ⟨v, hv, hf⟩ := hreach; exact ⟨v, by simp [prefixSlab, hv], hf⟩)
    qx qy hlegal

end Arith
