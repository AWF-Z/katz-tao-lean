module
public import RequestProject.VarSlab

/-!
# Vertex maps, literal forcing with an initial known set, and rank bookkeeping

* `pushRow π`: the push-forward of rows along a vertex map `π : V → V'`
  (`(π_* f)(w, b) = Σ_{π v = w} f (v, b)`); it sends `x_v ↦ x_{π v}`, singleton rows to
  singleton rows and edge rows to the rows of the image edges (a loop gives `0`).
* Relabeling along a bijection preserves every robust run and every counted event
  (`activeCount_relabel`).
* `GLegalT E R T seq`: literal legality of a forcing sequence when the vertices of `T` are
  initially known (the definition mirrors `GLegal`, with `T` added to the known set);
  `LegalFrom` is an equivalent recursive form (`legalT_iff`).
* `legal_push`: if a vertex map sends every original row into the new program's span (with
  known sets mapped), every legal forcing sequence maps to a legal one, skipping already-known
  images; a complete sequence maps to a complete one when `π` is surjective.
* `rank_count`: for a complete legal sequence from `T`,
  `2|V| + |F| ≤ m + r + 2|T| + k`, where `F` is any set of edges with both endpoints in `T` and
  `k` is the number of counted (rank-raising) forces.
-/

@[expose] public section

namespace Forcing

open Submodule Module

/-! ### Push-forward of rows -/

section Push

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype V]

/-- Push-forward of rows along a vertex map. -/
def pushRow (π : V → V') : GRow V →ₗ[ℚ] GRow V' where
  toFun f p := ∑ v ∈ Finset.univ.filter (fun v => π v = p.1), f (v, p.2)
  map_add' f g := by funext p; simp [Finset.sum_add_distrib]
  map_smul' r f := by funext p; simp [Finset.mul_sum]

lemma pushRow_single (π : V → V') (v : V) (b : Bool) :
    pushRow π (Pi.single (v, b) 1) = Pi.single (π v, b) 1 := by
  funext ⟨w, b'⟩
  simp only [pushRow, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_filter, Finset.sum_eq_single v]
  · by_cases h : π v = w
    · by_cases hb : b' = b <;> simp [h, hb]
    · have h' : w ≠ π v := fun h' => h h'.symm
      simp [h, h']
  · intro v' _ hv'; simp [hv']
  · intro hv; simp at hv

lemma pushRow_gx (π : V → V') (v : V) : pushRow π (gx v) = gx (π v) := pushRow_single π v false

lemma pushRow_gy (π : V → V') (v : V) : pushRow π (gy v) = gy (π v) := pushRow_single π v true

lemma pushRow_gsing (π : V → V') (v : V) (a b : ℚ) :
    pushRow π (gsing v a b) = gsing (π v) a b := by
  simp [gsing, pushRow_gx, pushRow_gy]

/-- The image of an edge under a vertex map (same label). -/
def Edge.map (π : V → V') (e : Edge V) : Edge V' := ⟨π e.src, π e.dst, e.a, e.b⟩

lemma pushRow_edge (π : V → V') (e : Edge V) : pushRow π e.row = (e.map π).row := by
  simp [Edge.row, Edge.map, pushRow_gx, pushRow_gy]

omit [Fintype V] [DecidableEq V'] in
lemma Edge.row_loop (e : Edge V) (h : e.src = e.dst) : e.row = 0 := by
  simp [Edge.row, h]

end Push

/-! ### Relabeling along a bijection -/

section Relabel

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype V] [Fintype V']

/-- Image of an operation under a vertex map. -/
def Op.map (π : V → V') : Op V → Op V'
  | .native v a b => .native (π v) a b
  | .grant v => .grant (π v)

omit [DecidableEq V] [DecidableEq V'] [Fintype V] [Fintype V'] in
lemma Op.map_proper (π : V → V') (o : Op V) (h : o.Proper) : (o.map π).Proper := by
  cases o <;> exact h

lemma pushRow_injective (σ : V ≃ V') : Function.Injective (pushRow σ) := by
  have hinv : ∀ f, pushRow σ.symm (pushRow σ f) = f := by
    intro f
    have h1 : (pushRow σ.symm ∘ₗ pushRow σ) = LinearMap.id := by
      apply LinearMap.pi_ext'
      intro p
      apply LinearMap.ext_ring
      obtain ⟨v, b⟩ := p
      simp [pushRow_single]
    exact congrArg (fun L => L f) h1
  intro f g h
  rw [← hinv f, ← hinv g, h]

omit [Fintype V'] in
lemma stepSpan_relabel (σ : V ≃ V') (S : Submodule ℚ (GRow V)) (o : Op V) :
    stepSpan (map (pushRow σ) S) (o.map σ) = map (pushRow σ) (stepSpan S o) := by
  cases o with
  | native v a b =>
    simp [stepSpan, Op.map, Submodule.map_sup, map_span, Set.image_singleton, pushRow_gsing]
  | grant v =>
    simp [stepSpan, Op.map, Submodule.map_sup, map_span, Set.image_insert_eq,
      Set.image_singleton, pushRow_gx, pushRow_gy]

omit [Fintype V'] in
lemma runSpan_relabel (σ : V ≃ V') (ops : List (Op V)) :
    ∀ S : Submodule ℚ (GRow V),
      runSpan (map (pushRow σ) S) (ops.map (Op.map σ)) = map (pushRow σ) (runSpan S ops) := by
  induction ops with
  | nil => intro S; rfl
  | cons o os ih =>
    intro S
    simp only [List.map_cons, runSpan, stepSpan_relabel, ih]

lemma mem_map_relabel (σ : V ≃ V') (S : Submodule ℚ (GRow V)) (f : GRow V) :
    pushRow σ f ∈ map (pushRow σ) S ↔ f ∈ S :=
  ⟨fun h => by
    obtain ⟨g, hg, hgf⟩ := mem_map.1 h
    rwa [← pushRow_injective σ hgf], fun h => mem_map_of_mem h⟩

lemma isActive_relabel (σ : V ≃ V') (S : Submodule ℚ (GRow V)) (o : Op V) :
    IsActive (map (pushRow σ) S) (o.map σ) ↔ IsActive S o := by
  cases o with
  | native => simp [IsActive, Op.map]
  | grant v =>
    simp only [IsActive, Op.map]
    rw [← pushRow_gx, ← pushRow_gy, ← map_sub, mem_map_relabel, mem_map_relabel]

/-- **Relabeling invariance** of counted events. -/
lemma activeCount_relabel (σ : V ≃ V') (ops : List (Op V)) :
    ∀ S : Submodule ℚ (GRow V),
      activeCount (map (pushRow σ) S) (ops.map (Op.map σ)) = activeCount S ops := by
  classical
  induction ops with
  | nil => intro S; rfl
  | cons o os ih =>
    intro S
    simp only [List.map_cons, activeCount, stepSpan_relabel, ih]
    by_cases h : IsActive S o
    · rw [if_pos ((isActive_relabel σ S o).2 h), if_pos h]
    · rw [if_neg (fun h' => h ((isActive_relabel σ S o).1 h')), if_neg h]

omit [Fintype V'] in
lemma edgeSpan_relabel {ι : Type*} (σ : V ≃ V') (E : ι → Edge V) :
    edgeSpan (fun k => (E k).map σ) = map (pushRow σ) (edgeSpan E) := by
  simp only [edgeSpan, map_span]
  congr 1
  ext f
  simp [pushRow_edge]

end Relabel

/-! ### Literal forcing with an initial known set -/

section Literal

variable {V : Type*} [DecidableEq V] {ι : Type*}

/-- **Literal legality with an initial known set `T`.**  The `j`-th marked vertex is not yet
known (neither in `T` nor among the first `j` marked vertices) and its row `x_v - y_v` lies in
the span of all edge rows, all native rows and both unit rows of every known vertex. -/
def GLegalT (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (T : Set V) (seq : List V) : Prop :=
  ∀ j (hj : j < seq.length),
    seq[j] ∉ T ∪ {v | v ∈ seq.take j} ∧
      gx seq[j] - gy seq[j] ∈ GW E R (T ∪ {v | v ∈ seq.take j})

/-- Every vertex is initially known or marked. -/
def GMarksAllT (T : Set V) (seq : List V) : Prop := ∀ v : V, v ∈ T ∨ v ∈ seq

/-- Recursive form of legality. -/
def LegalFrom (E : ι → Edge V) (R : List (V × ℚ × ℚ)) : Set V → List V → Prop
  | _, [] => True
  | K, v :: vs => v ∉ K ∧ gx v - gy v ∈ GW E R K ∧ LegalFrom E R (insert v K) vs

lemma legalT_iff (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (seq : List V) :
    ∀ T : Set V, GLegalT E R T seq ↔ LegalFrom E R T seq := by
  induction seq with
  | nil => intro T; simp [GLegalT, LegalFrom]
  | cons v vs ih =>
    intro T
    have hset : ∀ j, T ∪ {w | w ∈ (v :: vs).take (j + 1)} = insert v T ∪ {w | w ∈ vs.take j} := by
      intro j
      ext w
      simp only [List.take_succ_cons, List.mem_cons, Set.mem_union, Set.mem_setOf_eq,
        Set.mem_insert_iff]
      tauto
    rw [LegalFrom, ← ih]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := (h 0 (by simp)).1
        simpa using this
      · have := (h 0 (by simp)).2
        simpa using this
      · intro j hj
        have := h (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rwa [hset] at this
    · rintro ⟨h1, h2, h3⟩ j hj
      cases j with
      | zero => simpa using ⟨h1, h2⟩
      | succ j =>
        simp only [List.getElem_cons_succ]
        rw [hset]
        exact h3 j (by simp at hj; omega)

lemma knownRows_insert (v : V) (K : Set V) :
    knownRows (insert v K) = knownRows K ∪ {gx v, gy v} := by
  ext f
  simp only [knownRows, Set.mem_insert_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨w, rfl | hw, h⟩
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inl ⟨w, hw, h⟩
  · rintro (⟨w, hw, h⟩ | h | h)
    · exact ⟨w, Or.inr hw, h⟩
    · exact ⟨v, Or.inl rfl, Or.inl h⟩
    · exact ⟨v, Or.inl rfl, Or.inr h⟩

lemma GW_insert (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (v : V) (K : Set V) :
    GW E R (insert v K) = stepSpan (GW E R K) (.grant v) := by
  simp only [GW, stepSpan, knownRows_insert, ← span_union, Set.union_assoc]

lemma GW_mono (E : ι → Edge V) (R : List (V × ℚ × ℚ)) {K K' : Set V} (h : K ⊆ K') :
    GW E R K ≤ GW E R K' := by
  apply span_mono
  refine Set.union_subset_union_right _ ?_
  rintro f ⟨w, hw, hf⟩
  exact ⟨w, h hw, hf⟩

/-- The literal span with known set `T` is the robust run of the natives and the grants of `T`
from the bare edge span. -/
lemma runSpan_pre (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (T : Finset V) :
    runSpan (edgeSpan E) (R.map (fun e => Op.native e.1 e.2.1 e.2.2) ++ T.toList.map Op.grant) =
      GW E R (T : Set V) := by
  rw [runSpan_literal]
  congr 1
  ext v
  simp

end Literal

/-! ### Pushing a legal sequence along a vertex map -/

section LegalPush

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] [Fintype V] {ι ι' : Type*}

/-- If every literal span is pushed into the corresponding literal span of the image program,
every legal sequence maps to a legal sequence (already-known images are skipped). -/
lemma legal_push (π : V → V') (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (E' : ι' → Edge V')
    (R' : List (V' × ℚ × ℚ))
    (hpush : ∀ K : Set V, map (pushRow π) (GW E R K) ≤ GW E' R' (π '' K)) :
    ∀ (seq : List V) (K : Set V) (K' : Set V'), π '' K ⊆ K' → LegalFrom E R K seq →
      ∃ seq' : List V', LegalFrom E' R' K' seq' ∧
        ∀ w, (w ∈ K' ∨ w ∈ π '' {v | v ∈ seq}) → (w ∈ K' ∨ w ∈ seq') := by
  intro seq
  induction seq with
  | nil =>
    intro K K' _ _
    exact ⟨[], trivial, fun w h => by simpa using h⟩
  | cons v vs ih =>
    intro K K' hKK' hleg
    obtain ⟨_, hδ, hrest⟩ := hleg
    have hδ' : gx (π v) - gy (π v) ∈ GW E' R' K' := by
      have := hpush K (mem_map_of_mem hδ)
      rw [map_sub, pushRow_gx, pushRow_gy] at this
      exact GW_mono E' R' hKK' this
    by_cases hv : π v ∈ K'
    · have hsub : π '' (insert v K) ⊆ K' := by
        rw [Set.image_insert_eq]
        exact Set.insert_subset hv hKK'
      obtain ⟨seq', h1, h2⟩ := ih (insert v K) K' hsub hrest
      refine ⟨seq', h1, fun w hw => h2 w ?_⟩
      rcases hw with hw | ⟨u, hu, rfl⟩
      · exact Or.inl hw
      · simp only [List.mem_cons, Set.mem_setOf_eq] at hu
        rcases hu with rfl | hu
        · exact Or.inl hv
        · exact Or.inr ⟨u, hu, rfl⟩
    · have hsub : π '' (insert v K) ⊆ insert (π v) K' := by
        rw [Set.image_insert_eq]
        exact Set.insert_subset_insert hKK'
      obtain ⟨seq', h1, h2⟩ := ih (insert v K) (insert (π v) K') hsub hrest
      refine ⟨π v :: seq', ⟨hv, hδ', h1⟩, fun w hw => ?_⟩
      have : w ∈ insert (π v) K' ∨ w ∈ seq' := by
        apply h2
        rcases hw with hw | ⟨u, hu, rfl⟩
        · exact Or.inl (Set.mem_insert_of_mem _ hw)
        · simp only [List.mem_cons, Set.mem_setOf_eq] at hu
          rcases hu with rfl | hu
          · exact Or.inl (Set.mem_insert _ _)
          · exact Or.inr ⟨u, hu, rfl⟩
      rcases this with (rfl | h) | h
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- A sufficient generator-level criterion for `hpush`. -/
lemma push_GW_le (π : V → V') (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (E' : ι' → Edge V')
    (R' : List (V' × ℚ × ℚ))
    (hE : ∀ k, (E k).src = (E k).dst ∨ ((E k).map π).row ∈ edgeSpan E' ∨
      ((E k).map π).src = ((E k).map π).dst)
    (hR : ∀ e ∈ R, (π e.1, e.2.1, e.2.2) ∈ R') (K : Set V) :
    map (pushRow π) (GW E R K) ≤ GW E' R' (π '' K) := by
  rw [GW, map_span, span_le]
  rintro _ ⟨f, hf, rfl⟩
  rcases hf with (⟨k, rfl⟩ | ⟨e, he, rfl⟩) | ⟨w, hw, rfl | rfl⟩
  · rw [pushRow_edge]
    rcases hE k with h | h | h
    · have : ((E k).map π).src = ((E k).map π).dst := by simp [Edge.map, h]
      rw [Edge.row_loop _ this]; exact zero_mem _
    · have hle : edgeSpan E' ≤ GW E' R' (π '' K) := span_mono (fun f hf =>
        Or.inl (Or.inl hf))
      exact hle h
    · rw [Edge.row_loop _ h]; exact zero_mem _
  · rw [pushRow_gsing]
    exact subset_span (Or.inl (Or.inr ⟨_, hR e he, rfl⟩))
  · rw [pushRow_gx]
    exact subset_span (Or.inr ⟨π w, ⟨w, hw, rfl⟩, Or.inl rfl⟩)
  · rw [pushRow_gy]
    exact subset_span (Or.inr ⟨π w, ⟨w, hw, rfl⟩, Or.inr rfl⟩)

end LegalPush

/-! ### Rank bookkeeping with an initial known set -/

section Rank

variable {V : Type*} [DecidableEq V] [Fintype V] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Along a legal sequence, the final rank is at most the initial rank plus the number of
counted events. -/
lemma finrank_legal_le (E : ι → Edge V) (R : List (V × ℚ × ℚ)) :
    ∀ (seq : List V) (K : Set V), LegalFrom E R K seq →
      finrank ℚ (GW E R (K ∪ {v | v ∈ seq})) ≤
        finrank ℚ (GW E R K) + activeCount (GW E R K) (seq.map .grant) := by
  classical
  intro seq
  induction seq with
  | nil =>
    intro K _
    have : K ∪ {v | v ∈ ([] : List V)} = K := by ext; simp
    rw [this]; simp [activeCount]
  | cons v vs ih =>
    intro K hleg
    obtain ⟨_, hδ, hrest⟩ := hleg
    have h1 := ih (insert v K) hrest
    have hset : insert v K ∪ {w | w ∈ vs} = K ∪ {w | w ∈ v :: vs} := by
      ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons]; tauto
    rw [hset, GW_insert] at h1
    have h2 := finrank_grant_le (GW E R K) v hδ
    simp only [List.map_cons, activeCount]
    omega

lemma finrank_knownRows_le (T : Finset V) :
    finrank ℚ (span ℚ (knownRows (T : Set V))) ≤ 2 * T.card := by
  classical
  have hset : knownRows (T : Set V) = ↑(T.image gx ∪ T.image gy) := by
    ext f
    simp only [knownRows, Finset.coe_union, Finset.coe_image, Set.mem_setOf_eq, Set.mem_union,
      Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, hv, Or.inl rfl⟩
      · exact ⟨v, hv, Or.inr rfl⟩
  rw [hset]
  have h := finrank_span_finset_le_card (R := ℚ) (T.image gx ∪ T.image gy)
  have h2 := Finset.card_union_le (T.image gx) (T.image gy)
  have h3 := Finset.card_image_le (s := T) (f := gx)
  have h4 := Finset.card_image_le (s := T) (f := gy)
  simp only [Set.finrank] at h
  omega

lemma finrank_span_natRows_le' (R : List (V × ℚ × ℚ)) :
    finrank ℚ (span ℚ (natRows R)) ≤ R.length := by
  classical
  have hset : natRows R = ↑((R.map fun e => gsing e.1 e.2.1 e.2.2).toFinset) := by
    ext f
    simp [natRows, eq_comm]
  rw [hset]
  have := finrank_span_finset_le_card (R := ℚ) ((R.map fun e => gsing e.1 e.2.1 e.2.2).toFinset)
  simp only [Set.finrank] at this
  exact this.trans ((List.toFinset_card_le _).trans (by simp))

/-- Initial rank: the edges of `F` (both endpoints known) add nothing beyond the known rows. -/
lemma finrank_GW_init_le (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (T : Finset V)
    (F : Finset ι) (hF : ∀ k ∈ F, (E k).src ∈ T ∧ (E k).dst ∈ T) :
    finrank ℚ (GW E R (T : Set V)) + F.card ≤ Fintype.card ι + R.length + 2 * T.card := by
  classical
  set A : Submodule ℚ (GRow V) := span ℚ (Set.range fun k : {k // k ∉ F} => (E k).row)
  have hle : GW E R (T : Set V) ≤ A ⊔ span ℚ (natRows R) ⊔ span ℚ (knownRows (T : Set V)) := by
    rw [GW, span_le]
    rintro f ((⟨k, rfl⟩ | hf) | hf)
    · by_cases hk : k ∈ F
      · apply mem_sup_right
        obtain ⟨hs, hd⟩ := hF k hk
        simp only [Edge.row]
        have hxs : gx (E k).src ∈ span ℚ (knownRows (T : Set V)) :=
          subset_span ⟨_, hs, Or.inl rfl⟩
        have hxd : gx (E k).dst ∈ span ℚ (knownRows (T : Set V)) :=
          subset_span ⟨_, hd, Or.inl rfl⟩
        have hys : gy (E k).src ∈ span ℚ (knownRows (T : Set V)) :=
          subset_span ⟨_, hs, Or.inr rfl⟩
        have hyd : gy (E k).dst ∈ span ℚ (knownRows (T : Set V)) :=
          subset_span ⟨_, hd, Or.inr rfl⟩
        exact add_mem (smul_mem _ _ (sub_mem hxs hxd)) (smul_mem _ _ (sub_mem hys hyd))
      · exact mem_sup_left (mem_sup_left (subset_span ⟨⟨k, hk⟩, rfl⟩))
    · exact mem_sup_left (mem_sup_right (subset_span hf))
    · exact mem_sup_right (subset_span hf)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (A ⊔ span ℚ (natRows R))
    (span ℚ (knownRows (T : Set V)))
  have h3 := Submodule.finrank_add_le_finrank_add_finrank A (span ℚ (natRows R))
  have h4 : finrank ℚ A ≤ Fintype.card {k // k ∉ F} := by
    have := finrank_range_le_card (R := ℚ) (fun k : {k // k ∉ F} => (E k).row)
    simpa [Set.finrank] using this
  have h5 : Fintype.card {k // k ∉ F} = Fintype.card ι - F.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have h6 : F.card ≤ Fintype.card ι := Finset.card_le_univ F
  have h7 := finrank_span_natRows_le' R
  have h8 := finrank_knownRows_le T
  omega

/-- **Rank count.**  For a complete legal sequence from the known set `T` and any set `F` of
edges with both endpoints in `T`: `2|V| + |F| ≤ m + r + 2|T| + k`, with `k` the number of
counted forces. -/
theorem rank_count (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (T : Finset V) (seq : List V)
    (hleg : GLegalT E R (T : Set V) seq) (hall : GMarksAllT (T : Set V) seq)
    (F : Finset ι) (hF : ∀ k ∈ F, (E k).src ∈ T ∧ (E k).dst ∈ T) :
    2 * Fintype.card V + F.card ≤ Fintype.card ι + R.length + 2 * T.card +
      activeCount (GW E R (T : Set V)) (seq.map .grant) := by
  have h1 := finrank_legal_le E R seq _ ((legalT_iff E R seq _).1 hleg)
  have htop : GW E R ((T : Set V) ∪ {v | v ∈ seq}) = ⊤ :=
    GW_eq_top_of_all E R (fun v => (hall v).elim Or.inl (fun h => Or.inr h))
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 := finrank_GW_init_le E R T F hF
  simp only [Fintype.card_prod, Fintype.card_bool] at h1
  omega

end Rank

/-! ### Counting only events at selected vertices along a literal run -/

section NoActive

variable {V : Type*} [DecidableEq V] {ι : Type*}

/-- If no state `GW E R K'` admits a counted event at a vertex satisfying `p`, then a literal run
has no counted events at such vertices. -/
lemma activeCountP_eq_zero (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (p : V → Prop)
    (h : ∀ (K' : Set V) v, p v → ¬ (gx v - gy v ∈ GW E R K' ∧ gx v ∉ GW E R K')) :
    ∀ (seq : List V) (K : Set V), activeCountP p (GW E R K) (seq.map .grant) = 0 := by
  classical
  intro seq
  induction seq with
  | nil => intro K; rfl
  | cons v vs ih =>
    intro K
    simp only [List.map_cons, activeCountP, ← GW_insert, ih, add_zero]
    rw [if_neg]
    rintro ⟨hp, h1, h2⟩
    exact h K v hp ⟨h1, h2⟩

end NoActive

end Forcing
