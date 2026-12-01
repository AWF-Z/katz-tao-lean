import ArithSoundness

/-!
# Forest staged-forcing cost theorem

Model.  Source rows are the original atomic rows only: an edge `(u, w, q)`
contributes the row `+q` at `u`, `-q` at `w`; a singleton disclosure `(w, s)`
contributes `s` at `w`.  Every direction is legal, `q₀ + q₁ ≠ 0` (never
parallel to `(1, -1)`).  Forcing is the unchanged `ForcingStep`/`Trace` of
`ArithSoundness.lean` (integer certificates, any nonzero multiplier, correction
supported on known vertices).  The forest is given by the explicit certificate
`IsHeightForest h E`.

Proof route: the same highest-leaf removal induction, stated dually for translations.
For rational translations `x` annihilated by the rows and vanishing on the
known set `K`, the set of values `x_v` is cut out by legal perpendiculars, so it
is never exactly the diagonal line.  Hence, in a forest, a step that forces
`x_v0 = x_v1` already forces `x_v = 0` (`forest_feasible`, by removing a
highest leaf edge).  Along a full trace the space of such translations therefore
never shrinks, so the translations vanishing on `T` are only `0`, and the
linear map `x ↦ (row pairings, x|T)` is injective; comparing dimensions gives
`2 n ≤ m + r + 2 t`.
-/

namespace Arith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Atomic rows of a labelled graph -/

/-- A labelled edge `(u, w, q)`; its row constrains `q · (x_u - x_w)`. -/
abbrev Edge (V : Type*) := V × V × (Fin 2 → ℤ)

/-- A singleton disclosure `(w, s)`; its row constrains `s · x_w`. -/
abbrev Disc (V : Type*) := V × (Fin 2 → ℤ)

/-- A legal (proper) direction: not parallel to `(1, -1)`, i.e. `q₀ + q₁ ≠ 0`
    (in particular it is nonzero). -/
def IsProperDir (q : Fin 2 → ℤ) : Prop := q 0 + q 1 ≠ 0

/-- The atomic edge row: `+q` at `u`, `-q` at `w`. -/
def edgeRow (e : Edge V) : Row V := fun w j =>
  (if w = e.1 then e.2.2 j else 0) - (if w = e.2.1 then e.2.2 j else 0)

/-- The atomic singleton-disclosure row: `s` at `w`. -/
def discRow (d : Disc V) : Row V := fun w j => if w = d.1 then d.2 j else 0

/-- The source rows of a labelled graph: one row per listed edge and one row per
    listed disclosure (the list may repeat disclosures). -/
def atomicRows (E : List (Edge V)) (D : List (Disc V)) :
    Fin E.length ⊕ Fin D.length → Row V
  | Sum.inl i => edgeRow (E.get i)
  | Sum.inr k => discRow (D.get k)

/-- The higher endpoint of an edge with respect to a height function. -/
def topEnd (h : V → ℕ) (e : Edge V) : V := if h e.2.1 < h e.1 then e.1 else e.2.1

/-- Explicit finite forest condition.  There is a height function such that
    every edge joins two vertices of different heights, and no two listed edges
    share their higher endpoint (each vertex has at most one lower neighbour).
    This excludes loops, repeated/parallel edges and cycles (the highest vertex
    of a cycle would have two lower neighbours); conversely every finite forest
    satisfies it with `h` = depth from a chosen root in each component. -/
def IsHeightForest (h : V → ℕ) (E : List (Edge V)) : Prop :=
  (∀ e ∈ E, h e.1 ≠ h e.2.1) ∧ E.Pairwise (fun e e' => topEnd h e ≠ topEnd h e')

/-! ## Rational translations -/

/-- Dot product on `ℚ²`. -/
def dotQ (s y : Fin 2 → ℚ) : ℚ := s 0 * y 0 + s 1 * y 1

/-- Cast of an integer direction. -/
def castDir (q : Fin 2 → ℤ) : Fin 2 → ℚ := fun j => (q j : ℚ)

/-- Rational translations compatible with the edge rows of `E` and with a set
    of (rational) local disclosure constraints. -/
def Adm (E : List (Edge V)) (Dset : Set (V × (Fin 2 → ℚ))) (x : V → Fin 2 → ℚ) : Prop :=
  (∀ e ∈ E, dotQ (castDir e.2.2) (x e.1) = dotQ (castDir e.2.2) (x e.2.1)) ∧
    ∀ d ∈ Dset, dotQ d.2 (x d.1) = 0

theorem local_perp (S : Set (Fin 2 → ℚ)) (hS : ∀ s ∈ S, s 0 + s 1 ≠ 0)
    (y : Fin 2 → ℚ) (hy : ∀ s ∈ S, dotQ s y = 0)
    (hdiag : ∀ z : Fin 2 → ℚ, (∀ s ∈ S, dotQ s z = 0) → z 0 = z 1) : y = 0 := by
  have hy01 := hdiag y hy
  by_cases hy0 : y 0 = 0
  · funext j; fin_cases j
    · exact hy0
    · simp [← hy01, hy0]
  · have hempty : ∀ s ∈ S, False := by
      intro s hs
      have := hy s hs
      simp only [dotQ, ← hy01] at this
      exact hS s hs (by
        have : (s 0 + s 1) * y 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hy0)
    have := hdiag ![1, 0] (fun s hs => (hempty s hs).elim)
    simp at this

theorem dotQ_smul (s y : Fin 2 → ℚ) (c : ℚ) : dotQ s (c • y) = c * dotQ s y := by
  simp only [dotQ, Pi.smul_apply, smul_eq_mul]; ring

theorem dotQ_zero (s : Fin 2 → ℚ) : dotQ s 0 = 0 := by simp [dotQ]

omit [Fintype V] [DecidableEq V] in
theorem adm_smul {E : List (Edge V)} {Dset : Set (V × (Fin 2 → ℚ))} {x : V → Fin 2 → ℚ}
    (hx : Adm E Dset x) (c : ℚ) : Adm E Dset (c • x) := by
  refine ⟨fun e he => ?_, fun d hd => ?_⟩
  · simp only [Pi.smul_apply, dotQ_smul, hx.1 e he]
  · simp only [Pi.smul_apply, dotQ_smul, hx.2 d hd, mul_zero]

omit [Fintype V] [DecidableEq V] in
theorem adm_zero (E : List (Edge V)) (Dset : Set (V × (Fin 2 → ℚ))) : Adm E Dset 0 :=
  ⟨fun _ _ => by simp [dotQ_zero], fun _ _ => by simp [dotQ_zero]⟩

omit [Fintype V] in
/-- Changing a translation at a vertex untouched by the edges keeps it
    admissible, provided the new value meets the local disclosures there. -/
theorem adm_update {E : List (Edge V)} {Dset : Set (V × (Fin 2 → ℚ))}
    {x : V → Fin 2 → ℚ} {l : V} {z : Fin 2 → ℚ}
    (hnt : ∀ e ∈ E, e.1 ≠ l ∧ e.2.1 ≠ l) (hx : Adm E Dset x)
    (hz : ∀ s, (l, s) ∈ Dset → dotQ s z = 0) : Adm E Dset (Function.update x l z) := by
  refine ⟨fun e he => ?_, fun d hd => ?_⟩
  · rw [Function.update_of_ne (hnt e he).1, Function.update_of_ne (hnt e he).2]
    exact hx.1 e he
  · by_cases hdl : d.1 = l
    · rw [hdl, Function.update_self]
      exact hz d.2 (by rw [← hdl]; exact hd)
    · rw [Function.update_of_ne hdl]
      exact hx.2 d hd

omit [Fintype V] [DecidableEq V] in
theorem topEnd_lt (h : V → ℕ) (e : Edge V) (hne : h e.1 ≠ h e.2.1) {a : V}
    (ha : a = e.1 ∨ a = e.2.1) (hat : a ≠ topEnd h e) : h a < h (topEnd h e) := by
  unfold topEnd at *
  split_ifs at * with hlt
  · rcases ha with rfl | rfl
    · exact absurd rfl hat
    · exact hlt
  · rcases ha with rfl | rfl
    · omega
    · exact absurd rfl hat

omit [Fintype V] in
theorem forest_feasible (h : V → ℕ) :
    ∀ (n : ℕ) (E : List (Edge V)), E.length = n → IsHeightForest h E →
      (∀ e ∈ E, IsProperDir e.2.2) →
      ∀ Dset : Set (V × (Fin 2 → ℚ)), (∀ d ∈ Dset, d.2 0 + d.2 1 ≠ 0) →
      ∀ v, (∀ x, Adm E Dset x → x v 0 = x v 1) → ∀ x, Adm E Dset x → x v = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E hlen hF hE Dset hD v hdiag x hx
  rcases E.eq_nil_or_concat with rfl | ⟨E₀, e₀, hE₀⟩
  · -- no edges: purely local constraints at `v`
    apply local_perp {s | (v, s) ∈ Dset} (fun s hs => hD _ hs) (x v)
      (fun s hs => hx.2 _ hs)
    intro z hz
    have hadm : Adm [] Dset (Function.update 0 v z) :=
      adm_update (by simp) (adm_zero _ _) hz
    simpa using hdiag _ hadm
  · -- choose an edge whose higher endpoint is as high as possible
    have hne : E.toFinset.Nonempty := ⟨e₀, by simp [hE₀]⟩
    obtain ⟨e, heT, hmax⟩ := Finset.exists_max_image E.toFinset (fun e => h (topEnd h e)) hne
    have he : e ∈ E := List.mem_toFinset.mp heT
    have hmax' : ∀ e' ∈ E, h (topEnd h e') ≤ h (topEnd h e) := fun e' he' =>
      hmax e' (List.mem_toFinset.mpr he')
    obtain ⟨hFne, hFpw⟩ := hF
    have hnodup : E.Nodup := hFpw.imp (fun {a b} (hab : topEnd h a ≠ topEnd h b) (heq : a = b) => hab (by rw [heq]))
    set E' := E.erase e with hE'def
    have hmemE' : ∀ e', e' ∈ E' ↔ e' ≠ e ∧ e' ∈ E := fun e' => hnodup.mem_erase_iff
    set l := topEnd h e with hldef
    set q : Fin 2 → ℚ := castDir e.2.2 with hqdef
    -- the other endpoint
    obtain ⟨p, hpl, hedge⟩ : ∃ p, p ≠ l ∧ ∀ y : V → Fin 2 → ℚ,
        (dotQ q (y e.1) = dotQ q (y e.2.1) ↔ dotQ q (y l) = dotQ q (y p)) := by
      have h12 := hFne e he
      by_cases hlt : h e.2.1 < h e.1
      · refine ⟨e.2.1, ?_, fun y => ?_⟩
        · simp only [hldef, topEnd, if_pos hlt]; intro heq; rw [heq] at hlt; omega
        · simp only [hldef, topEnd, if_pos hlt]
      · refine ⟨e.1, ?_, fun y => ?_⟩
        · simp only [hldef, topEnd, if_neg hlt]; intro heq; rw [heq] at h12; exact h12 rfl
        · simp only [hldef, topEnd, if_neg hlt]; exact eq_comm
    -- no remaining edge touches `l`
    have hnt : ∀ e' ∈ E', e'.1 ≠ l ∧ e'.2.1 ≠ l := by
      intro e' he'
      obtain ⟨hne', he'E⟩ := (hmemE' e').mp he'
      have htop : topEnd h e' ≠ l := hFpw.forall (fun a b hab => Ne.symm hab) he'E he hne'
      have key : ∀ a, (a = e'.1 ∨ a = e'.2.1) → a ≠ l := by
        intro a ha hal
        have hlt := topEnd_lt h e' (hFne e' he'E) ha (by rw [hal]; exact htop.symm)
        have := hmax' e' he'E
        rw [hal] at hlt
        omega
      exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩
    -- splitting admissibility along the chosen edge
    have hsplit : ∀ (D' : Set (V × (Fin 2 → ℚ))) (y : V → Fin 2 → ℚ),
        Adm E D' y ↔ dotQ q (y l) = dotQ q (y p) ∧ Adm E' D' y := by
      intro D' y
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hedge y).mp (h1 e he), fun e' he' => h1 e' ((hmemE' e').mp he').2, h2⟩
      · rintro ⟨h0, h1, h2⟩
        refine ⟨fun e' he' => ?_, h2⟩
        by_cases hee : e' = e
        · subst hee; exact (hedge y).mpr h0
        · exact h1 e' ((hmemE' e').mpr ⟨hee, he'⟩)
    have hqprop : q 0 + q 1 ≠ 0 := by
      have := hE e he
      simp only [IsProperDir] at this
      simp only [hqdef, castDir]; exact_mod_cast this
    have hxl : ∀ s, (l, s) ∈ Dset → dotQ s (x l) = 0 := fun s hs => hx.2 _ hs
    obtain ⟨hxe, hxE'⟩ := (hsplit Dset x).mp hx
    by_cases hvl : v = l
    · -- the vertex in question is the leaf: no induction needed
      subst hvl
      by_cases hfree : ∃ x', Adm E' Dset x' ∧ dotQ q (x' p) ≠ 0
      · obtain ⟨x', hx'adm, hx'p⟩ := hfree
        apply local_perp {s | (l, s) ∈ Dset} (fun s hs => hD _ hs) (x l) hxl
        intro z hz
        set c := dotQ q z / dotQ q (x' p)
        have hadm : Adm E Dset (Function.update (c • x') l z) := by
          refine (hsplit Dset _).mpr ⟨?_, adm_update hnt (adm_smul hx'adm c) hz⟩
          rw [Function.update_self, Function.update_of_ne hpl, Pi.smul_apply, dotQ_smul]
          simp only [c, div_mul_cancel₀ _ hx'p]
        simpa using hdiag _ hadm
      · push_neg at hfree
        apply local_perp {s | (l, s) ∈ Dset ∨ s = q}
          (fun s hs => by rcases hs with hs | rfl; exacts [hD _ hs, hqprop]) (x l)
          (fun s hs => by
            rcases hs with hs | rfl
            · exact hxl s hs
            · rw [hxe]; exact hfree x hxE')
        intro z hz
        have hadm : Adm E Dset (Function.update 0 l z) := by
          refine (hsplit Dset _).mpr ⟨?_, adm_update hnt (adm_zero _ _)
            (fun s hs => hz s (Or.inl hs))⟩
          rw [Function.update_self, Function.update_of_ne hpl, hz q (Or.inr rfl)]
          simp [dotQ_zero]
        simpa using hdiag _ hadm
    · -- remove the leaf edge and recurse
      have hlen' : E'.length < n := by
        rw [hE'def, List.length_erase_of_mem he, ← hlen]
        have : 0 < E.length := List.length_pos_of_mem he
        omega
      have hF' : IsHeightForest h E' :=
        ⟨fun e' he' => hFne e' ((hmemE' e').mp he').2, hFpw.sublist List.erase_sublist⟩
      have hE'p : ∀ e' ∈ E', IsProperDir e'.2.2 := fun e' he' => hE e' ((hmemE' e').mp he').2
      by_cases hfree : ∃ y : Fin 2 → ℚ, (∀ s, (l, s) ∈ Dset → dotQ s y = 0) ∧ dotQ q y ≠ 0
      · obtain ⟨y, hy, hyq⟩ := hfree
        refine ih _ hlen' E' rfl hF' hE'p Dset hD v ?_ x hxE'
        intro x' hx'
        set c := dotQ q (x' p) / dotQ q y
        have hadm : Adm E Dset (Function.update x' l (c • y)) := by
          refine (hsplit Dset _).mpr ⟨?_, adm_update hnt hx' (fun s hs => ?_)⟩
          · rw [Function.update_self, Function.update_of_ne hpl, dotQ_smul]
            simp only [c, div_mul_cancel₀ _ hyq]
          · rw [dotQ_smul, hy s hs, mul_zero]
        have := hdiag _ hadm
        rwa [Function.update_of_ne hvl] at this
      · push_neg at hfree
        have hD' : ∀ d ∈ insert (p, q) Dset, d.2 0 + d.2 1 ≠ 0 := by
          intro d hd
          rcases hd with rfl | hd
          · exact hqprop
          · exact hD d hd
        refine ih _ hlen' E' rfl hF' hE'p (insert (p, q) Dset) hD' v ?_ x
          ⟨hxE'.1, fun d hd => ?_⟩
        · intro x' hx'
          have hx'D : Adm E' Dset x' := ⟨hx'.1, fun d hd => hx'.2 d (Or.inr hd)⟩
          have hadm : Adm E Dset (Function.update x' l 0) := by
            refine (hsplit Dset _).mpr ⟨?_, adm_update hnt hx'D (fun s _ => dotQ_zero s)⟩
            rw [Function.update_self, Function.update_of_ne hpl, dotQ_zero]
            exact (hx'.2 (p, q) (Or.inl rfl)).symm
          have := hdiag _ hadm
          rwa [Function.update_of_ne hvl] at this
        · rcases hd with rfl | hd
          · rw [← hxe]; exact hfree (x l) hxl
          · exact hx.2 d hd

/-! ## From integer rows to rational translations -/

/-- Pairing of an integer row with a rational translation. -/
def pairingQ (x : V → Fin 2 → ℚ) : Row V →+ ℚ where
  toFun r := ∑ w, ∑ j, (r w j : ℚ) * x w j
  map_zero' := by simp
  map_add' r s := by simp [add_mul, Finset.sum_add_distrib]

theorem forcingStep_sound_rat {I : Type*} [Fintype I] {rows : I → Row V} {K : Set V} {v : V}
    (hstep : ForcingStep rows K v) (x : V → Fin 2 → ℚ)
    (hx : ∀ i, pairingQ x (rows i) = 0) (hK : ∀ w ∈ K, x w = 0) : x v 0 = x v 1 := by
  obtain ⟨c, corr, a, ha, hs, hid⟩ := hstep
  have h1 := congrArg (pairingQ x) hid
  have hcomb : pairingQ x (combination rows c) = 0 := by
    simp only [combination, map_sum, map_zsmul, hx, smul_zero, Finset.sum_const_zero]
  have hcorr : pairingQ x corr = 0 := by
    simp only [pairingQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    apply Finset.sum_eq_zero
    intro w _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hw : w ∈ K
    · simp [hK w hw]
    · simp [hs w hw j]
  have hdiff : pairingQ x (differenceRow v) = x v 0 - x v 1 := by
    simp [pairingQ, differenceRow, Fin.sum_univ_two, sub_eq_add_neg, Finset.sum_add_distrib]
  rw [map_add, hcomb, hcorr, map_zsmul, hdiff, zero_add] at h1
  have : ((a : ℚ)) * (x v 0 - x v 1) = 0 := by rw [← zsmul_eq_mul]; exact h1.symm
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha')

theorem pairingQ_edgeRow (x : V → Fin 2 → ℚ) (e : Edge V) :
    pairingQ x (edgeRow e) = dotQ (castDir e.2.2) (x e.1) - dotQ (castDir e.2.2) (x e.2.1) := by
  simp only [pairingQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, edgeRow, dotQ, castDir,
    Fin.sum_univ_two, Int.cast_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [apply_ite (fun z : ℤ => (z : ℚ)), Int.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem pairingQ_discRow (x : V → Fin 2 → ℚ) (d : Disc V) :
    pairingQ x (discRow d) = dotQ (castDir d.2) (x d.1) := by
  simp only [pairingQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, discRow, dotQ, castDir,
    Fin.sum_univ_two, Finset.sum_add_distrib]
  simp only [apply_ite (fun z : ℤ => (z : ℚ)), Int.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Disclosures together with the two coordinate constraints at each known vertex. -/
def knownDset (D : List (Disc V)) (K : Set V) : Set (V × (Fin 2 → ℚ)) :=
  {d | ∃ d' ∈ D, d = (d'.1, castDir d'.2)} ∪
    {d | d.1 ∈ K ∧ (d.2 = ![1, 0] ∨ d.2 = ![0, 1])}

theorem annihilated_iff_adm (E : List (Edge V)) (D : List (Disc V)) (K : Set V)
    (x : V → Fin 2 → ℚ) :
    ((∀ i, pairingQ x (atomicRows E D i) = 0) ∧ ∀ w ∈ K, x w = 0) ↔
      Adm E (knownDset D K) x := by
  constructor
  · rintro ⟨hrows, hK⟩
    refine ⟨fun e he => ?_, fun d hd => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      have := hrows (Sum.inl i)
      simp only [atomicRows, pairingQ_edgeRow] at this
      exact sub_eq_zero.mp this
    · rcases hd with ⟨d', hd', rfl⟩ | ⟨hdK, _⟩
      · obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hd'
        have := hrows (Sum.inr k)
        simpa only [atomicRows, pairingQ_discRow] using this
      · simp [hK _ hdK, dotQ]
  · rintro ⟨hE, hDs⟩
    refine ⟨fun i => ?_, fun w hw => ?_⟩
    · rcases i with i | k
      · simp only [atomicRows, pairingQ_edgeRow]
        exact sub_eq_zero.mpr (hE _ (List.get_mem _ _))
      · simp only [atomicRows, pairingQ_discRow]
        exact hDs _ (Or.inl ⟨_, List.get_mem _ _, rfl⟩)
    · have h0 := hDs (w, ![1, 0]) (Or.inr ⟨hw, Or.inl rfl⟩)
      have h1 := hDs (w, ![0, 1]) (Or.inr ⟨hw, Or.inr rfl⟩)
      simp [dotQ] at h0 h1
      funext j; fin_cases j
      · simpa using h0
      · simpa using h1

theorem trace_vanish {h : V → ℕ} {E : List (Edge V)} {D : List (Disc V)}
    (hF : IsHeightForest h E) (hE : ∀ e ∈ E, IsProperDir e.2.2)
    (hD : ∀ d ∈ D, IsProperDir d.2) {S F : Set V}
    (t : Trace (ForcingStep (atomicRows E D)) S F) (x : V → Fin 2 → ℚ)
    (hx : ∀ i, pairingQ x (atomicRows E D i) = 0) (hS : ∀ w ∈ S, x w = 0) :
    ∀ w ∈ F, x w = 0 := by
  have hprop : ∀ K : Set V, ∀ d ∈ knownDset D K, d.2 0 + d.2 1 ≠ 0 := by
    intro K d hd
    rcases hd with ⟨d', hd', rfl⟩ | ⟨_, h2 | h2⟩
    · have := hD d' hd'
      simp only [IsProperDir] at this
      simp only [castDir]
      exact_mod_cast this
    · rw [h2]; simp
    · rw [h2]; simp
  induction t with
  | refl => exact hS
  | @step known v _ _ valid ih =>
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · have hdiag : ∀ y, Adm E (knownDset D known) y → y w 0 = y w 1 := by
        intro y hy
        obtain ⟨hy1, hy2⟩ := (annihilated_iff_adm E D known y).mpr hy
        exact forcingStep_sound_rat valid y hy1 hy2
      exact forest_feasible h _ E rfl hF hE _ (hprop known) w hdiag x
        ((annihilated_iff_adm E D known x).mp ⟨hx, ih⟩)
    · exact ih w hw

/-- **Forest staged-forcing cost theorem.**  Let `E` be a finite forest of
    edges with legal directions, `D` a list of legally directed singleton
    disclosures and `T` the initially known vertices.  If the staged forcing
    rule (any nonzero integer multiplier) reaches every vertex from `T`, then
    `#edges + #disclosures ≥ 2 (n - t)`, stated without subtraction. -/
theorem forest_staged_forcing_cost (h : V → ℕ) (E : List (Edge V)) (D : List (Disc V))
    (T : Finset V) (hF : IsHeightForest h E) (hE : ∀ e ∈ E, IsProperDir e.2.2)
    (hD : ∀ d ∈ D, IsProperDir d.2)
    (hforce : Trace (ForcingStep (atomicRows E D)) (T : Set V) Set.univ) :
    2 * Fintype.card V ≤ E.length + D.length + 2 * T.card := by
  let Φ : (V → Fin 2 → ℚ) →ₗ[ℚ]
      ((Fin E.length ⊕ Fin D.length → ℚ) × (↥T → Fin 2 → ℚ)) :=
    { toFun := fun x => (fun i => pairingQ x (atomicRows E D i), fun w => x w)
      map_add' := by
        intro x y
        ext <;> simp [pairingQ, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext <;> simp [pairingQ, Finset.mul_sum, mul_add, mul_left_comm, Finset.sum_add_distrib] }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∀ i, pairingQ x (atomicRows E D i) = 0 := fun i =>
      congrFun (congrArg Prod.fst hx) i
    have h2 : ∀ w ∈ (T : Set V), x w = 0 := fun w hw =>
      congrFun (congrArg Prod.snd hx) ⟨w, hw⟩
    funext w
    exact trace_vanish hF hE hD hforce x h1 h2 w (Set.mem_univ w)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  have hV : Module.finrank ℚ (V → Fin 2 → ℚ) = Fintype.card V * 2 := by
    simp [Module.finrank_pi_fintype]
  have hT : Module.finrank ℚ (↥T → Fin 2 → ℚ) = T.card * 2 := by
    simp [Module.finrank_pi_fintype]
  simp only [Module.finrank_prod, Module.finrank_pi, hV, hT, Fintype.card_sum,
    Fintype.card_fin] at this
  linarith

/-! ## Cycle-rank / tree-cut corollary -/

/-- Replace every edge `(u, w, q)` by the two disclosures `(u, q)` and `(w, -q)`. -/
def splitDisclosures : List (Edge V) → List (Disc V)
  | [] => []
  | e :: E => (e.1, e.2.2) :: (e.2.1, -e.2.2) :: splitDisclosures E

omit [Fintype V] [DecidableEq V] in
theorem length_splitDisclosures (E : List (Edge V)) :
    (splitDisclosures E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [splitDisclosures, ih]; ring

omit [Fintype V] [DecidableEq V] in
theorem mem_splitDisclosures {E : List (Edge V)} {e : Edge V} (he : e ∈ E) :
    (e.1, e.2.2) ∈ splitDisclosures E ∧ (e.2.1, -e.2.2) ∈ splitDisclosures E := by
  induction E with
  | nil => simp at he
  | cons e' E ih =>
    rcases List.mem_cons.mp he with rfl | he
    · simp [splitDisclosures]
    · obtain ⟨h1, h2⟩ := ih he
      simp [splitDisclosures, h1, h2]

omit [Fintype V] [DecidableEq V] in
theorem splitDisclosures_proper {E : List (Edge V)} (hE : ∀ e ∈ E, IsProperDir e.2.2) :
    ∀ d ∈ splitDisclosures E, IsProperDir d.2 := by
  induction E with
  | nil => simp [splitDisclosures]
  | cons e E ih =>
    intro d hd
    have he := hE e List.mem_cons_self
    simp only [splitDisclosures, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · exact he
    · simp only [IsProperDir, Pi.neg_apply] at he ⊢
      omega
    · exact ih (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) d hd

omit [Fintype V] in
theorem edgeRow_eq_discRow_add (e : Edge V) :
    edgeRow e = discRow (e.1, e.2.2) + discRow (e.2.1, -e.2.2) := by
  funext w j
  simp only [edgeRow, discRow, Pi.add_apply, Pi.neg_apply]
  split_ifs <;> simp [sub_eq_add_neg]

omit [Fintype V] in
/-- The staged forcing rule is monotone in the integer row span. -/
theorem forcingStep_of_span {I J : Type*} [Fintype I] [Fintype J]
    {rows : I → Row V} {rows' : J → Row V}
    (hspan : ∀ i, rows i ∈ Submodule.span ℤ (Set.range rows')) {K : Set V} {v : V}
    (hstep : ForcingStep rows K v) : ForcingStep rows' K v := by
  obtain ⟨c, corr, a, ha, hs, hid⟩ := hstep
  have hmem : combination rows c ∈ Submodule.span ℤ (Set.range rows') :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hspan i))
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  exact ⟨c', corr, a, ha, hs, by rw [combination, hc', hid]⟩

omit [Fintype V] in
theorem trace_of_span {I J : Type*} [Fintype I] [Fintype J]
    {rows : I → Row V} {rows' : J → Row V}
    (hspan : ∀ i, rows i ∈ Submodule.span ℤ (Set.range rows')) {S F : Set V}
    (t : Trace (ForcingStep rows) S F) : Trace (ForcingStep rows') S F := by
  induction t with
  | refl => exact Trace.refl _
  | step _ fresh valid ih => exact Trace.step ih fresh (forcingStep_of_span hspan valid)

omit [Fintype V] in
theorem edgeRow_mem_span {E : List (Edge V)} (D : List (Disc V)) {e : Edge V} (he : e ∈ E) :
    edgeRow e ∈ Submodule.span ℤ (Set.range (atomicRows E D)) := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  exact Submodule.subset_span ⟨Sum.inl i, rfl⟩

omit [Fintype V] in
theorem discRow_mem_span (E : List (Edge V)) {D : List (Disc V)} {d : Disc V} (hd : d ∈ D) :
    discRow d ∈ Submodule.span ℤ (Set.range (atomicRows E D)) := by
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hd
  exact Submodule.subset_span ⟨Sum.inr k, rfl⟩

/-- **Tree-cut (cycle-rank) corollary.**  Let the selected graph have edge list
    `F ++ Eout`, where `F` is a forest (for instance the selected edges lying in
    a fixed spanning tree of the whole allowed grid) and `Eout` is an arbitrary
    list of further edges.  All directions are legal.  If staged forcing reaches
    every vertex from `T`, then
    `#edges + #disclosures + 2 t + #(edges outside F) ≥ 2 n`.
    When `F` is a maximal spanning forest of the selected graph, `Eout.length`
    is its cycle rank `c = m - n + #components`, giving `m + r + c ≥ 2 (n - t)`. -/
theorem tree_cut_forcing_cost (h : V → ℕ) (F Eout : List (Edge V)) (D : List (Disc V))
    (T : Finset V) (hF : IsHeightForest h F) (hE : ∀ e ∈ F ++ Eout, IsProperDir e.2.2)
    (hD : ∀ d ∈ D, IsProperDir d.2)
    (hforce : Trace (ForcingStep (atomicRows (F ++ Eout) D)) (T : Set V) Set.univ) :
    2 * Fintype.card V ≤ (F ++ Eout).length + D.length + 2 * T.card + Eout.length := by
  have hspan : ∀ i, atomicRows (F ++ Eout) D i ∈
      Submodule.span ℤ (Set.range (atomicRows F (D ++ splitDisclosures Eout))) := by
    rintro (i | k)
    · have hmem : (F ++ Eout).get i ∈ F ++ Eout := List.get_mem _ _
      simp only [atomicRows]
      rcases List.mem_append.mp hmem with hF' | hO
      · exact edgeRow_mem_span _ hF'
      · rw [edgeRow_eq_discRow_add]
        obtain ⟨h1, h2⟩ := mem_splitDisclosures hO
        exact Submodule.add_mem _ (discRow_mem_span _ (List.mem_append_right _ h1))
          (discRow_mem_span _ (List.mem_append_right _ h2))
    · exact discRow_mem_span _ (List.mem_append_left _ (List.get_mem _ _))
  have hD' : ∀ d ∈ D ++ splitDisclosures Eout, IsProperDir d.2 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hD d hd
    · exact splitDisclosures_proper (fun e he => hE e (List.mem_append_right _ he)) d hd
  have := forest_staged_forcing_cost h F (D ++ splitDisclosures Eout) T hF
    (fun e he => hE e (List.mem_append_left _ he)) hD' (trace_of_span hspan hforce)
  simp only [List.length_append, length_splitDisclosures] at this ⊢
  omega

/-- Non-vacuity and tightness: a single vertex with the two disclosures
    `(1,0)` and `(0,1)` is fully forced, and the cost bound `2n ≤ m + r + 2t`
    holds with equality (`2 = 0 + 2 + 0`). -/
theorem forest_cost_tight_example :
    Trace (ForcingStep (atomicRows ([] : List (Edge (Fin 1))) [(0, ![1, 0]), (0, ![0, 1])]))
      ((∅ : Finset (Fin 1)) : Set (Fin 1)) Set.univ ∧
    2 * Fintype.card (Fin 1) = ([] : List (Edge (Fin 1))).length + 2 + 2 * (∅ : Finset (Fin 1)).card := by
  refine ⟨?_, by simp⟩
  have hstep : ForcingStep (atomicRows ([] : List (Edge (Fin 1))) [(0, ![1, 0]), (0, ![0, 1])])
      ((∅ : Finset (Fin 1)) : Set (Fin 1)) 0 := by
    refine ⟨fun i => Sum.elim (fun _ => 0) (fun k => if k = 0 then 1 else -1) i, 0, 1, one_ne_zero,
      fun _ _ _ => rfl, ?_⟩
    funext w j
    fin_cases w; fin_cases j <;>
      simp [combination, atomicRows, discRow, differenceRow, Fin.sum_univ_two]
  have := Trace.step (Trace.refl (legal := ForcingStep _) _) (by simp) hstep
  have huniv : insert (0 : Fin 1) (((∅ : Finset (Fin 1)) : Set (Fin 1))) = Set.univ := by
    ext w; simp [Fin.fin_one_eq_zero w]
  rwa [huniv] at this

end Arith
