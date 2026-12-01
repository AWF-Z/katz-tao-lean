module
public import RequestProject.CycleTools

/-!
# Finite original-prefix programs of dimensions `[2,2,K]`

Vertices are `(c0, c1, i)` with `c0, c1 : Bool` and `i : Fin K` (`n = 4K`).  The prefix
directions are:

* the **first-axis** direction `la` (empty prefix), on the `2K` edges
  `(true, c1, i) — (false, c1, i)`;
* the **second-axis** direction `lb c0` (prefix `c0`), on the `K` edges
  `(c0, true, i) — (c0, false, i)`;
* the **final-axis** directions `lc c0 c1 i` (prefix `(c0, c1)`, cut `i`), on the edge
  `(c0, c1, i) — (c0, c1, i + 1)` for `i + 1 < K` (the "contact" of cut `i` at `(c0, c1)`).

Each direction is either absent (`none`: no edge) or a proper form `some (a, b)` with
`a + b ≠ 0` (`Labels.Allowed`).  The final-axis directions may depend arbitrarily on the cut
(this only makes the statements more general).  The edges of the program are the present ones
(`edges`), and `numEdges` is their number `m`.

This file also identifies the two paired-slab structures of the program:

* `span_axis0`: split by `c0`; the matching is the first-axis edges (common form `la`), side `s`
  is a partial two-row ladder with rungs `lb s` and contacts `lc s _ _`;
* `span_axis1`: after swapping `c0` and `c1`, split by `c1`; the matching is the second-axis
  edges, whose form `lb c0` **varies with the pair**; side `s` is a partial ladder with rungs `la`
  and contacts `lc _ s _`;
* `span_side`: each partial ladder is itself a paired slab over two paths.
-/

@[expose] public section

namespace Forcing

namespace P22K

open Submodule Module

/-- The vertices `(c0, c1, i)`. -/
abbrev Vx (K : ℕ) := Bool × Bool × Fin K

/-- The prefix directions of a `[2,2,K]` program (`none` = absent). -/
structure Labels where
  la : Option (ℚ × ℚ)
  lb : Bool → Option (ℚ × ℚ)
  lc : Bool → Bool → ℕ → Option (ℚ × ℚ)

/-- An allowed label: absent or proper. -/
def LabOK : Option (ℚ × ℚ) → Prop
  | none => True
  | some p => p.1 + p.2 ≠ 0

/-- All labels are absent or proper. -/
structure Labels.Allowed (L : Labels) : Prop where
  la : LabOK L.la
  lb : ∀ c0, LabOK (L.lb c0)
  lc : ∀ c0 c1 i, LabOK (L.lc c0 c1 i)

/-- The form of a label (`(0,0)` when absent). -/
def lf (l : Option (ℚ × ℚ)) : ℚ × ℚ := l.getD (0, 0)

lemma lf_none : lf none = (0, 0) := rfl

lemma lf_proper {l : Option (ℚ × ℚ)} (h : LabOK l) (hs : l.isSome = true) :
    (lf l).1 + (lf l).2 ≠ 0 := by
  cases l with
  | none => simp at hs
  | some p => exact h

lemma matchOK_of {l : Option (ℚ × ℚ)} (h : LabOK l) :
    (lf l).1 + (lf l).2 ≠ 0 ∨ ((lf l).1 = 0 ∧ (lf l).2 = 0) := by
  cases l with
  | none => right; simp [lf]
  | some p => left; exact h

/-- The next position along the final axis. -/
def nxt {K : ℕ} (i : Fin K) : Fin K := if h : i.val + 1 < K then ⟨i.val + 1, h⟩ else i

lemma nxt_val {K : ℕ} {i : Fin K} (h : i.val + 1 < K) : (nxt i).val = i.val + 1 := by
  simp [nxt, h]

/-- Potential edges: first-axis `(c1, i)`, second-axis `(c0, i)`, final-axis `(c0, c1, i)`. -/
abbrev EIdx (K : ℕ) := (Bool × Fin K) ⊕ (Bool × Fin K) ⊕ (Bool × Bool × Fin K)

/-- Which potential edges are present. -/
def Present (L : Labels) {K : ℕ} : EIdx K → Prop
  | .inl _ => L.la.isSome = true
  | .inr (.inl p) => (L.lb p.1).isSome = true
  | .inr (.inr p) => p.2.2.val + 1 < K ∧ (L.lc p.1 p.2.1 p.2.2.val).isSome = true

instance (L : Labels) (K : ℕ) : DecidablePred (Present L (K := K)) := fun k => by
  rcases k with _ | _ | _ <;> unfold Present <;> infer_instance

/-- The edge carried by a potential edge index. -/
def edgeOf (L : Labels) {K : ℕ} : EIdx K → Edge (Vx K)
  | .inl p => ⟨(true, p.1, p.2), (false, p.1, p.2), (lf L.la).1, (lf L.la).2⟩
  | .inr (.inl p) => ⟨(p.1, true, p.2), (p.1, false, p.2), (lf (L.lb p.1)).1, (lf (L.lb p.1)).2⟩
  | .inr (.inr p) => ⟨(p.1, p.2.1, p.2.2), (p.1, p.2.1, nxt p.2.2),
      (lf (L.lc p.1 p.2.1 p.2.2.val)).1, (lf (L.lc p.1 p.2.1 p.2.2.val)).2⟩

/-- **The original prefix edges** of the program: exactly the present ones. -/
def edges (L : Labels) (K : ℕ) : {k : EIdx K // Present L k} → Edge (Vx K) :=
  fun k => edgeOf L k.1

/-- The number `m` of original edges. -/
def numEdges (L : Labels) (K : ℕ) : ℕ := Fintype.card {k : EIdx K // Present L k}

lemma edges_proper {L : Labels} (hL : L.Allowed) (K : ℕ) (k : {k : EIdx K // Present L k}) :
    (edges L K k).Proper := by
  obtain ⟨k, hk⟩ := k
  rcases k with p | p | p
  · exact lf_proper hL.la hk
  · exact lf_proper (hL.lb _) hk
  · exact lf_proper (hL.lc _ _ _) hk.2

/-! ### The partial two-row ladders and paths -/

/-- Potential edges of a partial ladder on `Bool × Fin K`: rungs `i` and contacts `(c, i)`. -/
abbrev SIdx (K : ℕ) := Fin K ⊕ (Bool × Fin K)

/-- Which potential ladder edges are present. -/
def SPresent (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) {K : ℕ} :
    SIdx K → Prop
  | .inl _ => rung.isSome = true
  | .inr p => p.2.val + 1 < K ∧ (cont p.1 p.2.val).isSome = true

instance (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) (K : ℕ) :
    DecidablePred (SPresent rung cont (K := K)) := fun k => by
  rcases k with _ | _ <;> unfold SPresent <;> infer_instance

/-- The edge of a potential ladder edge index. -/
def sideEdgeOf (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) {K : ℕ} :
    SIdx K → Edge (Bool × Fin K)
  | .inl i => ⟨(true, i), (false, i), (lf rung).1, (lf rung).2⟩
  | .inr p => ⟨(p.1, p.2), (p.1, nxt p.2), (lf (cont p.1 p.2.val)).1, (lf (cont p.1 p.2.val)).2⟩

/-- A partial two-row ladder: rungs with label `rung`, contacts of row `c` with labels
`cont c`. -/
def sideEdges (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) (K : ℕ) :
    {k : SIdx K // SPresent rung cont k} → Edge (Bool × Fin K) :=
  fun k => sideEdgeOf rung cont k.1

/-- A partial path on `Fin K`. -/
def PPresent (cont : ℕ → Option (ℚ × ℚ)) {K : ℕ} (i : Fin K) : Prop :=
  i.val + 1 < K ∧ (cont i.val).isSome = true

instance (cont : ℕ → Option (ℚ × ℚ)) (K : ℕ) : DecidablePred (PPresent cont (K := K)) :=
  fun i => by unfold PPresent; infer_instance

/-- The edges of a partial path. -/
def pathEdges (cont : ℕ → Option (ℚ × ℚ)) (K : ℕ) :
    {i : Fin K // PPresent cont i} → Edge (Fin K) :=
  fun i => ⟨i.1, nxt i.1, (lf (cont i.1.val)).1, (lf (cont i.1.val)).2⟩

lemma sideEdges_proper {rung : Option (ℚ × ℚ)} {cont : Bool → ℕ → Option (ℚ × ℚ)}
    (hr : LabOK rung) (hc : ∀ c i, LabOK (cont c i)) (K : ℕ) (k) :
    (sideEdges rung cont K k).Proper := by
  obtain ⟨k, hk⟩ := k
  rcases k with i | p
  · exact lf_proper hr hk
  · exact lf_proper (hc _ _) hk.2

lemma pathEdges_proper {cont : ℕ → Option (ℚ × ℚ)} (hc : ∀ i, LabOK (cont i)) (K : ℕ) (k) :
    (pathEdges cont K k).Proper :=
  lf_proper (hc _) k.2.2

/-! ### The two slab structures -/

/-- Split by the first coordinate: the first-axis edges form the (common-form) matching. -/
theorem span_axis0 (L : Labels) (K : ℕ) :
    edgeSpan (edges L K) = VWpair (fun _ => (lf L.la).1) (fun _ => (lf L.la).2)
      (fun s => cond s (edgeSpan (sideEdges (L.lb true) (L.lc true) K))
        (edgeSpan (sideEdges (L.lb false) (L.lc false) K))) := by
  apply edgeSpan_eq_VWpair
  · rintro ⟨k, hk⟩
    rcases k with ⟨c1, i⟩ | ⟨c0, i⟩ | ⟨c0, c1, i⟩
    · exact Or.inl ⟨(c1, i), rfl⟩
    · cases c0
      · exact Or.inr (Or.inl ⟨⟨.inl i, hk⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨.inl i, hk⟩, rfl⟩)
    · cases c0
      · exact Or.inr (Or.inl ⟨⟨.inr (c1, i), hk⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨.inr (c1, i), hk⟩, rfl⟩)
  · rintro ⟨k, hk⟩
    rcases k with i | ⟨c1, i⟩
    · exact ⟨⟨.inr (.inl (false, i)), hk⟩, rfl⟩
    · exact ⟨⟨.inr (.inr (false, c1, i)), hk⟩, rfl⟩
  · rintro ⟨k, hk⟩
    rcases k with i | ⟨c1, i⟩
    · exact ⟨⟨.inr (.inl (true, i)), hk⟩, rfl⟩
    · exact ⟨⟨.inr (.inr (true, c1, i)), hk⟩, rfl⟩
  · rintro ⟨c1, i⟩
    by_cases h : L.la.isSome = true
    · exact Or.inl ⟨⟨.inl (c1, i), h⟩, rfl⟩
    · right
      have : L.la = none := by simpa using h
      simp [this, lf]

/-- Swap the first two coordinates. -/
def swapV (K : ℕ) : Vx K ≃ Vx K where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split by the second coordinate (after swapping): the second-axis edges form the matching,
with the **pair-dependent** form `lb c0` at the pair `(c0, i)`. -/
theorem span_axis1 (L : Labels) (K : ℕ) :
    edgeSpan (fun k => (edges L K k).map (swapV K)) =
      VWpair (fun u : Bool × Fin K => (lf (L.lb u.1)).1) (fun u => (lf (L.lb u.1)).2)
      (fun s => cond s (edgeSpan (sideEdges L.la (fun c0 => L.lc c0 true) K))
        (edgeSpan (sideEdges L.la (fun c0 => L.lc c0 false) K))) := by
  apply edgeSpan_eq_VWpair
  · rintro ⟨k, hk⟩
    rcases k with ⟨c1, i⟩ | ⟨c0, i⟩ | ⟨c0, c1, i⟩
    · cases c1
      · exact Or.inr (Or.inl ⟨⟨.inl i, hk⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨.inl i, hk⟩, rfl⟩)
    · exact Or.inl ⟨(c0, i), rfl⟩
    · cases c1
      · exact Or.inr (Or.inl ⟨⟨.inr (c0, i), hk⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨.inr (c0, i), hk⟩, rfl⟩)
  · rintro ⟨k, hk⟩
    rcases k with i | ⟨c0, i⟩
    · exact ⟨⟨.inl (false, i), hk⟩, rfl⟩
    · exact ⟨⟨.inr (.inr (c0, false, i)), hk⟩, rfl⟩
  · rintro ⟨k, hk⟩
    rcases k with i | ⟨c0, i⟩
    · exact ⟨⟨.inl (true, i), hk⟩, rfl⟩
    · exact ⟨⟨.inr (.inr (c0, true, i)), hk⟩, rfl⟩
  · rintro ⟨c0, i⟩
    by_cases h : (L.lb c0).isSome = true
    · exact Or.inl ⟨⟨.inr (.inl (c0, i)), h⟩, rfl⟩
    · right
      have : L.lb c0 = none := by simpa using h
      simp [this, lf]

/-- A partial ladder is a paired slab over its two rows, the rungs being the matching. -/
theorem span_side (rung : Option (ℚ × ℚ)) (cont : Bool → ℕ → Option (ℚ × ℚ)) (K : ℕ) :
    edgeSpan (sideEdges rung cont K) = VWpair (fun _ : Fin K => (lf rung).1) (fun _ => (lf rung).2)
      (fun c => cond c (edgeSpan (pathEdges (cont true) K))
        (edgeSpan (pathEdges (cont false) K))) := by
  apply edgeSpan_eq_VWpair
  · rintro ⟨k, hk⟩
    rcases k with i | ⟨c, i⟩
    · exact Or.inl ⟨i, rfl⟩
    · cases c
      · exact Or.inr (Or.inl ⟨⟨i, hk⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨i, hk⟩, rfl⟩)
  · rintro ⟨i, hi⟩
    exact ⟨⟨.inr (false, i), hi⟩, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨.inr (true, i), hi⟩, rfl⟩
  · intro i
    by_cases h : rung.isSome = true
    · exact Or.inl ⟨⟨.inl i, h⟩, rfl⟩
    · right
      have : rung = none := by simpa using h
      simp [this, lf]

end P22K

end Forcing
