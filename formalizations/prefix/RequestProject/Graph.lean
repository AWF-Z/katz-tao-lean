module
public import Mathlib

/-!
# Robust forcing on an arbitrary proper-edge graph

Everything is over `ℚ`.  A graph system has a vertex type `V`; every vertex carries two
coordinates `x, y`, so rows are functions `V × Bool → ℚ` (`(v, false)` is `x_v`, `(v, true)` is
`y_v`).  Edges are given as an indexed family `E : ι → Edge V` (parallel edges and arbitrary
labels allowed); the edge `p — q` with label `(a, b)` contributes the row
`a (x_p - x_q) + b (y_p - y_q)`.

The *robust* process: the current span `S` is changed by two kinds of operations

* `native v a b`: add the singleton row `a x_v + b y_v` (it is required to be proper,
  `a + b ≠ 0`, in every capacity statement);
* `grant v`: add both coordinate unit rows `x_v`, `y_v` of `v`.

A grant is **counted** (an *active event*) exactly when, before it, `x_v - y_v ∈ S` and
`x_v ∉ S`.  These are precisely the rank-raising legal forces.  Every other grant, and every
singleton insertion, is allowed but not counted.

`RobustCapacity E B` says: starting from the bare edge span, every sequence of proper
operations contains at most `B` counted events.

We also restate the literal forcing semantics (`GW`, `GLegal`, `GMarksAll`) for an arbitrary
graph, mirroring `RequestProject/Defs.lean`, and connect it with the robust process.
-/

@[expose] public section

namespace Forcing

open Submodule Module Matrix

/-- An edge `src — dst` carrying the form `a x + b y`; its row is
`a (x_src - x_dst) + b (y_src - y_dst)`. -/
structure Edge (V : Type*) where
  src : V
  dst : V
  a : ℚ
  b : ℚ

/-- Rows of a graph system on the vertex type `V`. -/
abbrev GRow (V : Type*) := V × Bool → ℚ

section Basic

variable {V : Type*} [DecidableEq V]

/-- The unit row `x_v`. -/
def gx (v : V) : GRow V := Pi.single (v, false) 1

/-- The unit row `y_v`. -/
def gy (v : V) : GRow V := Pi.single (v, true) 1

/-- The singleton row `a x_v + b y_v`. -/
def gsing (v : V) (a b : ℚ) : GRow V := a • gx v + b • gy v

/-- The row of an edge. -/
def Edge.row (e : Edge V) : GRow V := e.a • (gx e.src - gx e.dst) + e.b • (gy e.src - gy e.dst)

/-- An edge is proper when its form `a x + b y` has `a + b ≠ 0`. -/
def Edge.Proper (e : Edge V) : Prop := e.a + e.b ≠ 0

/-- The span of all edge rows. -/
def edgeSpan {ι : Type*} (E : ι → Edge V) : Submodule ℚ (GRow V) :=
  span ℚ (Set.range fun k => (E k).row)

/-- Operations of the robust process. -/
inductive Op (V : Type*) where
  | native (v : V) (a b : ℚ)
  | grant (v : V)

/-- Singleton insertions must be proper; grants are unrestricted. -/
def Op.Proper : Op V → Prop
  | .native _ a b => a + b ≠ 0
  | .grant _ => True

/-- The effect of one operation on the current span. -/
def stepSpan (S : Submodule ℚ (GRow V)) : Op V → Submodule ℚ (GRow V)
  | .native v a b => S ⊔ span ℚ {gsing v a b}
  | .grant v => S ⊔ span ℚ {gx v, gy v}

/-- The span after a list of operations. -/
def runSpan (S : Submodule ℚ (GRow V)) : List (Op V) → Submodule ℚ (GRow V)
  | [] => S
  | o :: os => runSpan (stepSpan S o) os

/-- A counted (active) event: a grant at `v` with `x_v - y_v ∈ S` and `x_v ∉ S`. -/
def IsActive (S : Submodule ℚ (GRow V)) : Op V → Prop
  | .native .. => False
  | .grant v => gx v - gy v ∈ S ∧ gx v ∉ S

open Classical in
/-- The number of counted events along a list of operations. -/
noncomputable def activeCount (S : Submodule ℚ (GRow V)) : List (Op V) → ℕ
  | [] => 0
  | o :: os => (if IsActive S o then 1 else 0) + activeCount (stepSpan S o) os

/-- **Robust capacity.**  From the bare edge span, every list of proper operations (arbitrary
proper singleton insertions and arbitrary grants, in any order) contains at most `B` counted
events. -/
def RobustCapacity {ι : Type*} (E : ι → Edge V) (B : ℕ) : Prop :=
  ∀ ops : List (Op V), (∀ o ∈ ops, o.Proper) → activeCount (edgeSpan E) ops ≤ B

lemma runSpan_append (S : Submodule ℚ (GRow V)) (a b : List (Op V)) :
    runSpan S (a ++ b) = runSpan (runSpan S a) b := by
  induction a generalizing S with
  | nil => rfl
  | cons o os ih => exact ih _

lemma activeCount_append (S : Submodule ℚ (GRow V)) (a b : List (Op V)) :
    activeCount S (a ++ b) = activeCount S a + activeCount (runSpan S a) b := by
  induction a generalizing S with
  | nil => simp [activeCount, runSpan]
  | cons o os ih =>
    simp only [List.cons_append, activeCount, runSpan, ih]
    omega

lemma le_stepSpan (S : Submodule ℚ (GRow V)) (o : Op V) : S ≤ stepSpan S o := by
  cases o <;> exact le_sup_left

lemma le_runSpan (S : Submodule ℚ (GRow V)) (ops : List (Op V)) : S ≤ runSpan S ops := by
  induction ops generalizing S with
  | nil => exact le_rfl
  | cons o os ih => exact (le_stepSpan S o).trans (ih _)

/-- Rows contributed by one operation. -/
def opRows : Op V → Set (GRow V)
  | .native v a b => {gsing v a b}
  | .grant v => {gx v, gy v}

lemma stepSpan_eq (S : Submodule ℚ (GRow V)) (o : Op V) : stepSpan S o = S ⊔ span ℚ (opRows o) := by
  cases o <;> rfl

/-- Rows contributed by a list of operations. -/
def opsRows (ops : List (Op V)) : Set (GRow V) := {f | ∃ o ∈ ops, f ∈ opRows o}

lemma runSpan_eq (S : Submodule ℚ (GRow V)) (ops : List (Op V)) :
    runSpan S ops = S ⊔ span ℚ (opsRows ops) := by
  induction ops generalizing S with
  | nil =>
    simp [runSpan, opsRows]
  | cons o os ih =>
    rw [runSpan, ih, stepSpan_eq, sup_assoc, ← span_union]
    congr 2
    ext f
    simp only [opsRows, List.mem_cons, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨o', ho', h⟩)
      · exact ⟨o, Or.inl rfl, h⟩
      · exact ⟨o', Or.inr ho', h⟩
    · rintro ⟨o', rfl | ho', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨o', ho', h⟩

lemma stepSpan_congr {S T : Submodule ℚ (GRow V)} (h : S = T) (o : Op V) :
    stepSpan S o = stepSpan T o := by rw [h]

end Basic

/-! ### Literal forcing semantics for an arbitrary graph -/

section Literal

variable {V : Type*} [DecidableEq V] {ι : Type*}

/-- The singleton rows of a list `R` of triples `(vertex, u, w)`. -/
def natRows (R : List (V × ℚ × ℚ)) : Set (GRow V) := {f | ∃ e ∈ R, f = gsing e.1 e.2.1 e.2.2}

/-- The two coordinate unit rows of every known vertex. -/
def knownRows (K : Set V) : Set (GRow V) := {f | ∃ v ∈ K, f = gx v ∨ f = gy v}

/-- The literal current span: all edge rows, all initial singleton rows of `R`, and both unit
rows of each known vertex. -/
def GW (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (K : Set V) : Submodule ℚ (GRow V) :=
  span ℚ (Set.range (fun k => (E k).row) ∪ natRows R ∪ knownRows K)

/-- A literal legal forcing sequence (initial known set empty): the `j`-th marked vertex is
unknown after the first `j` marks and its row `x_v - y_v` lies in the span generated with the
first `j` marked vertices known. -/
def GLegal (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (seq : List V) : Prop :=
  ∀ j (hj : j < seq.length),
    seq[j] ∉ {v | v ∈ seq.take j} ∧ gx seq[j] - gy seq[j] ∈ GW E R {v | v ∈ seq.take j}

/-- The sequence marks every vertex. -/
def GMarksAll (seq : List V) : Prop := ∀ v : V, v ∈ seq

/-- The literal state reached by the initial singleton rows followed by grants of `K`, as a
robust run. -/
lemma runSpan_literal (E : ι → Edge V) (R : List (V × ℚ × ℚ)) (K : List V) :
    runSpan (edgeSpan E) (R.map (fun e => Op.native e.1 e.2.1 e.2.2) ++ K.map Op.grant) =
      GW E R {v | v ∈ K} := by
  rw [runSpan_eq, edgeSpan, GW, ← span_union, Set.union_assoc]
  congr 2
  ext f
  simp only [opsRows, List.mem_append, List.mem_map, Set.mem_union, Set.mem_setOf_eq, natRows,
    knownRows]
  constructor
  · rintro ⟨o, (⟨e, he, rfl⟩ | ⟨v, hv, rfl⟩), hf⟩
    · exact Or.inl ⟨e, he, hf⟩
    · rcases hf with h | h
      · exact Or.inr ⟨v, hv, Or.inl h⟩
      · exact Or.inr ⟨v, hv, Or.inr h⟩
  · rintro (⟨e, he, rfl⟩ | ⟨v, hv, h | h⟩)
    · exact ⟨_, Or.inl ⟨e, he, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, Or.inl h⟩
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, Or.inr h⟩

/-- Once every vertex is known, the literal span is everything. -/
lemma GW_eq_top_of_all [Fintype V] {ι : Type*} (E : ι → Edge V) (R : List (V × ℚ × ℚ))
    {K : Set V} (hK : ∀ v, v ∈ K) : GW E R K = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [pi_eq_sum_univ f]
  refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
  obtain ⟨v, ax⟩ := c
  have hsingle : (fun j : V × Bool => if (v, ax) = j then (1 : ℚ) else 0) = Pi.single (v, ax) 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [hsingle]
  cases ax
  · exact subset_span (Or.inr ⟨v, hK v, Or.inl rfl⟩)
  · exact subset_span (Or.inr ⟨v, hK v, Or.inr rfl⟩)

end Literal

/-! ### Rank bookkeeping -/

section Rank

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma finrank_span_singleton_le_one' {M : Type*} [AddCommGroup M] [Module ℚ M] (x : M) :
    finrank ℚ (span ℚ {x}) ≤ 1 := by
  have := finrank_range_le_card (R := ℚ) (fun _ : Fin 1 => x)
  rw [Set.range_const] at this
  simpa [Set.finrank] using this

open Classical in
/-- A grant whose difference row is already present raises the rank by one if it is counted
and by zero otherwise. -/
lemma finrank_grant_le (S : Submodule ℚ (GRow V)) (v : V) (h : gx v - gy v ∈ S) :
    finrank ℚ (stepSpan S (.grant v)) ≤
      finrank ℚ S + (if IsActive S (.grant v) then 1 else 0) := by
  have hle : stepSpan S (.grant v) ≤ S ⊔ span ℚ {gx v} := by
    simp only [stepSpan]
    refine sup_le le_sup_left ?_
    rw [span_le]
    rintro f (rfl | rfl)
    · exact mem_sup_right (mem_span_singleton_self _)
    · have : gy v = gx v - (gx v - gy v) := by abel
      change gy v ∈ _
      rw [this]
      exact sub_mem (mem_sup_right (mem_span_singleton_self _)) (mem_sup_left h)
  by_cases hx : gx v ∈ S
  · have hact : ¬ IsActive S (.grant v) := fun h' => h'.2 hx
    rw [if_neg hact]
    have : S ⊔ span ℚ {gx v} = S := sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 hx)
    rw [this] at hle
    simpa using Submodule.finrank_mono hle
  · have hact : IsActive S (.grant v) := ⟨h, hx⟩
    rw [if_pos hact]
    exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (by have := finrank_span_singleton_le_one' (gx v); omega))

/-- Along grants that are each legal (difference row present), the rank grows by at most the
number of counted events. -/
lemma finrank_run_le (S : Submodule ℚ (GRow V)) (seq : List V)
    (hleg : ∀ j (hj : j < seq.length), gx seq[j] - gy seq[j] ∈ runSpan S ((seq.take j).map .grant)) :
    finrank ℚ (runSpan S (seq.map .grant)) ≤ finrank ℚ S + activeCount S (seq.map .grant) := by
  induction seq generalizing S with
  | nil => simp [runSpan, activeCount]
  | cons v vs ih =>
    have h0 := hleg 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, runSpan] at h0
    have hrest : ∀ j (hj : j < vs.length), gx vs[j] - gy vs[j] ∈
        runSpan (stepSpan S (.grant v)) ((vs.take j).map .grant) := by
      intro j hj
      have := hleg (j + 1) (by simp; omega)
      simpa [runSpan] using this
    have h1 := ih _ hrest
    have h2 := finrank_grant_le S v h0
    simp only [List.map_cons, runSpan, activeCount]
    omega

end Rank

/-! ### Separation: span membership versus solutions -/

section Sep

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
lemma dot_eq_zero_of_mem_span' (G : Set (κ → ℚ)) (z : κ → ℚ) (hz : ∀ g ∈ G, g ⬝ᵥ z = 0)
    {f : κ → ℚ} (hf : f ∈ span ℚ G) : f ⬝ᵥ z = 0 := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hz x hx
  | zero => simp
  | add x y _ _ hx hy => simp [add_dotProduct, hx, hy]
  | smul t x _ hx => simp [smul_dotProduct, hx]

lemma exists_sep' (G : Set (κ → ℚ)) {f : κ → ℚ} (hf : f ∉ span ℚ G) :
    ∃ z : κ → ℚ, (∀ g ∈ G, g ⬝ᵥ z = 0) ∧ f ⬝ᵥ z ≠ 0 := by
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hf inferInstance
  set z : κ → ℚ := fun c => φ (fun j => if c = j then 1 else 0) with hzdef
  have key : ∀ g : κ → ℚ, g ⬝ᵥ z = φ g := by
    intro g
    rw [LinearMap.pi_apply_eq_sum_univ φ g]
    simp [dotProduct, hzdef, smul_eq_mul]
  refine ⟨z, fun g hg => ?_, by rw [key]; exact hφ⟩
  rw [key]
  have : φ g ∈ Submodule.map φ (span ℚ G) := Submodule.mem_map_of_mem (subset_span hg)
  rw [hmap] at this
  simpa using this

end Sep

section Dots

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma gx_dot (v : V) (z : GRow V) : gx v ⬝ᵥ z = z (v, false) := by
  simp [gx, single_dotProduct]

lemma gy_dot (v : V) (z : GRow V) : gy v ⬝ᵥ z = z (v, true) := by
  simp [gy, single_dotProduct]

lemma gsing_dot (v : V) (a b : ℚ) (z : GRow V) :
    gsing v a b ⬝ᵥ z = a * z (v, false) + b * z (v, true) := by
  simp [gsing, add_dotProduct, smul_dotProduct, gx_dot, gy_dot]

lemma edge_dot (e : Edge V) (z : GRow V) :
    e.row ⬝ᵥ z = e.a * (z (e.src, false) - z (e.dst, false)) +
      e.b * (z (e.src, true) - z (e.dst, true)) := by
  simp [Edge.row, add_dotProduct, smul_dotProduct, sub_dotProduct, gx_dot, gy_dot]

end Dots

end Forcing
