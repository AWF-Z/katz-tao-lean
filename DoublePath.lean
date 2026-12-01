import B2Chain

/-!
# Deciding equality at the centre of a double path

A chain can have arbitrarily many positions, and its states have integer coordinates.
Nevertheless, a failure of coordinate equality always has a witness in the 81-point
cube `V`. The proof below uses the base lemma twice, exchanging the two variables
of the state to obtain the second vanishing coordinate.
-/

namespace DoublePath

inductive Copy where
  | first | second
  deriving DecidableEq, Repr

def Copy.x : Copy → Pt → Int
  | .first, z => z.x0
  | .second, z => z.x1

def Copy.y : Copy → Pt → Int
  | .first, z => z.y0
  | .second, z => z.y1

/-- A point reachable from the left with a compatible endpoint on the right. -/
def AtCenter (left right : Chain) (rail : Option Lbl) (z : Pt) : Prop :=
  left.sem z ∧ ∃ w, right.sem w ∧ compat rail w z

private def centerTriple (left right : Chain) (rail : Option Lbl) : Trip :=
  meetT left.tri (stepO right.tri top3 rail)

private def swapPoint (z : Pt) : Pt := ⟨z.y0, z.y1, z.x0, z.x1⟩

private def swapTriple (M : Trip) : Trip := (M.2.1, M.1, M.2.2)

private theorem swap_mem {z : Pt} (hz : z ∈ V) : swapPoint z ∈ V := by
  have closed : (V.all fun p => decide (swapPoint p ∈ V)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp closed z hz)

private theorem swap_admissible (M : Trip) (z : Pt) :
    cons3 (swapTriple M) (swapPoint z) = cons3 M z := by
  simp [swapTriple, swapPoint, cons3, consb, Int.add_comm, Bool.and_comm, Bool.and_assoc]

private theorem x_zero_of_samples (c : Copy) (M : Trip)
    (h : ∀ z ∈ V, cons3 M z = true → c.x z = c.y z) :
    ∀ z, cons3 M z = true → c.x z = 0 := by
  have passes : (V.all fun z => !(cons3 M z) || (c.x z - c.y z == 0)) = true := by
    apply List.all_eq_true.mpr
    intro z hz
    by_cases ha : cons3 M z = true
    · simp [ha, h z hz ha]
    · simp [ha]
  cases c with
  | first => exact lemma2_c0 M.1 M.2.1 M.2.2 passes
  | second => exact lemma2_c1 M.1 M.2.1 M.2.2 passes

/-- Equality on the sampled admissible points forces both coordinates to vanish
on every admissible integer state, including those outside the cube. -/
theorem vanish_of_sample_agreement (c : Copy) (M : Trip)
    (h : ∀ z ∈ V, cons3 M z = true → c.x z = c.y z) {z : Pt} (hz : cons3 M z = true) :
    c.x z = 0 ∧ c.y z = 0 := by
  have swapped : ∀ p ∈ V, cons3 (swapTriple M) p = true → c.x p = c.y p := by
    intro p hp ha
    have admissible : cons3 M (swapPoint p) = true := by
      rw [← swap_admissible]
      exact ha
    have heq := (h _ (swap_mem hp) admissible).symm
    cases c <;> exact heq
  have hy := x_zero_of_samples c (swapTriple M) swapped (swapPoint z)
    ((swap_admissible M z).trans hz)
  exact ⟨x_zero_of_samples c M h z hz, by cases c <;> exact hy⟩

/-- The mathematical question, stated without referring to the search or its sample cube. -/
def AgreesAtCenter (c : Copy) (left right : Chain) (rail : Option Lbl) : Prop :=
  ∀ z, AtCenter left right rail z → c.x z = c.y z

/-- Return a small admissible point whose two readings differ, if one exists. -/
def counterexample (c : Copy) (left right : Chain) (rail : Option Lbl) : Option Pt :=
  let M := centerTriple left right rail
  V.find? fun z => cons3 M z && (c.x z != c.y z)

theorem counterexample_sound {c : Copy} {left right : Chain} {rail : Option Lbl} {z : Pt}
    (h : counterexample c left right rail = some z) :
    z ∈ V ∧ AtCenter left right rail z ∧ c.x z ≠ c.y z := by
  unfold counterexample at h
  have hz := List.find?_some h
  simp only [Bool.and_eq_true, bne_iff_ne] at hz
  exact ⟨List.mem_of_find?_eq_some h, (center_form left right rail z).mpr hz.1, hz.2⟩

/-- An empty search certifies that both coordinates vanish everywhere at the centre. -/
theorem vanish_of_no_counterexample {c : Copy} {left right : Chain} {rail : Option Lbl}
    (h : counterexample c left right rail = none) {z : Pt} (hz : AtCenter left right rail z) :
    c.x z = 0 ∧ c.y z = 0 := by
  have samples : ∀ p ∈ V, cons3 (centerTriple left right rail) p = true → c.x p = c.y p := by
    intro p hp ha
    have empty := List.find?_eq_none.mp h p hp
    simpa [ha] using empty
  exact vanish_of_sample_agreement c _ samples ((center_form left right rail z).mp hz)

/-- The search is complete for both copies, all finite chains and all integer states. -/
theorem counterexample_eq_none_iff (c : Copy) (left right : Chain) (rail : Option Lbl) :
    counterexample c left right rail = none ↔ AgreesAtCenter c left right rail := by
  constructor
  · intro h z hz
    obtain ⟨hx, hy⟩ := vanish_of_no_counterexample h hz
    exact hx.trans hy.symm
  · intro agrees
    cases h : counterexample c left right rail with
    | none => rfl
    | some z =>
      obtain ⟨_, hz, hne⟩ := counterexample_sound h
      exact False.elim (hne (agrees z hz))

/-- Decide the original universally quantified statement by computing the finite search. -/
instance decideAgreement (c : Copy) (left right : Chain) (rail : Option Lbl) :
    Decidable (AgreesAtCenter c left right rail) :=
  match h : counterexample c left right rail with
  | none => isTrue ((counterexample_eq_none_iff c left right rail).mp h)
  | some z => isFalse fun agrees => by
    obtain ⟨_, hz, hne⟩ := counterexample_sound h
    exact hne (agrees z hz)

end DoublePath
