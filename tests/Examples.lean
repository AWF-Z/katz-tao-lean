import DoublePath

/-!
The left chain starts at a position with `y = 0` and carries that restriction
across a B rail. On the right, `x` lies on the second axis. A central A rail
therefore fixes `x₀ = y₀ = 0` but leaves `x₁` free. Uncoupling the centre
removes the restriction on `x₀`.
-/

namespace DoublePath.Examples

private def leftPath : Chain := (Chain.nil (.top, .zero, .top)).snoc (some .B) top3
private def rightPath : Chain := .nil (.e1, .top, .top)

example : AgreesAtCenter .first leftPath rightPath (some .A) := by decide
example : ¬ AgreesAtCenter .second leftPath rightPath (some .A) := by decide
example : ¬ AgreesAtCenter .first leftPath rightPath none := by decide

/-- An independently chosen witness on the unrestricted copy. -/
example : AtCenter leftPath rightPath (some .A) ⟨0, 7, 0, 0⟩ := by
  apply (center_form ..).mpr
  decide

-- A C rail fixes the sum. Together with y = 0 on the left and x + y = 0
-- on the right, this forces x = y = 0 on both copies.
private def zeroSum : Chain := .nil (.top, .top, .zero)

example : AgreesAtCenter .first leftPath zeroSum (some .C) := by decide
example : AgreesAtCenter .second leftPath zeroSum (some .C) := by decide
example : ¬ AgreesAtCenter .first leftPath zeroSum (some .B) := by decide

#eval counterexample .second leftPath rightPath (some .A)

end DoublePath.Examples
