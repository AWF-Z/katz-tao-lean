inductive Lam where
  | zero | e0 | e1 | dg | top
  deriving DecidableEq, Repr

structure Pt where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  deriving DecidableEq, Repr

def memb : Lam → Int → Int → Bool
  | .zero, a, b => a == 0 && b == 0
  | .e0,   _, b => b == 0
  | .e1,   a, _ => a == 0
  | .dg,   a, b => a == b
  | .top,  _, _ => true

def consb (mA mB mC : Lam) (z : Pt) : Bool :=
  memb mA z.x0 z.x1 && memb mB z.y0 z.y1 && memb mC (z.x0 + z.y0) (z.x1 + z.y1)

def vals : List Int := [-1, 0, 1]

def V : List Pt :=
  vals.foldr (fun a acc => vals.foldr (fun b acc => vals.foldr (fun c acc => vals.foldr (fun d acc =>
    ⟨a, b, c, d⟩ :: acc) acc) acc) acc) []

theorem V_length : V.length = 81 := by decide

theorem lemma2_c0 : ∀ (mA mB mC : Lam),
    (V.all fun z => !(consb mA mB mC z) || (z.x0 - z.y0 == 0)) = true →
    ∀ z : Pt, consb mA mB mC z = true → z.x0 = 0 := by
  intro mA mB mC
  cases mA <;> cases mB <;> cases mC <;>
  first
    | (intro h; exact absurd h (by decide))
    | (intro _ z hz
       simp [consb, memb, Bool.and_eq_true, beq_iff_eq] at hz <;> omega)

theorem lemma2_c1 : ∀ (mA mB mC : Lam),
    (V.all fun z => !(consb mA mB mC z) || (z.x1 - z.y1 == 0)) = true →
    ∀ z : Pt, consb mA mB mC z = true → z.x1 = 0 := by
  intro mA mB mC
  cases mA <;> cases mB <;> cases mC <;>
  first
    | (intro h; exact absurd h (by decide))
    | (intro _ z hz
       simp [consb, memb, Bool.and_eq_true, beq_iff_eq] at hz <;> omega)

def allLams : List Lam := [.zero, .e0, .e1, .dg, .top]

/-- number of triples whose premise holds on the test points (Python: 50 for each copy) -/
def countPremise0 : Nat :=
  allLams.foldl (fun n a => allLams.foldl (fun n b => allLams.foldl (fun n c =>
    if V.all (fun z => !(consb a b c z) || (z.x0 - z.y0 == 0)) then n + 1 else n) n) n) 0

#eval countPremise0
example : countPremise0 = 50 := by decide +kernel

/-- both copies in one statement -/
theorem lemma2 (c : Bool) : ∀ (mA mB mC : Lam),
    (V.all fun z => !(consb mA mB mC z) || ((if c then z.x1 - z.y1 else z.x0 - z.y0) == 0)) = true →
    ∀ z : Pt, consb mA mB mC z = true → (if c then z.x1 else z.x0) = 0 := by
  cases c
  · exact lemma2_c0
  · exact lemma2_c1

#print axioms lemma2_c0
#print axioms lemma2_c1
#print axioms lemma2
