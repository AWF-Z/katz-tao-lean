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

def meet : Lam → Lam → Lam
  | .zero, _ => .zero
  | _, .zero => .zero
  | .top, b => b
  | a, .top => a
  | .e0, .e0 => .e0
  | .e1, .e1 => .e1
  | .dg, .dg => .dg
  | .e0, .e1 => .zero
  | .e0, .dg => .zero
  | .e1, .e0 => .zero
  | .e1, .dg => .zero
  | .dg, .e0 => .zero
  | .dg, .e1 => .zero

def join : Lam → Lam → Lam
  | .zero, b => b
  | a, .zero => a
  | .top, _ => .top
  | _, .top => .top
  | .e0, .e0 => .e0
  | .e1, .e1 => .e1
  | .dg, .dg => .dg
  | .e0, .e1 => .top
  | .e0, .dg => .top
  | .e1, .e0 => .top
  | .e1, .dg => .top
  | .dg, .e0 => .top
  | .dg, .e1 => .top

/-- the subspace operations of the table are the intersection ... -/
theorem meet_sem (a b : Lam) (u v : Int) :
    memb (meet a b) u v = true ↔ (memb a u v = true ∧ memb b u v = true) := by
  cases a <;> cases b <;> simp [meet, memb, Bool.and_eq_true, beq_iff_eq] <;> omega

/-- explicit decomposition of a vector of the sum into a vector of each summand -/
def wit : Lam → Lam → Int → Int → Int × Int × Int × Int
  | .e0, .e1, u, v => (u, 0, 0, v)
  | .e1, .e0, u, v => (0, v, u, 0)
  | .e0, .dg, u, v => (u - v, 0, v, v)
  | .dg, .e0, u, v => (v, v, u - v, 0)
  | .e1, .dg, u, v => (0, v - u, u, u)
  | .dg, .e1, u, v => (u, u, 0, v - u)
  | .zero, _, u, v => (0, 0, u, v)
  | _, .top, u, v => (0, 0, u, v)
  | _, _, u, v => (u, v, 0, 0)

theorem join_sem (a b : Lam) (u v : Int) :
    memb (join a b) u v = true ↔
      ∃ u1 v1 u2 v2 : Int, memb a u1 v1 = true ∧ memb b u2 v2 = true ∧ u = u1 + u2 ∧ v = v1 + v2 := by
  constructor
  · intro h
    refine ⟨(wit a b u v).1, (wit a b u v).2.1, (wit a b u v).2.2.1, (wit a b u v).2.2.2, ?_, ?_, ?_, ?_⟩ <;>
    cases a <;> cases b <;> simp [join, wit, memb, Bool.and_eq_true, beq_iff_eq] at h ⊢ <;> omega
  · intro ⟨u1, v1, u2, v2, h1, h2, h3, h4⟩
    cases a <;> cases b <;> simp [join, memb, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢ <;> omega


theorem memb_neg (L : Lam) (a b : Int) : memb L (-a) (-b) = memb L a b := by
  apply Bool.eq_iff_iff.mpr
  cases L <;> simp [memb, Bool.and_eq_true, beq_iff_eq] <;> omega

/-- Lemma 1(b), label A: the A-projection  X  of S(M) is  mA cap (mB + mC) -/
theorem projA (mA mB mC : Lam) (u v : Int) :
    (∃ y0 y1 : Int, memb mA u v = true ∧ memb mB y0 y1 = true ∧ memb mC (u + y0) (v + y1) = true) ↔
      memb (meet mA (join mB mC)) u v = true := by
  rw [meet_sem, join_sem]
  constructor
  · intro ⟨y0, y1, hA, hB, hC⟩
    refine ⟨hA, -y0, -y1, u + y0, v + y1, ?_, hC, by omega, by omega⟩
    rw [memb_neg]; exact hB
  · intro ⟨hA, u1, v1, u2, v2, h1, h2, e1, e2⟩
    refine ⟨-u1, -v1, hA, ?_, ?_⟩
    · rw [memb_neg]; exact h1
    · have e3 : u + -u1 = u2 := by omega
      have e4 : v + -v1 = v2 := by omega
      rw [e3, e4]; exact h2

/-- label B (symmetric) -/
theorem projB (mA mB mC : Lam) (u v : Int) :
    (∃ x0 x1 : Int, memb mB u v = true ∧ memb mA x0 x1 = true ∧ memb mC (x0 + u) (x1 + v) = true) ↔
      memb (meet mB (join mA mC)) u v = true := by
  rw [meet_sem, join_sem]
  constructor
  · intro ⟨x0, x1, hB, hA, hC⟩
    refine ⟨hB, -x0, -x1, x0 + u, x1 + v, ?_, hC, by omega, by omega⟩
    rw [memb_neg]; exact hA
  · intro ⟨hB, u1, v1, u2, v2, h1, h2, e1, e2⟩
    refine ⟨-u1, -v1, hB, ?_, ?_⟩
    · rw [memb_neg]; exact h1
    · have e3 : -u1 + u = u2 := by omega
      have e4 : -v1 + v = v2 := by omega
      rw [e3, e4]; exact h2

/-- label C: the C-projection  X+Y  of S(M) is  mC cap (mA + mB) -/
theorem projC (mA mB mC : Lam) (u v : Int) :
    (∃ x0 x1 y0 y1 : Int, memb mA x0 x1 = true ∧ memb mB y0 y1 = true ∧ u = x0 + y0 ∧ v = x1 + y1 ∧ memb mC u v = true) ↔
      memb (meet mC (join mA mB)) u v = true := by
  rw [meet_sem, join_sem]
  constructor
  · intro ⟨x0, x1, y0, y1, hA, hB, e1, e2, hC⟩
    exact ⟨hC, x0, x1, y0, y1, hA, hB, e1, e2⟩
  · intro ⟨hC, x0, x1, y0, y1, hA, hB, e1, e2⟩
    exact ⟨x0, x1, y0, y1, hA, hB, e1, e2, hC⟩

#print axioms projA
#print axioms projB
#print axioms projC
