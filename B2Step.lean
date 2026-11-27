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


def consb (mA mB mC : Lam) (z : Pt) : Bool :=
  memb mA z.x0 z.x1 && memb mB z.y0 z.y1 && memb mC (z.x0 + z.y0) (z.x1 + z.y1)

inductive Lbl where
  | A | B | C

/-- the label-l component of a state, a vector of the copy plane -/
def Pt.comp : Lbl → Pt → Int × Int
  | .A, z => (z.x0, z.x1)
  | .B, z => (z.y0, z.y1)
  | .C, z => (z.x0 + z.y0, z.x1 + z.y1)

abbrev Trip := Lam × Lam × Lam

def cons3 (M : Trip) (z : Pt) : Bool := consb M.1 M.2.1 M.2.2 z

def projL (M : Trip) : Lbl → Lam
  | .A => meet M.1 (join M.2.1 M.2.2)
  | .B => meet M.2.1 (join M.1 M.2.2)
  | .C => meet M.2.2 (join M.1 M.2.1)

/-- the transfer step  Gamma_{p+1} = (Gamma_p + T_l) cap C_{p+1}  expressed on lattice triples -/
def step (M N : Trip) : Lbl → Trip
  | .A => (meet N.1 (projL M .A), N.2.1, N.2.2)
  | .B => (N.1, meet N.2.1 (projL M .B), N.2.2)
  | .C => (N.1, N.2.1, meet N.2.2 (projL M .C))

/-- Lemma 1(c), rail label A: z is in (S(M) + T_A) cap S(N)  iff  z in S(N) and some s in S(M) has the same A-component as z -/
theorem step_A (M N : Trip) (z : Pt) :
    cons3 (step M N .A) z = true ↔
      (cons3 N z = true ∧ ∃ s : Pt, cons3 M s = true ∧ s.comp .A = z.comp .A) := by
  obtain ⟨mA, mB, mC⟩ := M
  obtain ⟨nA, nB, nC⟩ := N
  have key := projA mA mB mC z.x0 z.x1
  simp only [cons3, step, consb, projL, Pt.comp, Bool.and_eq_true, Prod.mk.injEq]
  rw [meet_sem nA]
  constructor
  · intro ⟨⟨⟨hN, hP⟩, hB⟩, hC⟩
    obtain ⟨y0, y1, hA', hB', hC'⟩ := key.mpr hP
    exact ⟨⟨⟨hN, hB⟩, hC⟩, ⟨z.x0, z.x1, y0, y1⟩, ⟨⟨hA', hB'⟩, hC'⟩, rfl, rfl⟩
  · intro ⟨⟨⟨hN, hB⟩, hC⟩, s, ⟨⟨hA', hB'⟩, hC'⟩, e1, e2⟩
    refine ⟨⟨⟨hN, key.mp ⟨s.y0, s.y1, ?_, hB', ?_⟩⟩, hB⟩, hC⟩
    · rw [← e1, ← e2]; exact hA'
    · rw [← e1, ← e2]; exact hC'

/-- rail label B -/
theorem step_B (M N : Trip) (z : Pt) :
    cons3 (step M N .B) z = true ↔
      (cons3 N z = true ∧ ∃ s : Pt, cons3 M s = true ∧ s.comp .B = z.comp .B) := by
  obtain ⟨mA, mB, mC⟩ := M
  obtain ⟨nA, nB, nC⟩ := N
  have key := projB mA mB mC z.y0 z.y1
  simp only [cons3, step, consb, projL, Pt.comp, Bool.and_eq_true, Prod.mk.injEq]
  rw [meet_sem nB]
  constructor
  · intro ⟨⟨hA, hN, hP⟩, hC⟩
    obtain ⟨x0, x1, hB', hA', hC'⟩ := key.mpr hP
    exact ⟨⟨⟨hA, hN⟩, hC⟩, ⟨x0, x1, z.y0, z.y1⟩, ⟨⟨hA', hB'⟩, hC'⟩, rfl, rfl⟩
  · intro ⟨⟨⟨hA, hN⟩, hC⟩, s, ⟨⟨hA', hB'⟩, hC'⟩, e1, e2⟩
    refine ⟨⟨hA, hN, key.mp ⟨s.x0, s.x1, ?_, hA', ?_⟩⟩, hC⟩
    · rw [← e1, ← e2]; exact hB'
    · rw [← e1, ← e2]; exact hC'

/-- rail label C -/
theorem step_C (M N : Trip) (z : Pt) :
    cons3 (step M N .C) z = true ↔
      (cons3 N z = true ∧ ∃ s : Pt, cons3 M s = true ∧ s.comp .C = z.comp .C) := by
  obtain ⟨mA, mB, mC⟩ := M
  obtain ⟨nA, nB, nC⟩ := N
  have key := projC mA mB mC (z.x0 + z.y0) (z.x1 + z.y1)
  simp only [cons3, step, consb, projL, Pt.comp, Bool.and_eq_true, Prod.mk.injEq]
  rw [meet_sem nC]
  constructor
  · intro ⟨⟨hA, hB⟩, hN, hP⟩
    obtain ⟨x0, x1, y0, y1, hA', hB', e1, e2, hC'⟩ := key.mpr hP
    rw [e1, e2] at hC'
    exact ⟨⟨⟨hA, hB⟩, hN⟩, ⟨x0, x1, y0, y1⟩, ⟨⟨hA', hB'⟩, hC'⟩, e1.symm, e2.symm⟩
  · intro ⟨⟨⟨hA, hB⟩, hN⟩, s, ⟨⟨hA', hB'⟩, hC'⟩, e1, e2⟩
    refine ⟨⟨hA, hB⟩, hN, key.mp ⟨s.x0, s.x1, s.y0, s.y1, hA', hB', e1.symm, e2.symm, ?_⟩⟩
    rw [← e1, ← e2]; exact hC'

#print axioms step_A
#print axioms step_B
#print axioms step_C
