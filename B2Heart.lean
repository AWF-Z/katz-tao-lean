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

/-- HARMONIC OBSTRUCTION: with the extra line <(2,1)> as third constraint the gain-freeness lemma fails -/
def lineb (p q a b : Int) : Bool := p * b == q * a

def consL (z : Pt) : Bool :=
  memb .e0 z.x0 z.x1 && memb .dg z.y0 z.y1 && lineb 2 1 (z.x0 + z.y0) (z.x1 + z.y1)

theorem harmonic_obstruction :
    (∀ z : Pt, consL z = true → z.x0 - z.y0 = 0) ∧ (∃ z : Pt, consL z = true ∧ z.x0 ≠ 0) := by
  constructor
  · intro z hz
    simp [consL, memb, lineb, Bool.and_eq_true, beq_iff_eq] at hz <;> omega
  · exact ⟨⟨-1, 0, -1, -1⟩, by decide, by decide⟩

#print axioms meet_sem
#print axioms join_sem
#print axioms harmonic_obstruction
