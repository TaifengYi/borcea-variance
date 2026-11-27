import Borcea.EndpointSectorPolynomial
import Mathlib.Tactic.Linarith

namespace Borcea.EndpointSectorPolynomial

/-- Simultaneous substitution into the three argument positions. -/
def Expr.subst (e t x y : Expr) : Expr :=
  match e with
  | .C a => .C a
  | .T => t
  | .X => x
  | .Y => y
  | .add a b => .add (a.subst t x y) (b.subst t x y)
  | .sub a b => .sub (a.subst t x y) (b.subst t x y)
  | .mul a b => .mul (a.subst t x y) (b.subst t x y)
  | .pow a k => .pow (a.subst t x y) k

@[simp] theorem Expr.eval_subst (e t x y : Expr) (u v w : ℝ) :
    (e.subst t x y).eval u v w =
      e.eval (t.eval u v w) (x.eval u v w) (y.eval u v w) := by
  induction e <;> simp_all [Expr.subst, Expr.eval]

inductive SplitAxis where
  | tx | ty | xy
  deriving Inhabited

private def twice (z : Expr) : Expr := .mul (.C 2) z

@[simp] theorem Expr.eval_twice (e : Expr) (t x y : ℝ) :
    (twice e).eval t x y = 2*e.eval t x y := rfl

/-- In the left child the first coordinate of the indicated pair is smaller. -/
def Expr.splitLeft (e : Expr) (axis : SplitAxis) : Expr :=
  match axis with
  | .tx => e.subst .T (.add .T (twice .X)) (twice .Y)
  | .ty => e.subst .T (twice .X) (.add .T (twice .Y))
  | .xy => e.subst (twice .T) .X (.add .X (twice .Y))

/-- The right child covers the opposite ordering, using the same variable names. -/
def Expr.splitRight (e : Expr) (axis : SplitAxis) : Expr :=
  match axis with
  | .tx => e.subst (.add .X (twice .T)) .X (twice .Y)
  | .ty => e.subst (.add .Y (twice .T)) (twice .X) .Y
  | .xy => e.subst (twice .T) (.add .Y (twice .X)) .Y

inductive Cover where
  | leaf
  | split (axis : SplitAxis) (left right : Cover)
  deriving Inhabited

/-- A leaf is certified by the exact signs of its expanded integer coefficients. -/
def Cover.Check (tree : Cover) (e : Expr) : Prop :=
  match tree with
  | .leaf => e.valid = true
  | .split axis left right => left.Check (e.splitLeft axis) ∧ right.Check (e.splitRight axis)

private theorem half_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ r/2 := by linarith

@[simp] private theorem twice_half (r : ℝ) : 2*(r/2)=r := by ring

/-- Each split covers the whole nonnegative octant, including its boundary. -/
theorem Cover.nonneg (tree : Cover) (e : Expr) (h : tree.Check e) {t x y : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ e.eval t x y := by
  induction tree generalizing e t x y with
  | leaf => exact e.nonneg_of_valid h ht hx hy
  | split axis left right ihl ihr =>
    obtain ⟨hl,hr⟩ := h
    cases axis with
    | tx =>
      rcases le_total t x with h | h
      · have hp := ihl _ hl ht (half_nonneg (sub_nonneg.mpr h)) (half_nonneg hy)
        simpa [Expr.splitLeft,twice,Expr.eval,show t+2*((x-t)/2)=x by ring] using hp
      · have hp := ihr _ hr (half_nonneg (sub_nonneg.mpr h)) hx (half_nonneg hy)
        simpa [Expr.splitRight,twice,Expr.eval,show x+2*((t-x)/2)=t by ring] using hp
    | ty =>
      rcases le_total t y with h | h
      · have hp := ihl _ hl ht (half_nonneg hx) (half_nonneg (sub_nonneg.mpr h))
        simpa [Expr.splitLeft,twice,Expr.eval,show t+2*((y-t)/2)=y by ring] using hp
      · have hp := ihr _ hr (half_nonneg (sub_nonneg.mpr h)) (half_nonneg hx) hy
        simpa [Expr.splitRight,twice,Expr.eval,show y+2*((t-y)/2)=t by ring] using hp
    | xy =>
      rcases le_total x y with h | h
      · have hp := ihl _ hl (half_nonneg ht) hx (half_nonneg (sub_nonneg.mpr h))
        simpa [Expr.splitLeft,twice,Expr.eval,show x+2*((y-x)/2)=y by ring] using hp
      · have hp := ihr _ hr (half_nonneg ht) (half_nonneg (sub_nonneg.mpr h)) hy
        simpa [Expr.splitRight,twice,Expr.eval,show y+2*((x-y)/2)=x by ring] using hp

end Borcea.EndpointSectorPolynomial
