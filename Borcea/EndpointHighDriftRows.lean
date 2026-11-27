import Borcea.EndpointMediumReceipts

namespace Borcea.HighDrift
open MediumShape FiniteCells

/-- A zero determinant ceiling denotes the unbounded final slab. -/
structure Slab where
  box : MediumShape.Box
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

inductive Method | ordinary | gaussian | marked | radial | split
  deriving DecidableEq

structure Coupon where
  method : Method
  panels : ℕ
  top : ℕ
  trial : ℚ
  mean : ℚ
  w : ℚ
  im : ℚ
  norm : ℚ
  deriving DecidableEq

def stop (h : Coupon) := node h.panels h.top
def shift (b : MediumShape.Box) (h : Coupon) := b.radius.hi*(1-stop h)
def radExp (b : MediumShape.Box) (x w : ℚ) : ℚ :=
  let k := 13/25*x^2-w^2/8
  k+degreeUpper b k

def radialFloor (b : MediumShape.Box) (q : Coupon) (D : ℚ) : Prop :=
  0≤q.w ∧ (4*q.w≤b.radius.lo*secondFloor b q.trial ∨
    (0<D ∧ q.w+D/b.degree.lo ≤ min
      (b.radius.lo*(1-b.ratio.hi*b.second.hi)) (b.radius.hi*(1-b.ratio.hi*b.second.hi))))

def coeff (b : MediumShape.Box) : ℚ := min 1 (b.radius.hi*b.ratio.hi*b.second.hi)

def guard (b : Slab) (h : Coupon) : Prop :=
  let x := shift b.box h
  match h.method with
  | .ordinary => ordinaryExponent b.box x < 32
  | .gaussian => x≤6/25 ∧ gaussianExponent b.box x < 32
  | .marked => x≤6/25 ∧ (b.box.degree.hi+1)*x^2/2 < 32
  | .radial => x≤1/10 ∧ radialFloor b.box h b.hi ∧ radExp b.box x h.w < 32
  | .split => x≤1/10 ∧ radialFloor b.box h b.hi ∧ 0<b.hi ∧ 0≤h.im ∧ 0≤h.norm ∧
      (coeff b.box)^2+(h.im+b.hi/b.box.degree.lo)^2≤h.norm^2 ∧
      radExp b.box x h.w < 32 ∧ radExp b.box x h.im < 32

def shiftCost (b : Slab) (h : Coupon) : ℚ :=
  let x := shift b.box h
  match h.method with
  | .ordinary => h.mean*((1+x)*FockArithmetic.expUp (ordinaryExponent b.box x))
  | .gaussian => h.mean*FockArithmetic.expUp (gaussianExponent b.box x)
  | .marked => h.mean*FockArithmetic.expUp ((b.box.degree.hi+1)*x^2/2)/b.lo
  | .radial => h.mean*FockArithmetic.expUp (radExp b.box x h.w)/b.lo
  | .split => max (h.norm*FockArithmetic.expUp (radExp b.box x h.w)/b.lo)
      (FockArithmetic.expUp (radExp b.box x h.im)/b.lo)

def controls (b : Slab) (h : Coupon) : Prop :=
  0<b.box.degree.lo ∧ 0≤b.box.radius.lo ∧ 0≤b.box.ratio.lo ∧ 0<b.lo ∧
    0<h.top ∧ h.top≤h.panels ∧ 0≤h.mean ∧ (h.mean=1 ∨ 2*b.box.ratio.hi*b.box.second.hi≤h.mean^2)

def priced (b : Slab) (h : Coupon) : Prop :=
  let f := b.box.frame h.trial
  full f (stop h) (stop h)+shiftCost b h+integralPrice f h.panels h.top<1

instance (b : MediumShape.Box) (h : Coupon) (d : ℚ) : Decidable (radialFloor b h d) := by unfold radialFloor;infer_instance
instance (b : Slab) (h : Coupon) : Decidable (guard b h) := by unfold guard;dsimp only;cases h.method <;> infer_instance
instance (b : Slab) (h : Coupon) : Decidable (controls b h) := by unfold controls;infer_instance
instance (b : Slab) (h : Coupon) : Decidable (priced b h) := by unfold priced;infer_instance

def fits (b : Slab) (a s ρ m j D : ℝ) : Prop :=
  b.box.Contains a s ρ m j ∧ (b.lo:ℝ)≤D ∧ (b.hi=0 ∨ D≤b.hi)

inductive Check : Slab → Prop
  | void (b : Slab) (u : ℚ) (p : 0≤b.box.ratio.hi) (v : empty b.box u=true) : Check b
  | energy (b : Slab) (u : ℚ) (p : 0≤b.box.ratio.lo) (a : 0≤b.box.radius.lo)
      (bound : 1<b.box.ratio.lo^2*b.box.radius.lo^2*secondFloor b.box u) : Check b
  | ok (b : Slab) (h : Coupon) (ctl : controls b h) (g : guard b h) (pr : priced b h) : Check b
  | splitBox (b : Slab) (d : MediumShape.Axis) (t : ℚ)
      (l : Check ⟨MediumShape.left b.box d t,b.lo,b.hi⟩)
      (r : Check ⟨MediumShape.right b.box d t,b.lo,b.hi⟩) : Check b
  | splitD (b : Slab) (t : ℚ) (l : Check {b with hi:=t}) (r : Check {b with lo:=t}) : Check b

end Borcea.HighDrift
