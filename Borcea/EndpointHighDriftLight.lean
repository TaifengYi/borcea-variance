import Std

namespace Borcea.HighDrift.Light

structure Frame where
  A : Rat
  Y : Rat
  Z : Rat
  p : Rat
  P : Rat
  j : Rat
  J : Rat

def scale : Nat := 100000000
def sqUp (x : Nat) : Nat := (x*x+(scale-1))/scale
def sqIter : Nat→Nat→Nat
  | 0,x => x
  | k+1,x => sqUp (sqIter k x)
def expUp (z : Rat) : Rat :=
  (sqIter 10 (((scale:Rat)/(1-z/1024)).ceil.toNat):Rat)/(scale:Rat)

def coeffK (b : Frame) (r : Rat) := 1/(1+b.A*r)
def coeffC (b : Frame) (r : Rat) := min (coeffK b r) ((1-r)/(r*(1+b.A)))
def coeffG (b : Frame) (r : Rat) := (1-r)*coeffK b r/(2*(1+b.A))
def curvature (u : Rat) := 1/2-u/3-u^2/(4*(1-u))
def scaledLower (l r f : Rat) := min (l*f) (r*f)

def momentPhase (b : Frame) (l r : Rat) : Rat :=
  let k := coeffK b r
  let g := coeffG b r
  let c := (1+k)*g
  let e := k*(l/2-b.P)
  let common := max (b.p-r/2) (e+c*b.j)
  let u := b.A*r
  if u<1 then
    let f := curvature u
    let p₀ := b.p+scaledLower l r f
    let signed := b.p+scaledLower l r (f-b.J)
    max common (max signed ((c*p₀+r*e)/(c+r)))
  else common

def shapePhase (b : Frame) (l r : Rat) := coeffC b r*l^2*b.Y/2
def phase (b : Frame) (l r : Rat) :=
  max (shapePhase b l r) (b.Y*l*max 0 (momentPhase b l r))
def full (b : Frame) (l r : Rat) := expUp (-(phase b l r))
def deleted (b : Frame) (l r : Rat) :=
  let base := 3*expUp (-(shapePhase b l r))
  if b.A*r<1 then min base (full b l r/(1-b.A*r)) else base
def node (N i : Nat) : Rat := ((i:Rat)/N)^2
def fixed (b : Frame) (N : Nat) : Nat→Nat
  | 0 => 0
  | k+1 => fixed b N k+((k+1)^4-k^4)*(100000000*deleted b (node N k) (node N (k+1))).ceil.toNat
def price (b : Frame) (N k : Nat) : Rat := b.Z*(fixed b N k:Rat)/(2*(N:Rat)^4*100000000)

structure Interval where
  lo : Rat
  hi : Rat
structure Box where
  radius : Interval
  second : Interval
  ratio : Interval
  degree : Interval
  angle : Interval
structure Slab where
  box : Box
  lo : Rat
  hi : Rat
inductive Method | ordinary | gaussian | marked | radial | split
structure Coupon where
  method : Method
  panels : Nat
  top : Nat
  trial : Rat
  mean : Rat
  w : Rat
  im : Rat
  norm : Rat

def trialOK (b : Box) (u : Rat) : Prop :=
  0<u ∧ u≤1 ∧ b.radius.hi*u≤1 ∧ b.ratio.hi*b.radius.hi^2*u^2<(1-u)*(1-b.radius.hi*u)
instance (b : Box) (u : Rat) : Decidable (trialOK b u) := by unfold trialOK;infer_instance
def secondFloor (b : Box) (u : Rat) : Rat :=
  max b.second.lo (max (1/(1+b.radius.hi)^2) (if trialOK b u then u^2 else 0))
def angularCeiling (b : Box) := min b.angle.hi (2*(1+b.radius.hi)*b.ratio.hi)
def frame (b : Box) (u : Rat) : Frame :=
  ⟨b.radius.hi,b.degree.lo*b.radius.lo^2*secondFloor b u,b.degree.hi*b.radius.hi^2*b.second.hi,
    b.ratio.lo,b.ratio.hi,b.angle.lo,angularCeiling b⟩
def degreeUpper (b : Box) (e : Rat) := max (b.degree.lo*e) (b.degree.hi*e)
def stop (h : Coupon) := node h.panels h.top
def shift (b : Box) (h : Coupon) := b.radius.hi*(1-stop h)
def radExp (b : Box) (x w : Rat) :=
  let k := 13/25*x^2-w^2/8
  k+degreeUpper b k
def ordinaryExponent (b : Box) (x : Rat) := degreeUpper b (((1+x)^2*b.second.hi-1)/2)
def gaussianExponent (b : Box) (x : Rat) := x^2/2+degreeUpper b (x^2/2+(b.second.hi-1)/2)

def shiftCost (b : Slab) (h : Coupon) : Rat :=
  let x := shift b.box h
  match h.method with
  | .ordinary => h.mean*((1+x)*expUp (ordinaryExponent b.box x))
  | .gaussian => h.mean*expUp (gaussianExponent b.box x)
  | .marked => h.mean*expUp ((b.box.degree.hi+1)*x^2/2)/b.lo
  | .radial => h.mean*expUp (radExp b.box x h.w)/b.lo
  | .split => max (h.norm*expUp (radExp b.box x h.w)/b.lo) (expUp (radExp b.box x h.im)/b.lo)

def priced (b : Slab) (h : Coupon) : Prop :=
  let f := frame b.box h.trial
  full f (stop h) (stop h)+shiftCost b h+price f h.panels h.top<1
instance (b : Slab) (h : Coupon) : Decidable (priced b h) := by unfold priced;infer_instance

end Borcea.HighDrift.Light
