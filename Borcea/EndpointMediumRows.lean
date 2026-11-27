import Borcea.EndpointMediumPriceData
import Borcea.FiniteCells

namespace Borcea.MediumShape
open FiniteCells

structure Box where
  radius : Interval
  second : Interval
  ratio : Interval
  degree : Interval
  angle : Interval
  deriving DecidableEq

structure Box.Contains (b : Box) (a s ρ m j : ℝ) : Prop where
  radius : b.radius.Contains a
  second : b.second.Contains s
  ratio : b.ratio.Contains ρ
  degree : b.degree.Contains m
  angle : b.angle.Contains j

def trialOK (b : Box) (u : ℚ) : Prop :=
  0<u ∧ u≤1 ∧ b.radius.hi*u≤1 ∧ b.ratio.hi*b.radius.hi^2*u^2<(1-u)*(1-b.radius.hi*u)

instance (b : Box) (u : ℚ) : Decidable (trialOK b u) := by unfold trialOK;infer_instance

def secondFloor (b : Box) (u : ℚ) : ℚ :=
  max b.second.lo (max (1/(1+b.radius.hi)^2) (if trialOK b u then u^2 else 0))

def angularCeiling (b : Box) := min b.angle.hi (2*(1+b.radius.hi)*b.ratio.hi)

def Box.frame (b : Box) (u : ℚ) : Frame :=
  ⟨b.radius.hi,b.degree.lo*b.radius.lo^2*secondFloor b u,b.degree.hi*b.radius.hi^2*b.second.hi,
    b.ratio.lo,b.ratio.hi,b.angle.lo,angularCeiling b⟩

def degreeUpper (b : Box) (e : ℚ) := max (b.degree.lo*e) (b.degree.hi*e)

structure Coupon where
  panels : ℕ
  top : ℕ
  trial : ℚ
  mean : ℚ
  determinant : ℚ
  deriving DecidableEq

def shiftX (b : Box) (h : Coupon) := b.radius.hi*(1-node h.panels h.top)
def ordinaryExponent (b : Box) (x : ℚ) := degreeUpper b (((1+x)^2*b.second.hi-1)/2)
def gaussianExponent (b : Box) (x : ℚ) := x^2/2+degreeUpper b (x^2/2+(b.second.hi-1)/2)
def deviation (b : Box) (G : ℚ) := b.radius.lo*(1-b.ratio.hi*b.second.hi)-G/b.degree.lo
def radialExponent (b : Box) (x G : ℚ) :=
  let e := 13/25*x^2-(deviation b G)^2/8
  e+degreeUpper b (e+(b.second.hi-1)/2)

def boundary (b : Box) (h : Coupon) : ℚ :=
  let x := shiftX b h
  let G := h.determinant
  if G=0 then (1+x)*FockArithmetic.expUp (ordinaryExponent b x)
  else if G<0 then FockArithmetic.expUp (gaussianExponent b x)
  else max (FockArithmetic.expUp ((b.degree.hi+1)*x^2/2)/G)
    (FockArithmetic.expUp (radialExponent b x G))

def validBoundary (b : Box) (h : Coupon) : Bool :=
  let x := shiftX b h
  let G := h.determinant
  if G=0 then decide (ordinaryExponent b x<32)
  else if G<0 then decide (x≤6/25 ∧ gaussianExponent b x<32)
  else decide (x≤1/10 ∧ 0≤deviation b G ∧ (b.degree.hi+1)*x^2/2<32 ∧ radialExponent b x G<32)

def empty (b : Box) (u : ℚ) : Bool :=
  decide (b.second.hi<secondFloor b u ∨ angularCeiling b<b.angle.lo)

def admitted (b : Box) (h : Coupon) : Bool :=
  let f := b.frame h.trial
  let t := node h.panels h.top
  decide (0<b.degree.lo ∧ 0≤b.radius.lo ∧ 0≤b.ratio.hi ∧ b.ratio.hi*b.second.hi≤1 ∧
    0<h.top ∧ h.top≤h.panels ∧ 0≤h.mean ∧ 2*b.ratio.hi*b.second.hi≤h.mean^2) &&
  validBoundary b h &&
  decide (full f t t+h.mean*boundary b h+integralPrice f h.panels h.top<1)

end Borcea.MediumShape
