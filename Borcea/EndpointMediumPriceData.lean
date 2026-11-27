import Borcea.EndpointFockExp

namespace Borcea.MediumShape

/-- Upper radius, scaled mass bounds, and normalized real and angular moments. -/
structure Frame where
  A : ℚ
  Y : ℚ
  Z : ℚ
  p : ℚ
  P : ℚ
  j : ℚ
  J : ℚ
  deriving DecidableEq

def coeffK (b : Frame) (r : ℚ) := 1/(1+b.A*r)
def coeffC (b : Frame) (r : ℚ) := min (coeffK b r) ((1-r)/(r*(1+b.A)))
def coeffG (b : Frame) (r : ℚ) := (1-r)*coeffK b r/(2*(1+b.A))
def curvature (u : ℚ) := 1/2-u/3-u^2/(4*(1-u))
def scaledLower (l r f : ℚ) := min (l*f) (r*f)

def momentPhase (b : Frame) (l r : ℚ) : ℚ :=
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

def shapePhase (b : Frame) (l r : ℚ) := coeffC b r*l^2*b.Y/2
def phase (b : Frame) (l r : ℚ) :=
  max (shapePhase b l r) (b.Y*l*max 0 (momentPhase b l r))

def full (b : Frame) (l r : ℚ) := FockArithmetic.expUp (-(phase b l r))
def deleted (b : Frame) (l r : ℚ) :=
  let base := 3*FockArithmetic.expUp (-(shapePhase b l r))
  if b.A*r<1 then min base (full b l r/(1-b.A*r)) else base

def roundUpper (q : ℚ) : ℚ := (⌈100000000*q⌉₊ : ℚ)/100000000
def node (N i : ℕ) : ℚ := ((i:ℚ)/N)^2
def integralPrice (b : Frame) (N top : ℕ) : ℚ :=
  b.Z * ∑ i∈Finset.range top,
    ((node N (i+1))^2-(node N i)^2)/2*roundUpper (deleted b (node N i) (node N (i+1)))

end Borcea.MediumShape
