import Borcea.EndpointSmallMassGrid

namespace Borcea.TenthCells
open SmallMassGrid (negExp posExp)

structure Box where
  l : ℚ
  u : ℚ
  il : ℚ
  iu : ℚ

structure Probe where
  R : ℚ
  d : ℚ
  c : ℚ
  e : ℚ
  k : ℕ

def node (j : ℕ) : ℚ := (j:ℚ)/256
def G (b : Box) (p : Probe) (x y : ℚ) : ℚ :=
  max (p.e*b.il*x*(1-y)) (p.c*x^2+min (b.il*x*(p.d-y)) (b.iu*y*(p.d-y)))
def step (b : Box) (p : Probe) (j : ℕ) : ℚ :=
  ((2*j+1:ℕ):ℚ)/(2*256^2)*negExp (b.l*G b p (node j) (node (j+1)))
def argument (b : Box) (p : Probe) : ℚ := b.u*(1-node p.k)^2/2
def fee (b : Box) (p : Probe) : ℚ := 245/10*min (p.R^2) (b.u/100000)
def bound (b : Box) (p : Probe) : ℚ :=
  negExp (b.l*G b p (node p.k) (node p.k)) + fee b p*posExp (argument b p) +
  b.u/(1-p.R)*(∑j ∈ Finset.range p.k,step b p j)

def Good (b : Box) (p : Probe) : Prop :=
  0≤b.l ∧ 0≤b.il ∧ 0<p.R ∧ p.R≤1/10 ∧ (p.R=1/10 ∨ b.u≤100000*p.R^2) ∧
  0≤p.d ∧ 0≤p.c ∧ 0≤p.e ∧ 2*(1+p.R)*p.d≤1 ∧
  2*(p.c+p.R/(3*(1-p.R))) ≤ 1-p.R^2 ∧ p.e*(2*(1+p.R))^2≤2 ∧
  p.k≤256 ∧ argument b p<256 ∧ bound b p<1

instance (b : Box) (p : Probe) : Decidable (Good b p) := by unfold Good; infer_instance

inductive Tree where
  | leaf (p : Probe)
  | x (cut : ℚ) (left right : Tree)
  | i (cut : ℚ) (left right : Tree)

def Tree.check : Tree → Box → Bool
  | .leaf p,b => decide (Good b p)
  | .x t a c,b => a.check {b with u:=t} && c.check {b with l:=t}
  | .i t a c,b => a.check {b with iu:=t} && c.check {b with il:=t}

end Borcea.TenthCells
