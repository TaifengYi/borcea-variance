import Borcea.EndpointOuterShapePrices

namespace Borcea.EndpointShape

structure Box where
  al : ℚ
  au : ℚ
  kl : ℚ
  ku : ℚ

def Box.contains (b : Box) (a k : ℝ) :=
  (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.kl:ℝ)≤k ∧ k≤b.ku

def driftBase (b : Box) := max (b.al/100) (b.al*max 0 (b.kl-1))
def angularPrice (b : Box) := 2+2/b.al
def driftHigh (b : Box) := max (driftBase b) ((23/100)*b.kl/angularPrice b)
def makeRow (b : Box) (rho invS drift : ℚ) : Row :=
  ⟨b.kl,b.ku,rho,invS,drift/rho,angularPrice b⟩

def midLate (p : ℕ) : ℚ :=
  ((1/2)^(p+1)-(1/4)^(p+1))/(p+1)+(1-(1/2)^(p+1))/(p+1)/1000
def directCost (b : Box) (r : Row) (E : ℚ) :=
  r.hi*price r 1 + b.au*b.ku*E*midLate 1
def adjointCost (b : Box) (r : Row) (E : ℚ) :=
  23/5*(r.hi*r.rho*price r 2+b.au^2*b.ku*E*midLate 2)

def Valid (M E : ℚ) (b : Box) (rho invS : ℚ) : Prop :=
  let low := makeRow b rho invS (driftBase b)
  let high := makeRow b rho invS (driftHigh b)
  2≤b.al ∧ 0≤b.kl ∧ 0 < rho ∧ 0 < invS ∧ b.au≤M*rho^2 ∧ 1≤M*b.al*invS^2 ∧
    (directCost b low E<998/1000 ∨ adjointCost b low E<99/100) ∧ directCost b high E<998/1000
instance (M E : ℚ) (b : Box) (rho invS : ℚ) : Decidable (Valid M E b rho invS) := by
  unfold Valid;infer_instance

def Covers (M E : ℚ) (b : Box) : Prop := ∀ a k : ℝ, b.contains a k →
  ∃ (c : Box) (rho invS : ℚ), c.contains a k ∧ Valid M E c rho invS

theorem oneBox {M E : ℚ} (b : Box) (rho invS : ℚ) (h : Valid M E b rho invS) : Covers M E b :=
  fun _ _ hb => ⟨b,rho,invS,hb,h⟩

theorem splitA {M E al au kl ku : ℚ} (mid : ℚ)
    (l : Covers M E ⟨al,mid,kl,ku⟩) (r : Covers M E ⟨mid,au,kl,ku⟩) :
    Covers M E ⟨al,au,kl,ku⟩ := by
  rintro a k ⟨a0,a1,k0,k1⟩
  rcases le_total a (mid:ℝ) with h|h
  · exact l a k ⟨a0,h,k0,k1⟩
  · exact r a k ⟨h,a1,k0,k1⟩

theorem splitK {M E al au kl ku : ℚ} (mid : ℚ)
    (l : Covers M E ⟨al,au,kl,mid⟩) (r : Covers M E ⟨al,au,mid,ku⟩) :
    Covers M E ⟨al,au,kl,ku⟩ := by
  rintro a k ⟨a0,a1,k0,k1⟩
  rcases le_total k (mid:ℝ) with h|h
  · exact l a k ⟨a0,a1,k0,h⟩
  · exact r a k ⟨a0,a1,h,k1⟩

end Borcea.EndpointShape
