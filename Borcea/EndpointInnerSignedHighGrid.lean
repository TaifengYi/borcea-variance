import Borcea.EndpointInnerSignedPanel
import Borcea.EndpointInnerRatioGrid
import Borcea.EndpointFockExp

namespace Borcea.InnerSignedAnnulus.High
open FiniteCells InnerRatioGrid

def base (b : Row) (s : ℚ) : PanelRow where
  ratio := b.ratio
  lowMass := b.mass.lo
  highMass := b.mass.hi
  radius := b.radius.hi
  tilt := 2+b.radius.hi^2/4+b.radius.hi^3/2
  curvature := 1/2-b.radius.hi*(1/s-1)/4
  quartic := b.radius.hi^2/(4*(1-b.radius.hi))
  b0 := 0
  b1 := 0
  b2 := 0

def negCap (g : ℚ) := if 0≤g then FockArithmetic.expUp (-g) else 1

def cell (b : Row) (s L l h : ℚ) :=
  let x := b.mass.lo*phasePanel (base b s) l h
  let y := (logPhase b L ⟨l,h⟩).lo
  min (negCap x/(1-b.radius.hi*h)) ((if 0≤y then negCap y else 3)/(1-b.radius.hi))

def weighted (b : Row) (s L : ℚ) (N j : ℕ) : ℕ :=
  let l := node N j
  let h := node N (j+1)
  ⌈1000000*(h^2-l^2)/2*b.mass.hi*cell b s L l h⌉₊

def amount (b : Row) (s L : ℚ) (N : ℕ) : ℕ :=
  ∑j∈Finset.range N,weighted b s L N j

def Good (b : Row) (s L K : ℚ) (N : ℕ) : Prop :=
  0<N ∧ 0<b.mass.lo ∧ 0<b.ratio.lo ∧ 0<s ∧ s≤1 ∧ (amount b s L N:ℚ)/1000000<K

instance (b : Row) (s L K : ℚ) (N : ℕ) : Decidable (Good b s L K N) := by unfold Good;infer_instance

def Covered (b : Row) (s L K : ℚ) : Prop :=
  ∀Y r : ℝ,b.mass.Contains Y→b.ratio.Contains r→
  ∃ d : Row,∃N : ℕ,d.radius=b.radius ∧ d.mass.Contains Y ∧ d.ratio.Contains r ∧ Good d s L K N

theorem single (b : Row) (s L K : ℚ) (N : ℕ) (h : Good b s L K N) : Covered b s L K :=
  fun _ _ hy hr=>⟨b,N,rfl,hy,hr,h⟩

theorem cutMass (R P : Interval) (l t u s L K : ℚ)
    (left : Covered ⟨R,P,⟨l,t⟩⟩ s L K) (right : Covered ⟨R,P,⟨t,u⟩⟩ s L K) :
    Covered ⟨R,P,⟨l,u⟩⟩ s L K := by
  intro Y r hy hr
  rcases le_total Y (t:ℝ) with h|h
  · exact left Y r ⟨hy.1,h⟩ hr
  · exact right Y r ⟨h,hy.2⟩ hr

theorem cutRatio (R M : Interval) (l t u s L K : ℚ)
    (left : Covered ⟨R,⟨l,t⟩,M⟩ s L K) (right : Covered ⟨R,⟨t,u⟩,M⟩ s L K) :
    Covered ⟨R,⟨l,u⟩,M⟩ s L K := by
  intro Y r hy hr
  rcases le_total r (t:ℝ) with h|h
  · exact left Y r hy ⟨hr.1,h⟩
  · exact right Y r hy ⟨h,hr.2⟩

end Borcea.InnerSignedAnnulus.High
