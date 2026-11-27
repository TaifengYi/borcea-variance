import Borcea.EndpointInnerLowMassSound
import Borcea.EndpointInnerLowBank.CoupledRangeAll

namespace Borcea
open BorceaVariance InnerRadial

/-- Determinant-sensitive prefix and terminal bounds for the positive-drift
inner annulus. The degree runs from 300 through 1,001 inclusive. -/
theorem EndpointViolation.inner_positive_fifth_to_nineteen_fiftieths
    {m : ℕ} (hm : 299≤m) (hU : m≤1000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  refine endpoint_of_valid hm v ζ hζ (aI:=⟨0.2,0.38⟩) (nI:=⟨300,1001⟩)
    (by linarith only [ha]) hA ?_ ?_ hdr ?_
  · constructor <;> norm_num <;> linarith only [ha,hA]
  · have lo : 299≤(m:ℝ) := by exact_mod_cast hm
    have hi : (m:ℝ)≤1000 := by exact_mod_cast hU
    constructor <;> norm_num <;> linarith only [lo,hi]

  · intro k hk z₁ i₁ a₁ v₁ ζ₁ hζ₁ r re ha₁ hn₁ hr hd hs h1 hi
    refine (@MassCovered.valid _ CoupledTwentyC000) hk v₁ ζ₁ hζ₁ r re ha₁ hn₁ ⟨hr.1,?_⟩ hd hs h1 hi
    exact hr.2.trans (by norm_num)

#print axioms EndpointViolation.inner_positive_fifth_to_nineteen_fiftieths

end Borcea
