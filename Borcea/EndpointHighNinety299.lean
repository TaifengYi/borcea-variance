import Borcea.EndpointHighNinetySound
import Borcea.EndpointHighNinetyBank.Part19

namespace Borcea
open BorceaVariance

theorem EndpointViolation.high_ratio_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a)
    (hμ : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re) : False :=
  HighDrift.Ninety.exclude_from299 HighDrift.Ninety.Bank299.r1 hm v ζ hζ ha hμ

end Borcea

#print axioms Borcea.EndpointViolation.high_ratio_from300
