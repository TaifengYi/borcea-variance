import Borcea.EndpointHighRadius299.R500P06

namespace Borcea
open BorceaVariance

theorem EndpointViolation.high_ratio_radius500_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : (1/2)≤a)
    (hμ : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re) : False :=
  v.high_ratio_of_radius_cover (L:=(1/2)) (by decide +kernel) Borcea.HighDrift.R500.c1 hm ζ hζ (by simpa using ha) hμ

end Borcea

#print axioms Borcea.EndpointViolation.high_ratio_radius500_from300
