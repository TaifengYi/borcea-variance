import Borcea.EndpointMediumWindowTransfer
import Borcea.EndpointMedium299.Part17

namespace Borcea
open BorceaVariance MediumShape

/-- The middle-ratio exclusion on the radius interval from one half through 53/40. -/
theorem EndpointViolation.medium_near_from299 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/2≤a) (hA : a≤53/40)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False :=
  excludes_window_from299 (by norm_num) (by norm_num) Full299.r2 hm v ζ hζ
    (by simpa using ha) (by simpa using hA) hlo hhi

end Borcea
