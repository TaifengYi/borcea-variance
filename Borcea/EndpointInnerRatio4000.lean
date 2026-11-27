import Borcea.EndpointInnerRatioBank0
import Borcea.EndpointInnerRatioBank1
import Borcea.EndpointInnerRatioBank2
import Borcea.EndpointInnerRatioBank3
import Borcea.EndpointInnerRatioBank4
import Borcea.EndpointInnerRatio4000Transfer

namespace Borcea
open BorceaVariance MeasureTheory InnerRatioGrid

/-- The direct curvature, derivative interpolation and deleted-factor
bounds exclude the inner positive ratio window together. -/
theorem EndpointViolation.inner_ratio_from4000 {m : ℕ} (hm : 4000≤m) (hmU : m≤6000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hA : a≤38/100)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  exact v.inner_ratio_from4000_of_receipts hm hmU ζ hζ box0 box1 box2 box3 box4 box5 box6 box7 box8 box9 box10 box11 box12 box13 box14 box15 box16 ha hA hlo

end Borcea
