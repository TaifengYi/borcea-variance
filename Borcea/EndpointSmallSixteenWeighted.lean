import Borcea.EndpointSmall140UpTo1001
import Borcea.EndpointInnerLowMassSound
import Borcea.EndpointInnerLowBank.EarlySmallGroupAll

namespace Borcea
open BorceaVariance InnerRadial

/-- Weighted signed quadrature excludes the closed radius 0.16 disk throughout degrees 300 through 1001. -/
theorem EndpointViolation.radius_gt_sixteen_weighted_up_to1001 {m : ℕ} (hm : 299≤m) (hU : m≤1000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    0.16<a := by
  by_contra! hA
  have hl := v.radius_gt_fourteen_hundredths_up_to1001 hm hU ζ hζ
  have lower : (299:ℝ)≤m := by exact_mod_cast hm
  have upper : (m:ℝ)≤1000 := by exact_mod_cast hU
  exact v.small_radius_bank hm ζ hζ (by linarith only [hl]) (by linarith only [hA])
    (by constructor <;> norm_num <;> linarith only [hl,hA])
    (by constructor <;> norm_num <;> linarith only [lower,upper]) EarlySmallC000.valid
end Borcea
#print axioms Borcea.EndpointViolation.radius_gt_sixteen_weighted_up_to1001