import Borcea.EndpointSmallRadius1001
import Borcea.EndpointInnerLowBank.Small140Bank4

namespace Borcea
open BorceaVariance FiniteCells InnerRadial

/-- A normalized violation in degrees 300 through 1001 must have marked radius above 0.14. -/
theorem EndpointViolation.radius_gt_fourteen_hundredths_up_to1001 {m : ℕ} (hm : 299≤m) (hU : m≤1000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    0.14<a := by
  by_contra! hA
  have low := v.radius_gt_twelve_hundredths_up_to1001 hm hU ζ hζ
  have mu : (m:ℝ)≤1000 := by exact_mod_cast hU
  have lower : (663:ℝ)≤(m:ℝ)+1 := by
    by_contra! bad
    have mass := (CompactFock.compact_mass_thresholds hm v ζ hζ (by linarith only [low]) (by linarith only [hA])).2.2.1 (by linarith only [hA])
    try dsimp only at mass
    have up := mul_le_mul (show (m:ℝ)≤662 by linarith only [bad]) (pow_le_pow_left₀ v.radius_pos.le hA 2)
      (sq_nonneg a) (by norm_num : (0:ℝ)≤662)
    linarith only [up,mass]
  exact v.small_radius_bank hm ζ hζ (by linarith only [low]) (by linarith only [hA])
    (by constructor <;> norm_num <;> linarith only [low,hA])
    (by constructor <;> norm_num <;> linarith only [lower,mu]) Small140C000
end Borcea
#print axioms Borcea.EndpointViolation.radius_gt_fourteen_hundredths_up_to1001
