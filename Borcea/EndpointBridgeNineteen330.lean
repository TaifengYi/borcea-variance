import Borcea.EndpointBridgeMassEleven
import Borcea.EndpointTenthFockComplete

namespace Borcea

/-- Below radius one fifth, the raw reciprocal scale of a normalized
violation exceeds 11.9 for every degree at least 300. -/
theorem EndpointViolation.fifth_mass_gt_eleven_nine {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    119/10<(m:ℝ)*a^2 :=
  CompactFock.Fifth.mass_gt_eleven_nine hm v ζ hζ (v.tenth_radius_gt_from300 hm ζ hζ).le ha

/-- The radius 0.19 disk is excluded throughout degrees 300 to 330. -/
theorem EndpointViolation.radius_gt_nineteen_through330 {m : ℕ} (hm : 299≤m) (hu : m≤329)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    19/100<a := by
  by_contra! ha
  have H := v.fifth_mass_gt_eleven_nine hm (by linarith only [ha]) ζ hζ
  nlinarith only [H,mul_le_mul (show (m:ℝ)≤329 by exact_mod_cast hu)
    (pow_le_pow_left₀ v.radius_pos.le ha 2) (sq_nonneg a) (by norm_num : (0:ℝ)≤329)]

end Borcea
