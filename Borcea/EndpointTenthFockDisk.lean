import Borcea.EndpointTenthFockReplayPhysical
import Borcea.EndpointTenthSixteenHundred
import Borcea.EndpointTenthTwentyThousand
import Borcea.EndpointWideGaussianComplete

namespace Borcea
open BorceaVariance

/-- A fixed two-dimensional scalar rectangle suffices for the remaining
tenth-disk exclusion, with no polynomial or degree variables in the certificate. -/
theorem EndpointViolation.tenth_radius_gt_from300_of_fock_replay
    (closed : ∀ {X I : ℝ}, 16≤X → X≤200 → 9/40≤I → I≤1 → TenthFockReplay X I → False)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    1/10<a := by
  by_cases hml : 20000≤m
  · exact v.tenth_radius_gt_from20001_of_sector endpoint_wide_gaussian_sector hml ζ hζ
  by_contra! ha
  have hmR : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hmU : (m:ℝ)≤20000 := by exact_mod_cast (by omega : m≤20000)
  let I := (∑j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)
  by_cases hi : 9/40≤I
  · obtain ⟨w⟩ := v.tenth_fock_replay hm ha ζ hζ hi
    have hp := v.tenth_fock_parameters hm ha ζ hζ
    apply closed (v.tenth_mass_gt_sixteen hm ha ζ hζ).le _ hi hp.2.2.2.1 w
    nlinarith only [mul_le_mul hmU (pow_le_pow_left₀ v.radius_pos.le ha 2)
      (sq_nonneg a) (by norm_num : (0:ℝ)≤20000)]
  · apply v.tenth_wide_low_angle_from300 endpoint_wide_gaussian_sector hm ha ζ hζ
    change ¬9/40≤(∑j,(reciprocalFamily a ζ j).im^2)/(m:ℝ) at hi
    linarith only [(div_le_iff₀ hmR).mp (le_of_not_ge hi)]

end Borcea

