import Borcea.EndpointOuterRadius300
import Borcea.EndpointOuterAngularSound
import Borcea.EndpointOuterAngularBank

namespace Borcea
open BorceaVariance

/-- Unconditional exclusion of the compact annulus from nine quarters to
seven halves in every degree from 300 onwards. -/
theorem EndpointViolation.outer_annulus_seven_halves_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤7/2) : False := by
  rcases le_total a (25/8) with low|hi
  · exact v.outer_annulus_from300_partial hm ζ hζ ha low
  rcases le_total m 10000 with mu|large
  · rcases le_total (mean (reciprocalFamily a ζ)).re (1/100) with low|pos
    · linarith only [v.hundredth_radius_gt_six_from300 hm ζ hζ low,hA]
    have d : (m:ℝ)*Real.exp (-(m:ℝ)/32)≤7/250 := by
      apply EndpointShape.degree_decay (M:=299) (by decide) hm
      have H := exp_lower_quadratic_after_nat (x:=(299/32:ℝ)) 9 (by norm_num)
      norm_num at H ⊢
      rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [H]
    exact EndpointShape.Angular.exclude_cover hm mu v ζ hζ ha (by linarith only [hA]) pos
      EndpointShape.Angular.intermediateCover (by simpa using hi) (by simpa using hA)
      (by exact_mod_cast hm) (by simpa using d)
  · exact v.outer_annulus_from600 (by omega) ζ hζ ha (by linarith only [hA])

end Borcea

#print axioms Borcea.EndpointViolation.outer_annulus_seven_halves_from300
