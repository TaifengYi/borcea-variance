import Borcea.EndpointOuterShapeSound
import Borcea.EndpointOuterShapeBank599
import Borcea.EndpointHundredthCompact300

namespace Borcea
open BorceaVariance

/-- The entire outer compact annulus is excluded, independently of drift,
with at least 599 and at most 10000 critical points. -/
theorem EndpointViolation.outer_annulus_600_to10001 {m : ℕ} (hm : 599≤m) (hU : m≤10000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) : False := by
  rcases le_total (mean (reciprocalFamily a ζ)).re (1/100) with lo|hi
  · exact (v.hundredth_radius_gt_six_from300 (by omega) ζ hζ lo).not_ge hA
  have d : (m:ℝ)*Real.exp (-(m:ℝ)/32)≤1/1000 := by
    apply EndpointShape.degree_decay (M:=599) (by decide) hm
    have H := exp_lower_quadratic_after_nat (x:=(599/32:ℝ)) 15 (by norm_num)
    norm_num at H ⊢
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [H]
  exact EndpointShape.exclude_cover (by omega) hU v ζ hζ ha hA hi EndpointShape.outerCover599
    (by simpa using ha) (by simpa using hA) (by exact_mod_cast hm) (by simpa using d)

end Borcea
