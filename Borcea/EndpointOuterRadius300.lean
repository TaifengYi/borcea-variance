import Borcea.EndpointOuterShapeAll
import Borcea.EndpointOuterShapeBank299

namespace Borcea
open BorceaVariance

theorem EndpointShape.annulus_by_cover {m M : ℕ} (hm : M≤m) (hM : 299≤M)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {U E : ℚ} (ha : 9/4≤a) (hA : a≤(U:ℝ)) (hU : (U:ℝ)≤6)
    (cover : EndpointShape.Covers M E ⟨9/4,U,0,2⟩)
    (decay : (M:ℝ)*Real.exp (-(M:ℝ)/32)≤(E:ℝ)) : False := by
  rcases le_total m 10000 with hm1|hi
  · rcases le_total (mean (reciprocalFamily a ζ)).re (1/100) with lo|hi
    · exact (v.hundredth_radius_gt_six_from300 (hM.trans hm) ζ hζ lo).not_ge (hA.trans hU)
    exact EndpointShape.exclude_cover (hM.trans hm) hm1 v ζ hζ ha (hA.trans hU) hi cover
      (by simpa using ha) hA (by exact_mod_cast hm) (EndpointShape.degree_decay hM hm decay)
  · exact v.outer_annulus_from600 (by omega) ζ hζ ha (hA.trans hU)

/-- The outer annulus through radius (25/8) is excluded from degree 300. -/
theorem EndpointViolation.outer_annulus_from300_partial {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤(25/8)) : False := by
  apply EndpointShape.annulus_by_cover hm (by decide) v ζ hζ ha (U:=(25/8)) (by simpa using hA) (by norm_num)
    EndpointShape.outerCover299
  have H := exp_lower_quadratic_after_nat (x:=(299/32:ℝ)) 9 (by norm_num)
  norm_num at H ⊢
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [H]

end Borcea

#print axioms Borcea.EndpointViolation.outer_annulus_from300_partial
