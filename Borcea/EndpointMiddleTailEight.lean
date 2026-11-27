import Borcea.EndpointMiddleScaledCore
import Borcea.EndpointMiddleSignedWindow

namespace Borcea
open BorceaVariance MeasureTheory Set

theorem EndpointViolation.middle_positive_tail_eight {m : ℕ} (hm0 : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) {b : ℝ} (hb0 : 0≤b) (hba : b≤a)
    (hscale : 8*(∑ j,(reciprocalFamily a ζ j).re)≤b*∑ j,‖reciprocalFamily a ζ j‖^2)
    {T : ℝ} (hcst : b=a ∨ T≤(∑ j,‖reciprocalFamily a ζ j‖^2)*b^2) :
    (∫u in b..a,u*directMajorant (reciprocalFamily a ζ) u 1)≤30*Real.exp (-T/20) := by
  rcases hcst with rfl | hcst
  · simp; positivity
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at hh
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ hh.le)
  change 8*R≤b*W at hscale
  change T≤W*b^2 at hcst
  have hdec (u : ℝ) (hu : b≤u) : 7/10*(u^2*W) ≤ u^2*W-2*u*R := by
    have he := hscale.trans (mul_le_mul_of_nonneg_right hu hw)
    nlinarith only [mul_le_mul_of_nonneg_left he (hb0.trans hu),mul_nonneg (sq_nonneg u) hw]
  have hlate (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1 ≤ u*(W*3*Real.exp (-u^2*W/20)) := by
    have hu0 := hb0.trans hu.1
    have h := compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    change _≤W*3*Real.exp (-(u^2*W-2*u*R)/14) at h
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/20)))).intervalIntegrable _ _) hlate).trans
    (middle_gaussian_tail_integral (by norm_num : (0:ℝ)<20))
  have he : Real.exp (-b^2*W/20)≤Real.exp (-T/20) := Real.exp_le_exp.mpr (by linarith only [hcst])
  linarith only [he,htail]

end Borcea
