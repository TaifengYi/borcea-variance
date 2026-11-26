import Borcea.LargeRadialClosureGaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Borcea
open Set MeasureTheory

/-- Uniform half-Gaussian tail for the original low-drift sector. -/
theorem exterior_gaussian_tail (M Q : ℂ) {W : ℝ} (hW : 216 ≤ W)
    (hM : 0 ≤ M.re) (hQ : (81/100)*W ≤ Q.re)
    (hweight : Real.sqrt W+‖M‖ ≤ (435/1000)*W) :
    let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
    (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ), F u‖ ≤ 9/50 := by
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let h : ℝ := 9/50
  let d := (81/100)*W*h
  let c := (81/200)*W*h^2
  have hW0 : 0<W := by linarith
  have hpos : 0<h := by norm_num [h]
  have hd : 0<d := by dsimp [d]; positivity
  have hgt : 17/6 ≤ c := by dsimp [c,h]; linarith
  have he (u : ℝ) (hu : h<u) : ‖F u‖ ≤ Real.exp c * Real.exp (-d*u) := by
    dsimp only [F]; rw [Complex.norm_exp,←Real.exp_add]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    dsimp only [d,c,h]
    have hμ := mul_nonneg (hpos.trans hu).le hM
    have hqa := mul_le_mul_of_nonneg_left hQ (sq_nonneg u)
    have hsq := mul_nonneg hW0.le (sq_nonneg (u-9/50))
    linarith only [hμ,hqa,hsq]
  have hI := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) h).const_mul (Real.exp c)
  have hint := MeasureTheory.norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi he)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hd)] at hint
  have hsimp : Real.exp c * (-Real.exp (-d*h)/(-d)) = Real.exp (-c)/d := by
    rw [neg_div_neg_eq,← mul_div_assoc,← Real.exp_add]
    congr 2; dsimp [c,d]; ring
  change ‖∫ u : ℝ in Ioi h,F u‖ ≤ _ at hint
  have htail : ‖∫ u : ℝ in Ioi h,F u‖ ≤ Real.exp (-c)/d := by
    convert hint.trans_eq hsimp using 1 <;> ring
  have hbound : (50/3:ℝ) ≤ Real.exp c := by
    have hnum := Real.sum_le_exp_of_nonneg (x:=17/6) (by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at hnum
    exact (by linarith : (50/3:ℝ) ≤ Real.exp (17/6)).trans (Real.exp_le_exp.mpr hgt)
  have hb : Real.exp (-c) ≤ 3/50 := by
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num : (0:ℝ)<50/3) hbound).trans (by norm_num)
  change (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi h,F u‖ ≤ _
  apply (mul_le_mul hweight (htail.trans (div_le_div_of_nonneg_right hb hd.le))
    (norm_nonneg _) (by positivity)).trans
  rw [← mul_div_assoc,div_le_iff₀ hd]
  dsimp [d,h]; linarith

end Borcea