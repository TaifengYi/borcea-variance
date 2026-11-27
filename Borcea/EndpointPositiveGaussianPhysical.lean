import Borcea.EndpointPositiveGaussianCells
import Borcea.EndpointMiddleGaussianAdjoint

namespace Borcea
open BorceaVariance MeasureTheory Set
private theorem angular_rescale (M Q : ℂ) {W : ℝ} (hW : 0<W)
    (sector : let L := M/(Real.sqrt W:ℂ)
      let C := Q/(W:ℂ)
      (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)‖) :
    (85/100:ℝ) ≤ (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi 0,
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ := by
  let v := Real.sqrt W
  let L := M/(v:ℂ)
  let C := Q/(W:ℂ)
  let G (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)
  have hv : 0 < v := Real.sqrt_pos.mpr hW
  have hv2 : v^2 = W := Real.sq_sqrt hW.le
  have hc : (v:ℂ)^2=(W:ℂ) := by exact_mod_cast hv2
  have hh := sector
  have hscale := integral_comp_mul_left_Ioi' G 0 hv
  simp only [mul_zero,Complex.real_smul] at hscale
  have hp (u : ℝ) : G (v*u) = Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q) := by
    dsimp [G,L,C]; congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hv.ne',Complex.ofReal_ne_zero.mpr hW.ne']
    rw [← hc]; ring
  simp_rw [hp] at hscale
  change _ ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,G t‖ at hh
  rw [← hscale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le] at hh
  dsimp only [L] at hh
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,← mul_assoc,
    add_mul,one_mul,div_mul_cancel₀ _ hv.ne'] at hh
  exact hh



/-- The normalized moment sector transfers directly to the marked Gaussian kernel. -/
theorem markedGaussianAdjoint_scaled_angle (M Q : ℂ) {W J : ℝ} (wp : 0<W) (hr : 0≤M.re)
    (qre : Q.re=W-2*J) (qn : ‖Q‖≤W) (ju : J≤2/5*W)
    (hg : 5/2*J≤M.re*Real.sqrt W) :
    85/100≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖ := by
  have xp := Real.sqrt_pos.mpr wp
  have xx := Real.sq_sqrt wp.le
  have H := angular_rescale M Q wp (by
    let L := M/(Real.sqrt W:ℂ)
    let c := Q/(W:ℂ)
    apply positive_gaussian_scaled_angle (j:=J/W) L c
    · dsimp only [L];rw [Complex.div_ofReal_re]; positivity
    · dsimp only [L];rw [Complex.div_ofReal_re]
      apply (mul_le_mul_iff_left₀ wp).mp
      have e : (M.re/Real.sqrt W)*W=M.re*Real.sqrt W := by
        field_simp
        nlinarith only [congrArg (fun t:ℝ=>M.re*t) xx]
      nlinarith only [hg,e,div_mul_cancel₀ J wp.ne']
    · exact (div_le_iff₀ wp).mpr ju
    · dsimp only [c];rw [Complex.div_ofReal_re,le_div_iff₀ wp,qre]
      nlinarith only [div_mul_cancel₀ J wp.ne']
    · dsimp only [c];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg wp.le,div_le_one wp]
      exact qn)
  simpa [markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using H
end Borcea
