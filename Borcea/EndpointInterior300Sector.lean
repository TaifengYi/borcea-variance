import Borcea.EndpointPositiveGaussianCells
import Borcea.EndpointGaussianPricedCell
import Borcea.EndpointPositiveGaussianHalfplane
import Borcea.EndpointMiddleGaussianAdjoint

namespace Borcea
open BorceaVariance MeasureTheory Set
theorem angular_rescale_price (M Q : ℂ) {W Z : ℝ} (hW : 0<W)
    (sector : let L := M/(Real.sqrt W:ℂ)
      let C := Q/(W:ℂ)
      Z ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)‖) :
    Z ≤ (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi 0,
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



/-- Physical rescaling of a lower bound certified with positive drift. -/
theorem markedGaussianAdjoint_lower_of_cell (M Q : ℂ) {W C g Z : ℝ}
    (wp : 0<W) (hr : 0≤M.re) (gb : g*Real.sqrt W≤M.re)
    (cq : (1-2*C)*W≤Q.re) (cn : ‖Q‖≤W) (zn : 0≤Z) (zu : Z≤85/100)
    (sector : C≤23/100 ∨ (C≤2/5 ∧ 5/2*C≤g) ∨ (C<1/2 ∧ 5/4≤g) ∨
      ∃ v d b T : ℝ, 1/3≤g ∧ 0≤C ∧ C<1/2 ∧ 0≤v ∧ C≤v^2*(1-C) ∧
      1/12≤d ∧ 11/20*d≤1 ∧ 11/20*v≤1 ∧ (1-11/20*d)*v≤11/20+d ∧
      0<b ∧ (b-g)^2≤1-2*C ∧ 0<T ∧ T*d≤g ∧
      1+33/20*(3/b^2+6/b^4)≤(1-Z)*T^2+Z*T^2/(1+T)) :
    Z≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖ := by
  have xp := Real.sqrt_pos.mpr wp
  rcases sector with easy|sector
  · apply zu.trans (markedGaussianAdjoint_sector M Q wp hr _ cn)
    nlinarith only [cq,mul_le_mul_of_nonneg_right easy wp.le]
  have H := angular_rescale_price M Q wp (Z:=Z) (by
    let L := M/(Real.sqrt W:ℂ)
    let c := Q/(W:ℂ)
    have lg : g≤L.re := by dsimp only [L];rw [Complex.div_ofReal_re,le_div_iff₀ xp];exact gb
    have lp : 0≤L.re := by dsimp only [L];rw [Complex.div_ofReal_re];positivity
    have cr : 1-2*C≤c.re := by dsimp only [c];rw [Complex.div_ofReal_re,le_div_iff₀ wp];exact cq
    have n : ‖c‖≤1 := by dsimp only [c];rw [norm_div,Complex.norm_real,Real.norm_of_nonneg wp.le,div_le_one wp];exact cn
    rcases sector with ⟨ju,jg⟩|⟨ju,gg⟩|⟨v,d,b,T,gp,ju,ju1,vp,vs,dp,dv,vv,ang,bp,shift,tp,th,price⟩
    · exact zu.trans (positive_gaussian_scaled_angle L c lp (jg.trans lg) ju cr n)
    · exact zu.trans (positive_gaussian_halfplane L c (gg.trans lg) (by linarith only [ju,cr]) n)
    · exact positive_gaussian_priced_cell L c lg gp cr n ju ju1 vp vs dp dv vv ang bp shift tp th zn zu price)
  simpa [markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using H

end Borcea
