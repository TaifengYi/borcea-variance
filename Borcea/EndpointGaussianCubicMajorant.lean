import Borcea.EndpointGaussianThirdRemainder

namespace Borcea
open Set Filter MeasureTheory
open scoped Topology

/-- A cubic upper bound for the Gaussian third-derivative tail. -/
theorem gaussian_cubic_majorant (L c : ℂ) {g h K B D E : ℝ}
    (gp : 0<g) (hp : 0≤h) (gr : g≤L.re) (hr : h≤c.re) (cn : ‖c‖≤1)
    (check : ∀ t : ℝ, 0≤t →
      let H := (g+h*t)*(K+B*t+D*t^2+E*t^3)-(B+2*D*t+3*E*t^2)
      0≤H ∧ t^2*(9-6*h*t^2+t^4)≤H^2) :
    ‖L^2-c‖-K ≤ ‖L‖^3*‖∫ t : ℝ in Ioi 0,
      Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let P (t : ℝ) := K+B*t+D*t^2+E*t^3
  let A (t : ℝ) := Real.exp (-g*t-h*t^2/2)
  let H (t : ℝ) := (g+h*t)*P t-(B+2*D*t+3*E*t^2)
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let J (t : ℝ) := (3*c^2*(t:ℂ)-c^3*(t:ℂ)^3)*F t
  have hh (t : ℝ) (ht : 0≤t) : 0≤H t ∧ t^2*(9-6*h*t^2+t^4)≤(H t)^2 := check t ht
  have d (t : ℝ) : HasDerivAt (fun u => -(P u*A u)) (H t*A t) t := by
    have idt := hasDerivAt_id t
    have p : HasDerivAt P (B+2*D*t+3*E*t^2) t := by
      convert (((idt.const_mul B).const_add K).add ((idt.pow 2).const_mul D)).add
        ((idt.pow 3).const_mul E) using 1 <;> first | rfl | (dsimp [P];ring)
    have a : HasDerivAt A ((-g-h*t)*A t) t := by
      convert ((idt.const_mul (-g)).sub (((idt.pow 2).const_mul h).div_const 2)).exp using 1 <;>
        first | rfl | (dsimp [A];ring)
    convert (p.mul a).neg using 1 <;> first | rfl | (dsimp [H];ring)
  have an (t : ℝ) : 0≤A t := (Real.exp_pos _).le
  have lim (k : ℕ) : Tendsto (fun t : ℝ => t^k*A t) atTop (𝓝 0) := by
    have top : Tendsto (fun t : ℝ => t^k*Real.exp (-g*t)) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) g gp
    apply squeeze_zero' _ _ top
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact mul_nonneg (pow_nonneg ht _) (an _)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht k)
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hp (sq_nonneg t)]
  have l := ((((lim 0).const_mul K).add ((lim 1).const_mul B)).add
      ((lim 2).const_mul D)).add ((lim 3).const_mul E)
  have l' : Tendsto (fun t => -(P t*A t)) atTop (𝓝 0) := by
    simp only [mul_zero,add_zero,pow_zero,one_mul,pow_one] at l
    simpa only [neg_zero] using (l.congr (fun t => show _ = P t*A t by dsimp [P];ring)).neg
  have np (t : ℝ) (ht : t∈Ioi 0) : 0≤H t*A t := mul_nonneg (hh t ht.le).1 (an t)
  have der (t : ℝ) (_ : t∈Ici 0) := d t
  have integr := integrableOn_Ioi_deriv_of_nonneg' der np l'
  have mass := integral_Ioi_of_hasDerivAt_of_nonneg' der np l'
  have mass' : (∫t in Ioi 0,H t*A t)=K := by simpa [P,A] using mass
  have pol (t : ℝ) (ht : 0≤t) : t*‖3-c*(t:ℂ)^2‖≤H t := by
    apply (sq_le_sq₀ (mul_nonneg ht (norm_nonneg _)) (hh t ht).1).mp
    rw [mul_pow]
    have idn : ‖3-c*(t:ℂ)^2‖^2=9-6*c.re*t^2+‖c‖^2*t^4 := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
        show (3:ℂ).re=3 by norm_num,show (3:ℂ).im=0 by norm_num]
      ring
    rw [idn]
    apply le_trans _ (hh t ht).2
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
    have cs : ‖c‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) cn 2
    nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg t),
      mul_le_mul_of_nonneg_right cs (pow_nonneg ht 4)]
  have jn (t : ℝ) (ht : 0≤t) : ‖J t‖≤H t*A t := by
    have f : ‖F t‖≤A t := by
      dsimp only [F,A]; rw [Complex.norm_exp,Real.exp_le_exp,←Complex.ofReal_neg]
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith only [mul_le_mul_of_nonneg_right gr ht,mul_le_mul_of_nonneg_right hr (sq_nonneg t)]
    have ee : J t=(c^2*((t:ℂ)*(3-c*(t:ℂ)^2)))*F t := by dsimp [J];ring
    rw [ee,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht]
    have cs : ‖c‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) cn 2
    exact mul_le_mul ((mul_le_of_le_one_left (mul_nonneg ht (norm_nonneg _)) cs).trans (pol t ht)) f
      (norm_nonneg _) (hh t ht).1
  have j := norm_integral_le_of_norm_le integr (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht => jn t ht.le))
  rw [mass'] at j
  have eq := gaussian_third_remainder L c (gp.trans_le gr) (hp.trans hr) cn
  change L^3*(∫t in Ioi 0,F t)=L^2-c+(∫t in Ioi 0,J t) at eq
  have tr := norm_sub_le (L^3*(∫t in Ioi 0,F t)) (∫t in Ioi 0,J t)
  rw [eq,add_sub_cancel_right] at tr
  rw [←eq,norm_mul,norm_pow] at tr
  linarith only [tr,j]

end Borcea
