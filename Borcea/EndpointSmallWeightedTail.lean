import Borcea.EndpointGaussianParts
import Borcea.EndpointUniformGaussianTail

namespace Borcea
open Set MeasureTheory Filter
open scoped Topology

/-- Integration by parts also removes the linear drift from the Gaussian
tail when the cut is exactly the small marked radius. -/
theorem small_mark_weighted_gaussian_tail (M Q : ℂ) {a W : ℝ} (ha : 0<a) (hw : 0<W)
    (hY : 10≤a^2*W) (hM : 0≤M.re) (hQ : (54/100)*W≤Q.re) (hqn : ‖Q‖≤W) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi a,Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤1/4 := by
  let b := 27/100*W
  let g (u : ℝ) := Real.exp (-b*u^2)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let J (u : ℝ) := (u:ℂ)*Q*F u
  have hb : 0<b := by dsimp [b]; positivity
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hcJ : Continuous J := by dsimp [J,F]; fun_prop
  have hgF (u : ℝ) (hu : 0≤u) : ‖F u‖≤g u := by
    dsimp [F,g,b]
    rw [Complex.norm_exp,←Complex.ofReal_neg,Real.exp_le_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg hu hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u)]
  have hsg : IntegrableOn (fun u : ℝ => u*g u) (Ioi a) := by
    have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=(1:ℝ))
      (by norm_num) (by norm_num) hb
    simpa only [Real.rpow_one,Real.rpow_two,g] using hh.mono_set (Ioi_subset_Ioi ha.le)
  have hlim : Tendsto g atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    (tendsto_neg_const_mul_pow_atTop (by decide : (2:ℕ)≠0) (neg_lt_zero.mpr hb))
  have hprim (u : ℝ) : HasDerivAt (fun t : ℝ => -g t/(2*b)) (u*g u) u := by
    have d := (((hasDerivAt_id u).fun_pow 2).const_mul (-b)).exp.neg.div_const (2*b)
    convert d using 1 <;> first | rfl | (dsimp [g]; field_simp <;> ring)
  have hgi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (_ : u∈Ici a) => hprim u) hsg
    (by simpa using hlim.neg.div_const (2*b))
  have hSG : (∫u in Ioi a,u*g u)=g a/(2*b) := by rw [hgi]; ring
  have hJpt (u : ℝ) (hu : u∈Ioi a) : ‖J u‖≤ W*(u*g u) := by
    have h0 := ha.le.trans hu.le
    dsimp [J]
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg h0]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hqn h0) (hgF u h0) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hJmeas := ae_restrict_of_forall_mem (μ:=volume) measurableSet_Ioi hJpt
  have hJi : IntegrableOn J (Ioi a) := (hsg.const_mul W).mono' hcJ.aestronglyMeasurable hJmeas
  have hJn := MeasureTheory.norm_integral_le_of_norm_le (hsg.const_mul W) hJmeas
  rw [integral_const_mul,hSG] at hJn
  have hFmeas := ae_restrict_of_forall_mem (μ:=volume) measurableSet_Ioi (fun u (hu : u∈Ioi a) =>
    (hgF u (ha.le.trans hu.le)).trans (show g u≤a⁻¹*(u*g u) by
      have hh := mul_le_mul_of_nonneg_right hu.le (Real.exp_pos (-b*u^2)).le
      change a*g u≤u*g u at hh
      calc g u ≤ (u*g u)/a := (le_div_iff₀ ha).mpr (by linarith only [hh])
           _ = _ := by ring))
  have hFi : IntegrableOn F (Ioi a) := (hsg.const_mul a⁻¹).mono' hcF.aestronglyMeasurable hFmeas
  have hFn := MeasureTheory.norm_integral_le_of_norm_le (hsg.const_mul a⁻¹) hFmeas
  rw [integral_const_mul,hSG] at hFn
  have hder (t : ℝ) : HasDerivAt F (-M*F t-J t) t := by
    have h1 := ((hasDerivAt_id t).ofReal_comp).neg.mul_const M
    have h2 := (((hasDerivAt_id t).pow 2).div_const 2).ofReal_comp.mul_const Q
    convert (h1.sub h2).cexp using 1 <;> first | rfl | (dsimp [F,J]; push_cast; ring)
  have hFlim : Tendsto F atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hlim
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact hgF u hu
  have hfund := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (_ : u∈Ici a) => hder u)
    ((hFi.const_mul (-M)).sub hJi) hFlim
  rw [integral_sub (hFi.const_mul _) hJi,integral_const_mul] at hfund
  have hid : M*(∫u in Ioi a,F u)=F a-∫u in Ioi a,J u := by linear_combination -hfund
  have hmNorm := (norm_sub_le (F a) (∫u in Ioi a,J u)).trans (add_le_add (hgF a ha.le) hJn)
  rw [←hid,norm_mul] at hmNorm
  have he : g a≤1/14 := by
    dsimp [g,b]
    rw [show -(27/100*W)*a^2=-(27/100*W*a^2) by ring,Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (Real.exp_pos _).le
    rw [←Real.exp_nat_mul]
    calc (14:ℝ)^10 ≤ (27/10:ℝ)^27 := by norm_num
         _ ≤ (Real.exp 1)^27 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = Real.exp ((27:ℕ)*1) := (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by norm_num; nlinarith only [hY])
  have h3 : 3≤a*Real.sqrt W := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [mul_pow,Real.sq_sqrt hw.le]; linarith only [hY]
  have hs : Real.sqrt W*a⁻¹*(g a/(2*b))≤(50/81)*g a := by
    apply (mul_le_mul_iff_right₀ (mul_pos ha (show 0<2*b by positivity))).mp
    have hcan : (a*(2*b))*(Real.sqrt W*a⁻¹*(g a/(2*b)))=Real.sqrt W*g a := by field_simp
    rw [hcan]
    have h := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg W)
    rw [mul_assoc,←sq,Real.sq_sqrt hw.le] at h
    dsimp only [b]
    nlinarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (-b*a^2)).le]
  have hm : W*(g a/(2*b)) = (50/27)*g a := by dsimp [b]; field_simp; ring
  change (Real.sqrt W+‖M‖)*‖∫u in Ioi a,F u‖≤1/4
  rw [hm] at hmNorm
  nlinarith only [hmNorm,mul_le_mul_of_nonneg_left hFn (Real.sqrt_nonneg W),hs,he]

end Borcea
