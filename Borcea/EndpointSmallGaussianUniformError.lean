import Borcea.EndpointGaussianParts
import Borcea.EndpointGaussianUniformScalar

namespace Borcea
open Set MeasureTheory

/-- The Gaussian error on the local interval is of order inverse square
root of the reciprocal mass, uniformly in the complex linear drift, when the cut is at a small mark. -/
theorem radial_small_gaussian_error (s : Multiset ℂ) (hs : ∀q∈s,‖q‖≤1)
    {H : ℝ} (hHpos : 0<H) (hHle : H≤1/10) (hM : 0≤s.sum.re) (hW : 0<(s.map (fun q => ‖q‖^2)).sum) {D K : ℝ}
    (hdec : (D+1/27)*(s.map (fun q => ‖q‖^2)).sum ≤ (s.map (fun q => q^2)).sum.re/2+s.sum.re/H)
    (hscalar : ∀{T : ℝ}, 0≤T → 41/100*T^3*Real.exp (-D*T^2)+
      (∫t in 0..T,(41/100*t^3+41/100*t^4+123/100*t^2)*Real.exp (-D*t^2))≤K) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let Q := (s.map (fun q => q^2)).sum
    (Real.sqrt W+‖s.sum‖)*‖∫u in 0..H, ((s.map (fun q => 1-(u:ℂ)*q)).prod-
      Complex.exp (-(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q))‖ ≤ K/Real.sqrt W := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let r := Real.sqrt W
  let T := r*H
  let B (u : ℝ) := (s.map (fun q => 1-(u:ℂ)*q)).prod
  let A (u : ℝ) := -(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q
  let E (u : ℝ) := B u - Complex.exp (A u)
  let g (t : ℝ) := Real.exp (-D*t^2)
  let b (u : ℝ) := g (r*u)
  let e (u : ℝ) := (41/100*u^3*W)*b u
  let J (u : ℝ) := u*W*e u+u^2*(W/(1-H))*b u
  let P (t : ℝ) := (41/100*t^3+41/100*t^4+123/100*t^2)*g t
  change 0<W at hW
  change (D+1/27)*W≤Q.re/2+s.sum.re/H at hdec
  have hr : 0<r := Real.sqrt_pos.mpr hW
  have hr2 : r^2=W := Real.sq_sqrt hW.le
  have hH := hHpos.le
  have hT : 0≤T := mul_nonneg hr.le hH
  have hc (u : ℝ) (hu : u∈Icc 0 H) : ‖E u‖≤e u ∧ ‖B u‖≤b u := by
    have hA : (A u).re = -u*s.sum.re-u^2/2*Q.re := by
      dsimp only [A]
      rw [←Complex.ofReal_neg]
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    let d := u^3/(3*(1-(1/10:ℝ)))*W
    have hz : A u= -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q := by dsimp [A]; push_cast; rfl
    have hd0 : 0≤d := by dsimp [d]; positivity [hu.1]
    have hdform : d=10/27*u^3*W := by dsimp [d]; ring
    have hd : d≤41/100*u^3*W := by rw [hdform]; nlinarith only [mul_nonneg (pow_nonneg hu.1 3) hW.le]
    have hD : (A u).re+d ≤ -D*(r*u)^2 := by
      rw [hA,mul_pow,hr2,hdform]
      have hA : u^2*(s.sum.re/H)≤u*s.sum.re := by
        rw [←mul_div_assoc,div_le_iff₀ hHpos]
        nlinarith only [mul_le_mul_of_nonneg_right hu.2 (mul_nonneg hu.1 hM)]
      nlinarith only [hA,mul_le_mul_of_nonneg_left hdec (sq_nonneg u),
        mul_le_mul_of_nonneg_left (hu.2.trans hHle) (mul_nonneg (sq_nonneg u) hW.le)]
    have hxp := gaussian_product_error s hu.1 (hu.2.trans hHle) (by norm_num : (1/10:ℝ)<1) hs
    have hx := gaussian_product_exponent s hu.1 (hu.2.trans hHle) (by norm_num : (1/10:ℝ)<1) hs
    change ‖B u-Complex.exp _‖≤d*Real.exp (_+d) at hxp
    rw [←hz] at hxp
    refine ⟨hxp.trans (mul_le_mul hd (Real.exp_le_exp.mpr hD) (Real.exp_pos _).le (hd0.trans hd)),?_⟩
    obtain ⟨w,hw,hw'⟩ := hx
    change B u=Complex.exp (-(u:ℂ)*s.sum-(u:ℂ)^2/2*Q+w) at hw
    change ‖w‖≤d at hw'
    rw [←hz] at hw
    rw [hw,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    rw [Complex.add_re]
    linarith only [Complex.re_le_norm w,hw',hD]
  have hce : Continuous e := by dsimp [e,b,g]; fun_prop
  have hcb : Continuous b := by dsimp [b,g]; fun_prop
  have hcJ : Continuous J := by dsimp [J]; fun_prop
  have hcP : Continuous P := by dsimp [P,g]; fun_prop
  have hpart := gaussian_error_parts_bound s hs hH (by linarith only [hHle]) e b hce hcb
    (fun u hu => (hc u hu).1) (fun u hu => (hc u hu).2)
  change ‖s.sum‖*‖∫u in 0..H,E u‖≤e H+∫u in 0..H,J u at hpart
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hH
    (Filter.Eventually.of_forall (fun u (hu : u∈Ioc 0 H) => (hc u ⟨hu.1.le,hu.2⟩).1))
    (hce.intervalIntegrable 0 H)
  have hpoint (u : ℝ) (hu : u∈Icc 0 H) : r*e u+J u≤P (r*u) := by
    dsimp only [J,e,b,P]
    rw [←hr2]
    have hD : 0<1-H := by linarith only [hHle]
    have hR : r^2/(1-H)≤(123/100)*r^2 := by
      apply (div_le_iff₀ hD).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hHle (sq_nonneg r),sq_nonneg r]
    have hg := (Real.exp_pos (-D*(r*u)^2)).le
    change 0≤g (r*u) at hg
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (sq_nonneg u)) hg]
  have hcI := intervalIntegral.integral_mono_on (μ:=volume) hH
    (((hce.const_mul r).add hcJ).intervalIntegrable _ _)
    ((hcP.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _) hpoint
  change (∫u in 0..H,r*e u+J u)≤∫u in 0..H,P (r*u) at hcI
  rw [intervalIntegral.integral_add ((hce.const_mul r).intervalIntegrable _ _) (hcJ.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hcI
  have hs0 := hscalar hT
  change 41/100*T^3*g T+(∫t in 0..T,P t)≤K at hs0
  have hvar : r*(∫u in 0..H,P (r*u))=∫t in 0..T,P t := by
    simpa [T,smul_eq_mul] using (intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=H) P r)
  have hedge : r*e H=41/100*T^3*g T := by dsimp [e,b,T]; rw [←hr2]; ring
  change (r+‖s.sum‖)*‖∫u in 0..H,E u‖≤K/r
  apply (le_div_iff₀ hr).mpr
  have he : (r+‖s.sum‖)*‖∫u in 0..H,E u‖≤e H+∫u in 0..H,P (r*u) := by
    linarith only [mul_le_mul_of_nonneg_left hnorm hr.le,hpart,hcI]
  nlinarith only [mul_le_mul_of_nonneg_left he hr.le,hedge,hvar,hs0]

end Borcea
