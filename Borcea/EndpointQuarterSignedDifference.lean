import Borcea.EndpointGaussianExponentialDifference
import Borcea.EndpointInnerAngularCubic
namespace Borcea
open MeasureTheory Set

theorem complex_exp_remainder_left {r : ℂ} (hr : r.re≤0) : ‖Complex.exp r-1‖≤‖r‖ := by
  let f (t : ℝ) := Complex.exp ((t:ℂ)*r)
  have df (t : ℝ) : HasDerivAt f (r*f t) t := by
    simpa [f,mul_comm] using (((hasDerivAt_id t).ofReal_comp).mul_const r).cexp
  have b := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (Filter.Eventually.of_forall (fun t (ht : t∈Ioc (0:ℝ) 1) => show ‖r*f t‖≤‖r‖ by
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      dsimp only [f]; rw [Complex.norm_exp,Real.exp_le_one_iff]
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
        mul_nonpos_of_nonneg_of_nonpos ht.1.le hr))
    ((continuous_const : Continuous (fun _ : ℝ=>‖r‖)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>df t)
    ((by dsimp [f]; fun_prop : Continuous (fun t : ℝ=>r*f t)).intervalIntegrable _ _)] at b
  simpa [f] using b

theorem quarter_signed_exponential_difference (s : Multiset ℂ)
    (hs : ∀q∈s,‖q‖≤1) {u : ℝ} (hu : 0≤u) (hu1 : u<1)
    (damp : ‖(s.map (fun q=>1-(u:ℂ)*q)).prod‖≤Real.exp
      ((-(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*(s.map (fun q=>q^2)).sum).re)) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let Q := (s.map (fun q => q^2)).sum
    let S := W*u^3/(3*(1-u))
    let A := -(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q
    ‖(s.map (fun q=>1-(u:ℂ)*q)).prod-Complex.exp A‖≤Real.exp A.re*S := by
  intro W Q S A
  obtain ⟨r,h,he⟩ := gaussian_product_exponent s hu le_rfl hu1 hs
  have p : (s.map (fun q=>1-(u:ℂ)*q)).prod=Complex.exp (A+r) := by
    dsimp only [A,Q]; push_cast; exact h
  have e : ‖r‖≤S := by dsimp only [S,W]; convert he using 1 <;> ring
  rw [p,Complex.norm_exp,Real.exp_le_exp,Complex.add_re] at damp
  have er := complex_exp_remainder_left (r:=r) (by change A.re+r.re≤A.re at damp; linarith only [damp])
  rw [p,Complex.exp_add,←mul_sub_one,norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (er.trans e) (Real.exp_nonneg _)

theorem quarter_high_angle_cubic {m : ℕ} (q : Fin m→ℂ) (hq : ∀i,‖q i‖≤1)
    {a W J R : ℝ} (hp : 0<a) (hA : a≤1/4) (hw : 0<W)
    (floor : (243/250)*(m:ℝ)≤W) (hW : ∑i,‖q i‖^2=W) (hJ : ∑i,(q i).im^2=J)
    (hR : ∑i,(q i).re=R) (hr : 0≤R) (hD : 6*R≤a*W)
    (hEnd : ∑i,‖1-(a:ℂ)*q i‖≤m) (hi : (71/200)*W≤J) :
    W/4≤∑i,(q i^3).re := by
  let j:=J/W
  let r:=R/(a*W)
  let k:=(∑i,(q i^3).re)/W
  have jp : 71/200≤j := (le_div_iff₀ hw).mpr hi
  have jj : J=W*j := by dsimp only [j]; field_simp
  have rr : R=a*W*r := by dsimp only [r]; field_simp
  have kk : (∑i,(q i^3).re)=W*k := by dsimp only [k]; field_simp
  have rp : 0≤r := div_nonneg hr (mul_pos hp hw).le
  have ru : r≤1/6 := (div_le_iff₀ (mul_pos hp hw)).mpr (by linarith only [hD])
  have h := inner_angular_cubic q hq hp (by linarith only [hA]) hw hW (hJ.trans jj) (hR.trans rr) kk
    (d:=1/6) (Δ:=0) (by simpa using hEnd) (by norm_num) (by simp; nlinarith only [rr,hD])
  have mf : (m:ℝ)/W≤250/243 := (div_le_iff₀ hw).mpr (by linarith only [floor])
  by_contra! bad
  have ku : k≤1/4 := (div_le_iff₀ hw).mpr (by linarith only [bad])
  have price : a*(k-a*r-1+(m:ℝ)/W)≤(1/4)*(1/4-1+250/243) := by
    have co : k-a*r-1+(m:ℝ)/W≤1/4-1+250/243 := by linarith only [ku,mf,mul_nonneg hp.le rp]
    exact (mul_le_mul_of_nonneg_left co hp.le).trans (mul_le_mul_of_nonneg_right hA (by norm_num))
  have co : 2+a^2/2≤65/32 := by linarith only [pow_le_pow_left₀ hp.le hA 2]
  nlinarith only [h,mul_le_mul_of_nonneg_right co (show 0≤j by linarith only [jp]),price,
    mul_nonneg (sub_nonneg.mpr jp) (show 0≤j+71/200-65/192 by linarith only [jp])]

theorem quarter_cubic_damping {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W : ℝ} (hp : 0≤u) (hu : u≤1/4) (hW : ∑i,‖q i‖^2=W)
    (hk : W/4≤∑i,(q i^3).re) :
    ‖∏i,(1-(u:ℂ)*q i)‖≤Real.exp
      ((-(u:ℂ)*(∑i,q i)-((u^2/2:ℝ):ℂ)*(∑i,q i^2)).re) := by
  by_cases hz : ‖∏i,(1-(u:ℂ)*q i)‖=0
  · rw [hz]; positivity
  apply (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
  have h := endpoint_signed_cubic_product q hq hp (by linarith only [hu])
  rw [hW] at h
  have wp : 0≤W := hW ▸ Finset.sum_nonneg fun _ _=> sq_nonneg _
  have cap : u^4/(4*(1-u))≤u^3/12 := by
    rw [div_le_iff₀ (by linarith only [hu])]
    nlinarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hp 3)]
  rw [←Complex.ofReal_neg]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  nlinarith only [h,mul_le_mul_of_nonneg_right cap wp,mul_le_mul_of_nonneg_right hk (pow_nonneg hp 3)]

end Borcea
