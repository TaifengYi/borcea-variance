import Borcea.EndpointQuarterSignedDifference
namespace Borcea
open MeasureTheory Set
theorem twenty_eight_high_angle_cubic {m : ℕ} (q : Fin m→ℂ) (hq : ∀i,‖q i‖≤1)
    {a W J R : ℝ} (hp : 0<a) (hA : a≤7/25) (hw : 0<W)
    (floor : (241/250)*(m:ℝ)≤W) (hW : ∑i,‖q i‖^2=W) (hJ : ∑i,(q i).im^2=J)
    (hR : ∑i,(q i).re=R) (hr : 0≤R) (hD : 6*R≤a*W)
    (hEnd : ∑i,‖1-(a:ℂ)*q i‖≤m) (hi : (29/80)*W≤J) :
    W*(7/24)≤∑i,(q i^3).re := by
  let j:=J/W
  let r:=R/(a*W)
  let k:=(∑i,(q i^3).re)/W
  have jp : 29/80≤j := (le_div_iff₀ hw).mpr hi
  have jj : J=W*j := by dsimp only [j]; field_simp
  have rr : R=a*W*r := by dsimp only [r]; field_simp
  have kk : (∑i,(q i^3).re)=W*k := by dsimp only [k]; field_simp
  have rp : 0≤r := div_nonneg hr (mul_pos hp hw).le
  have ru : r≤1/6 := (div_le_iff₀ (mul_pos hp hw)).mpr (by linarith only [hD])
  have h := inner_angular_cubic q hq hp (by linarith only [hA]) hw hW (hJ.trans jj) (hR.trans rr) kk
    (d:=1/6) (Δ:=0) (by simpa using hEnd) (by norm_num) (by simp; nlinarith only [rr,hD])
  have mf : (m:ℝ)/W≤250/241 := (div_le_iff₀ hw).mpr (by linarith only [floor])
  by_contra! bad
  have ku : k≤7/24 := (div_le_iff₀ hw).mpr (by linarith only [bad])
  have price : a*(k-a*r-1+(m:ℝ)/W)≤(7/25)*(7/24-1+250/241) := by
    have co : k-a*r-1+(m:ℝ)/W≤7/24-1+250/241 := by linarith only [ku,mf,mul_nonneg hp.le rp]
    exact (mul_le_mul_of_nonneg_left co hp.le).trans (mul_le_mul_of_nonneg_right hA (by norm_num))
  have co : 2+a^2/2≤2549/1250 := by linarith only [pow_le_pow_left₀ hp.le hA 2]
  nlinarith only [h,mul_le_mul_of_nonneg_right co (show 0≤j by linarith only [jp]),price,
    mul_nonneg (sub_nonneg.mpr jp) (show 0≤j+29/80-2549/7500 by linarith only [jp])]

theorem twenty_eight_cubic_damping {m : ℕ} (q : Fin m→ℂ) (hq : ∀j, ‖q j‖≤1)
    {u W : ℝ} (hp : 0≤u) (hu : u≤7/25) (hW : ∑i,‖q i‖^2=W)
    (hk : W*(7/24)≤∑i,(q i^3).re) :
    ‖∏i,(1-(u:ℂ)*q i)‖≤Real.exp
      ((-(u:ℂ)*(∑i,q i)-((u^2/2:ℝ):ℂ)*(∑i,q i^2)).re) := by
  by_cases hz : ‖∏i,(1-(u:ℂ)*q i)‖=0
  · rw [hz]; positivity
  apply (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
  have h := endpoint_signed_cubic_product q hq hp (by linarith only [hu])
  rw [hW] at h
  have wp : 0≤W := hW ▸ Finset.sum_nonneg fun _ _=> sq_nonneg _
  have cap : u^4/(4*(1-u))≤u^3*(7/72) := by
    rw [div_le_iff₀ (by linarith only [hu])]
    nlinarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg hp 3)]
  rw [←Complex.ofReal_neg]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum]
  nlinarith only [h,mul_le_mul_of_nonneg_right cap wp,mul_le_mul_of_nonneg_right hk (pow_nonneg hp 3)]

end Borcea
