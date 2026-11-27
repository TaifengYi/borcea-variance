import Borcea.EndpointMiddleSignedWindow

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The one-factor loss in an exponential estimate for a product of
nonnegative moduli is at most e, uniformly in the omitted index. -/
private theorem deleted_mean_exp {m : ℕ} (hm : 0<m) (q : Fin m → ℂ) (a t : ℝ) :
    directMajorant q a t ≤ (m:ℝ)*secondMoment q*
      (3*Real.exp ((m:ℝ)*(factorMean q a t-1))) := by
  let F j := ‖(1:ℂ)-(a:ℂ)*(t:ℂ)*q j‖
  apply weighted_deleted_product_bound hm q (fun j => (1:ℂ)-(a:ℂ)*(t:ℂ)*q j)
  intro j
  rw [norm_prod]
  have he := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤F k))
    (fun k _ => (by linarith only [Real.add_one_le_exp (F k-1)] : F k ≤ Real.exp (F k-1)))
  rw [←Real.exp_sum] at he
  apply he.trans
  have herr := Finset.sum_erase_add Finset.univ (fun k => F k-1) (Finset.mem_univ j)
  have hs : (∑k,F k)=(m:ℝ)*factorMean q a t := by
    dsimp only [F,factorMean]; rw [mul_div_cancel₀ _ (by exact_mod_cast hm.ne')]
  have hsum : (∑ k, (F k-1))=(m:ℝ)*factorMean q a t-m := by
    rw [Finset.sum_sub_distrib,hs]; simp
  rw [hsum] at herr
  calc
    _ ≤ Real.exp (1+(m:ℝ)*(factorMean q a t-1)) := Real.exp_le_exp.mpr
      (by nlinarith only [herr,(norm_nonneg _ : 0≤F j)])
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_nonneg _)

theorem middle_chord_short_of_energy {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a μ s r : ℝ} (ha : 0<a) (hμ : 0<μ) (hs : 0<s) (hr : 0<r) (hrs : r*s=μ)
    (hq : secondMoment q=s) (hmean : (mean q).re=μ) (hrd : r*μ≤1) (h6 : 6*r≤a)
    (hend : factorMean q a 1≤1) {K : ℝ} (hK : 28≤K) (hy : K≤(m:ℝ)*r*μ) :
    (∫u in (0:ℝ)..(3*r),u*directMajorant q u 1) ≤ 12/K+27/100 := by
  let y := (m:ℝ)*r*μ
  let W := (m:ℝ)*s
  let h := 3*r
  let R := (m:ℝ)*μ/2
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hrp : 0<R := by dsimp only [R]; positivity
  have hhp : 0<h := by dsimp only [h]; positivity
  have hKp : 0<K := by linarith only [hK]
  have hy28 : 28≤y := hK.trans hy
  have hch := compact_moment_chord_general hm q (ε:=a-h) hμ hr hrd (by rw [hq,hrs])
    (by dsimp only [h]; linarith only [hr,h6]) (by dsimp only [h]; linarith only [hr])
    (by linarith only [hr,h6]) (le_refl (a-r)) hmean.ge hend
  rw [sub_sub_cancel] at hch
  have hprice t (ht : t∈Icc (0:ℝ) 1) :
      h^2*(t*directMajorant q h t) ≤
      (3*W*h^2)*(t*Real.exp (-(R*h)*t)) + (3*W*h^2)*Real.exp (-(3/10)*y) := by
    have hh := deleted_mean_exp hm q h t
    rw [hq] at hh
    rcases hch.1 t ht with ht' | ht'
    · have e := Real.exp_le_exp.mpr (show (m:ℝ)*(factorMean q h t-1)≤-(R*h)*t by
        dsimp only [R]; nlinarith only [mul_le_mul_of_nonneg_left ht' hmp.le])
      have hh' := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤3)) (mul_nonneg hmp.le hs.le))
      dsimp only [W]
      nlinarith only [mul_le_mul_of_nonneg_left hh' (mul_nonneg (sq_nonneg h) ht.1),
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg hmp.le hs.le)) (sq_nonneg h)) (Real.exp_nonneg (-(3/10)*y))]
    · have hg : 3/10*r*μ ≤ (a-h)*r*μ/(2*(a-r)) := by
        rw [le_div_iff₀ (show 0<2*(a-r) by linarith only [h6,ha])]
        dsimp only [h]
        nlinarith only [mul_le_mul_of_nonneg_right h6 (mul_nonneg hr.le hμ.le)]
      have e := Real.exp_le_exp.mpr (show (m:ℝ)*(factorMean q h t-1)≤-(3/10)*y by
        dsimp only [y]; nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [ht',hg] : factorMean q h t-1≤-(3/10*r*μ)) hmp.le])
      have hh' := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤3)) (mul_nonneg hmp.le hs.le))
      dsimp only [W]
      have ht'': t*directMajorant q h t ≤ directMajorant q h t :=
        mul_le_of_le_one_left (by unfold directMajorant; positivity) ht.2
      nlinarith only [mul_le_mul_of_nonneg_left (ht''.trans hh') (sq_nonneg h),
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3) (mul_nonneg hmp.le hs.le)) (sq_nonneg h)) (mul_nonneg ht.1 (Real.exp_nonneg (-(R*h)*t)))]
  have hI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    ((by unfold directMajorant; fun_prop : Continuous (fun t => h^2*(t*directMajorant q h t))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => (3*W*h^2)*(t*Real.exp (-(R*h)*t))+(3*W*h^2)*Real.exp (-(3/10)*y))).intervalIntegrable _ _) hprice
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous (fun t : ℝ => (3*W*h^2)*(t*Real.exp (-(R*h)*t)))).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hI
  simp only [sub_zero,smul_eq_mul,one_mul] at hI
  have hi := integral_linear_exp (h:=0) (a:=1) (by norm_num) (mul_pos hrp hhp)
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hi
  have he : 100*y ≤ Real.exp (3/10*y) := by
    have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 8
    rw [←Real.exp_nat_mul] at hc; norm_num at hc
    have hg := Real.add_one_le_exp (3/10*y-8)
    have hh := mul_le_mul (by linarith only [hc] : 2800≤Real.exp 8) hg
      (by linarith only [hy28] : 0≤3/10*y-8+1) (Real.exp_nonneg _)
    rw [←Real.exp_add,show 8+(3/10*y-8)=3/10*y by ring] at hh
    linarith only [hh,hy28]
  have hWy : W*h^2=9*y := by dsimp only [W,h,y]; rw [←hrs]; ring
  have htiny : 3*W*h^2*Real.exp (-(3/10)*y) ≤ 27/100 := by
    rw [show -(3/10)*y=-(3/10*y) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [hWy,he]
  have hinit : (3*W*h^2)*(1/(R*h)^2) ≤ 12/K := by
    rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos (mul_pos hrp hhp))]
    have hj : 3*W ≤ 12/K*R^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hKp]
      dsimp only [W,R]
      nlinarith only [mul_le_mul_of_nonneg_right hy (mul_nonneg hmp.le hs.le),
        congrArg (fun v : ℝ => (m:ℝ)^2*μ*v) hrs]
    nlinarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg h)]
  rw [←compact_rescale_majorant]
  change h^2*(∫t in (0:ℝ)..1,t*directMajorant q h t) ≤ _
  have hc : 0≤3*W*h^2 := by dsimp only [W]; positivity
  linarith only [hI,mul_le_mul_of_nonneg_left hi hc,hinit,htiny]

theorem middle_chord_short_of_44_strong {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a μ s r : ℝ} (ha : 0<a) (hμ : 0<μ) (hs : 0<s) (hr : 0<r) (hrs : r*s=μ)
    (hq : secondMoment q=s) (hmean : (mean q).re=μ) (hrd : r*μ≤1) (h6 : 6*r≤a)
    (hend : factorMean q a 1≤1) (hy : 44≤(m:ℝ)*r*μ) :
    (∫u in (0:ℝ)..(3*r),u*directMajorant q u 1) ≤ 3/5 := by
  have h := middle_chord_short_of_energy hm q ha hμ hs hr hrs hq hmean hrd h6 hend (by norm_num : (28:ℝ)≤44) hy
  exact h.trans (by norm_num)

theorem middle_chord_short_of_28 {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a μ s r : ℝ} (ha : 0<a) (hμ : 0<μ) (hs : 0<s) (hr : 0<r) (hrs : r*s=μ)
    (hq : secondMoment q=s) (hmean : (mean q).re=μ) (hrd : r*μ≤1) (h6 : 6*r≤a)
    (hend : factorMean q a 1≤1) (hy : 28≤(m:ℝ)*r*μ) :
    (∫u in (0:ℝ)..(3*r),u*directMajorant q u 1) ≤ 7/10 :=
  (middle_chord_short_of_energy hm q ha hμ hs hr hrs hq hmean hrd h6 hend (by norm_num : (28:ℝ)≤28) hy).trans (by norm_num)

theorem middle_chord_short_of_44 {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a μ s r : ℝ} (ha : 0<a) (hμ : 0<μ) (hs : 0<s) (hr : 0<r) (hrs : r*s=μ)
    (hq : secondMoment q=s) (hmean : (mean q).re=μ) (hrd : r*μ≤1) (h6 : 6*r≤a)
    (hend : factorMean q a 1≤1) (hy : 44≤(m:ℝ)*r*μ) :
    (∫u in (0:ℝ)..(3*r),u*directMajorant q u 1) ≤ 23/25 :=
  (middle_chord_short_of_44_strong hm q ha hμ hs hr hrs hq hmean hrd h6 hend hy).trans (by norm_num)

theorem middle_chord_short {m : ℕ} (hm : 0<m) (q : Fin m → ℂ)
    {a μ s r : ℝ} (ha : 0<a) (hμ : 0<μ) (hs : 0<s) (hr : 0<r) (hrs : r*s=μ)
    (hq : secondMoment q=s) (hmean : (mean q).re=μ) (hrd : r*μ≤1) (h6 : 6*r≤a)
    (hend : factorMean q a 1≤1) (hy : 49≤(m:ℝ)*r*μ) :
    (∫u in (0:ℝ)..(3*r),u*directMajorant q u 1) ≤ 23/25 :=
  middle_chord_short_of_44 hm q ha hμ hs hr hrs hq hmean hrd h6 hend (by linarith only [hy])

end Borcea
