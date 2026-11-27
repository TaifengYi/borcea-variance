import Borcea.EndpointAngularTruncation
import Borcea.EndpointSmallAngularIntegral
import Borcea.EndpointSmallMedianCentroid
import Borcea.EndpointInnerMoment

namespace Borcea
open BorceaVariance Set MeasureTheory

theorem EndpointViolation.hundredth_angular_envelopes {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/100) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI' : 9/100 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) :
    let q := reciprocalFamily a ζ
    let X := (m:ℝ)*a^2
    (∀ t ∈ Icc (0:ℝ) (1/2), ‖originProduct q a t‖ ≤
      Real.exp (-(X*(42/1000*t+40/100*t^2)))) ∧
    (∀ t ∈ Icc (0:ℝ) (49/100), ‖originProduct q a t‖ ≤ Real.exp (-(X*(44/1000*t+405/1000*t^2)))) ∧
    (∀ t ∈ Icc (49/100:ℝ) 1, ‖originProduct q a t‖ ≤
      Real.exp (-(475/1000*X*t*(1-t)))) := by
  let q := reciprocalFamily a ζ
  let J := ∑ j, (q j).im^2
  let W := ∑ j, ‖q j‖^2
  let I := J/(m:ℝ)
  have hm0 : 0<m := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm0
  have ha0 := v.radius_pos
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using h.le)
  obtain ⟨hw,hfloor,_,hang,hc,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤m at hw
  change (m:ℝ)≤(1+a)^2*W at hfloor
  change a*J≤2*(1+a)*(∑ j,q j).re at hang
  have hJ : J=(m:ℝ)*I := by dsimp only [I]; field_simp
  have hJ1 : I ≤ 1 := by
    apply (div_le_one hmR).mpr
    apply le_trans _ hw
    apply Finset.sum_le_sum
    intro j _
    calc (q j).im^2 = |(q j).im|^2 := (sq_abs _).symm
         _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  have hI0 : 9/100 ≤ I := hI'
  have hW0 : 0≤W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmoment := v.inner_reciprocal_moment hm (by linarith) ζ hζ
  have hlog : 1 ≤ Real.log ((m:ℝ)+1) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3≤m+1)))
  have hpositive : 0 ≤ secondMoment q-1+Real.log (1+a^2) := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 2*(Real.log ((m:ℝ)+1)-1) by linarith).trans hmoment) hmR
  have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2)
  have hW : (9999/10000:ℝ)*(m:ℝ) ≤ W := by
    have hslow : 9999/10000 ≤ secondMoment q := by
      nlinarith only [hpositive,hlog',pow_le_pow_left₀ ha0.le ha 2]
    rw [show W=(m:ℝ)*secondMoment q from sum_sq_eq_card_mul_secondMoment hm0 q]
    nlinarith only [mul_le_mul_of_nonneg_left hslow hmR.le]
  have hμ : 495/1000*a*((m:ℝ)*I) ≤ ∑ j,(q j).re := by
    rw [← hJ,← Complex.re_sum]
    have hJ0 : 0≤J := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hM : 0≤(∑j,q j).re := nonneg_of_mul_nonneg_right
      ((mul_nonneg ha0.le hJ0).trans hang) (by positivity)
    nlinarith only [hang,mul_le_mul_of_nonneg_right ha hM,hM]
  have hend : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmR,q] using
      (show (∑ j, ‖1-(a:ℂ)*reciprocalFamily a ζ j‖) ≤ m from
        v.segment_factor_budget hm0 ζ hζ ha0.le le_rfl)
  exact hundredth_angular_product_shape hm0 q hq ha0.le ha hI0 hJ1 hJ hend hW hμ

theorem EndpointViolation.hundredth_high_mass_lt_128 {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/100) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : 9/100 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) :
    (m:ℝ)*a^2 < 128 := by
  by_contra! hX
  let X := (m:ℝ)*a^2
  let H := 1-30/X
  let q := reciprocalFamily a ζ
  let f (t : ℝ) := ‖originProduct q a t‖
  change 128≤X at hX
  have hx : 0<X := by linarith
  have hm0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have ha0 := v.radius_pos
  have H0 : 0≤H := by dsimp [H]; have := (div_le_one hx).mpr (show 30≤X by linarith); linarith
  have H1 : H≤1 := sub_le_self _ (by positivity)
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  obtain ⟨hearly,_,hlate⟩ := v.hundredth_angular_envelopes hm ha ζ hζ hI
  have hl (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) H) : f t ≤ Real.exp (-(39/100*X*t*(1-t))) := by
    apply (hlate t ⟨by linarith only [ht.1],ht.2.trans H1⟩).trans
    apply Real.exp_le_exp.mpr
    change -(475/1000*X*t*(1-t)) ≤ -(39/100*X*t*(1-t))
    have hpos := mul_nonneg (mul_nonneg hx.le (show 0≤t by linarith only [ht.1])) (sub_nonneg.mpr (ht.2.trans H1))
    nlinarith only [hpos]
  obtain ⟨hi,he⟩ := endpoint_small_angular_integral_thirty_sharp hX hf.continuousOn hearly hl
  change X/(999/1000)*(∫ t in (0:ℝ)..H,t*f t) ≤ 903/1000 at hi
  change f H≤1/250 at he
  have hraw := v.angular_fraction_test_cap hm ha (by norm_num) ζ hζ H0 H1
  norm_num only [show (1:ℝ)-1/100=99/100 by norm_num] at hraw
  change 1≤f H+‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))+
    X/(99/100)*(∫ t in (0:ℝ)..H,t*f t) at hraw
  have hscale : (m:ℝ)*(a*(1-H))^2=900/X := by
    dsimp only [H]; rw [sub_sub_cancel,mul_pow,div_pow,←mul_assoc]
    change X*(30^2/X^2)=_; field_simp; ring
  rw [hscale] at hraw
  have hμ := v.median_small_reciprocal hm (by linarith) ζ hζ
  change ‖mean q‖≤9*a at hμ
  have h900 : 900/X ≤ 900/128 := (div_le_iff₀ hx).mpr (by linarith)
  have hE : Real.exp (1+900/X/2) ≤ 92 := by
    apply le_of_pow_le_pow_left₀ (by decide : 64≠0) (by norm_num)
    rw [←Real.exp_nat_mul]
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith [Real.exp_one_lt_d9]) 289
    rw [←Real.exp_nat_mul] at hh
    have hd := Real.exp_le_exp.mpr (show ((64:ℕ):ℝ)*(1+900/X/2) ≤ (289:ℕ)*1 by norm_num; linarith)
    have hq : (272/100:ℚ)^289≤92^64 := by decide +kernel
    have hr : (((272/100:ℚ)^289:ℚ):ℝ) ≤ (((92:ℚ)^64:ℚ):ℝ) := by exact_mod_cast hq
    push_cast at hr
    exact hd.trans (hh.trans hr)
  have hmua : ‖mean q‖*a ≤ 9/10000 := by
    nlinarith only [mul_le_mul_of_nonneg_right hμ ha0.le,pow_le_pow_left₀ ha0.le ha 2]
  have hc := mul_le_mul hmua hE (Real.exp_pos _).le (by norm_num)
  nlinarith only [hi,he,hraw,hc]

end Borcea
