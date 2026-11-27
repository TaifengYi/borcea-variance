import Borcea.EndpointAngularChord
import Borcea.EndpointMiddleGaussian
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Borcea
open BorceaVariance

private theorem signed_log_atom (q : ℂ) (hq : ‖q‖≤1) {u : ℝ} (hu : 0≤u)
    {K η : ℝ} (hu1 : u≤1/10) (hk : 0≤K) (hK : 1≤K*(1-u)) (hη : K*u ≤ 3*η) : Real.log ‖1-(u:ℂ)*q‖ ≤
    -u*q.re - u^2*(‖q‖^2-2*q.im^2)/2 + η*u^2 := by
  let w := -((u:ℂ)*q)
  have hw : ‖w‖ ≤ u := by
    dsimp [w]; rw [norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    exact mul_le_of_le_one_right hu hq
  have he := (Complex.re_le_norm _).trans (Complex.norm_log_sub_logTaylor_le 2
    (show ‖w‖<1 by linarith))
  have hTaylor : Complex.logTaylor (2+1) w = w-w^2/2 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]; ring
  rw [hTaylor,Complex.sub_re,Complex.log_re] at he
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hw 3
  have hi : (1-‖w‖)⁻¹ ≤ K := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    nlinarith only [hK,mul_le_mul_of_nonneg_left hw hk]
  have hmul := mul_le_mul h3 hi (inv_nonneg.mpr (by linarith) : 0≤(1-‖w‖)⁻¹) (pow_nonneg hu 3)
  have hsmall := mul_le_mul_of_nonneg_right hη (sq_nonneg u)
  have hw2 : (w-w^2/2).re = -u*q.re - u^2*(‖q‖^2-2*q.im^2)/2 := by
    dsimp [w]; rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.mul_re,Complex.mul_im,pow_two]; ring
  rw [hw2,show 1+w=1-(u:ℂ)*q by rfl] at he
  norm_num at he
  nlinarith only [he,hmul,hsmall,sq_nonneg u]

theorem small_angular_signed_core {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a I t d c η K : ℝ} (ha : 0≤a) (ha1 : a≤1/10) (hk : 0≤K) (hK : 1≤K*(1-a)) (hη : K*a≤3*η) (ht : 0≤t) (ht1 : t≤1)
    (hI : ∑ j,(q j).im^2 = (m:ℝ)*I)
    (hs : (2*(c+η))*(m:ℝ) ≤ ∑ j,‖q j‖^2)
    (hm : d*a*((m:ℝ)*I) ≤ ∑ j,(q j).re) :
    ‖originProduct q a t‖ ≤ Real.exp (-((m:ℝ)*a^2*
      (d*I*t+(c-I)*t^2))) := by
  let u := a*t
  let F (j : Fin m) := (1:ℂ)-(u:ℂ)*q j
  have hu : 0≤u := mul_nonneg ha ht
  have hua : u≤a := mul_le_of_le_one_right ha ht1
  have hu1 : u≤1/10 := (mul_le_of_le_one_right ha ht1).trans ha1
  have hf (j) : F j ≠ 0 := by
    intro hz
    have he : (u:ℂ)*q j=1 := by change 1-(u:ℂ)*q j=0 at hz; linear_combination -hz
    have hh : ‖(u:ℂ)*q j‖ ≤ u := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]; exact mul_le_of_le_one_right hu (hq j)
    rw [he,norm_one] at hh; linarith
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => signed_log_atom (q j) (hq j) hu hu1 hk (by nlinarith only [hK,mul_le_mul_of_nonneg_left hua hk]) (by nlinarith only [hη,mul_le_mul_of_nonneg_left hua hk] : K*u≤3*η))
  change ∑ j, Real.log ‖F j‖ ≤ _ at hsum
  have hlog : Real.log ‖originProduct q a t‖ = ∑ j, Real.log ‖F j‖ := by
    simp only [originProduct,QuadraticTangZhang.originProduct,F,u,Complex.ofReal_mul,norm_prod]
    rw [Real.log_prod]; intro j _; apply norm_ne_zero_iff.mpr; simpa only [F,u,Complex.ofReal_mul] using hf j
  have hpos : 0 < ‖originProduct q a t‖ := by
    apply norm_pos_iff.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _; simpa only [F,u,Complex.ofReal_mul] using hf j
  rw [← hlog] at hsum
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,
    ←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hI] at hsum
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  dsimp only [u] at hsum
  nlinarith only [hsum,mul_le_mul_of_nonneg_left hm (mul_nonneg ha ht),
    mul_le_mul_of_nonneg_left hs (sq_nonneg (a*t))]

private theorem small_angular_signed_product {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a I t : ℝ} (ha : 0≤a) (ha1 : a≤1/1000) (ht : 0≤t) (ht1 : t≤1)
    (hI : ∑ j,(q j).im^2 = (m:ℝ)*I)
    (hs : (998/1000)*(m:ℝ) ≤ ∑ j,‖q j‖^2)
    (hm : (498/1000)*a*((m:ℝ)*I) ≤ ∑ j,(q j).re) :
    ‖originProduct q a t‖ ≤ Real.exp (-((m:ℝ)*a^2*
      ((498/1000)*I*t+(498/1000-I)*t^2))) := by
  apply small_angular_signed_core q hq ha (by linarith) (K:=102/100) (by norm_num) (by linarith) (η:=1/1000) (by linarith) ht ht1 hI _ hm
  linarith only [hs]

/-- Signed logarithmic decay on the first half and angular chord decay on
the second half, uniform over the high angular-moment interval. -/
theorem small_angular_product_shape {m : ℕ} (hm0 : 0<m) (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a I : ℝ} (ha : 0≤a) (ha1 : a≤1/1000) (hI0 : 9/100 ≤ I) (hI1 : I≤1)
    (hI : ∑ j,(q j).im^2 = (m:ℝ)*I) (hend : factorMean q a 1 ≤ 1)
    (hs : (998/1000)*(m:ℝ) ≤ ∑ j,‖q j‖^2)
    (hμ : (498/1000)*a*((m:ℝ)*I) ≤ ∑ j,(q j).re) :
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), ‖originProduct q a t‖ ≤
      Real.exp (-((m:ℝ)*a^2*(42/1000*t+40/100*t^2)))) ∧
    (∀ t ∈ Set.Icc (1/2:ℝ) 1, ‖originProduct q a t‖ ≤
      Real.exp (-(39/100*((m:ℝ)*a^2)*t*(1-t)))) := by
  have hX : 0 ≤ (m:ℝ)*a^2 := by positivity
  constructor
  · intro t ht
    have h := small_angular_signed_product q hq ha ha1 ht.1 (by linarith [ht.2]) hI hs hμ
    apply h.trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left _ hX)))
    have u : 42/1000+(40/100)*t ≤ (498/1000)*I+(498/1000-I)*t := by
      by_cases ht' : t ≤ 498/1000
      · nlinarith only [mul_le_mul_of_nonneg_right hI0 (sub_nonneg.mpr ht'),ht.1]
      · nlinarith only [mul_le_mul_of_nonneg_right hI1 (sub_nonneg.mpr (le_of_not_ge ht')),ht.2]
    nlinarith only [mul_le_mul_of_nonneg_right u ht.1]
  · intro t ht
    have ht0 : 0≤t := by linarith [ht.1]
    by_cases hlarge : 8/10 ≤ I
    · have hmean := endpoint_angular_factor_bound hm0 q hq ha ha1 hend
        (I:=I) (by rw [hI,mul_comm]) ht0 ht.2
      have hf := originProduct_endpoint_bound hm0 q (a*t)
        (show factorMean q (a*t) 1 ≤ _ by simpa [factorMean,Complex.ofReal_mul] using hmean)
      have hexp := Real.add_one_le_exp (-(498/1000*I*a^2*t*(1-t)))
      have hb := (factorMean_nonneg q a t).trans hmean
      have hp := pow_le_pow_left₀ hb (show 1-498/1000*I*a^2*t*(1-t) ≤
        Real.exp (-(498/1000*I*a^2*t*(1-t))) by linarith only [hexp]) m
      have he := hf.trans hp
      rw [←Real.exp_nat_mul] at he
      have heq : originProduct q (a*t) 1 = originProduct q a t := by
        simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
      rw [heq] at he
      apply he.trans (Real.exp_le_exp.mpr _)
      have hpos := mul_nonneg (mul_nonneg hX ht0) (sub_nonneg.mpr ht.2)
      nlinarith only [mul_le_mul_of_nonneg_right hlarge hpos,hpos]
    · have h := small_angular_signed_product q hq ha ha1 ht0 ht.2 hI hs hμ
      apply h.trans (Real.exp_le_exp.mpr _)
      have h1 : 39/100*(1-t) ≤ (498/1000)*I+(498/1000-I)*t := by
        nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hlarge)
          (show 0 ≤ t-498/1000 by linarith [ht.1]),ht.1]
      nlinarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hX ht0)]

/-- On the disk of radius one hundredth, the signed atom and the exact
angular chord give separate uniform envelopes around the half-segment. -/
theorem hundredth_angular_product_shape {m : ℕ} (hm0 : 0<m) (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a I : ℝ} (ha : 0≤a) (ha1 : a≤1/100) (hI0 : 9/100 ≤ I) (hI1 : I≤1)
    (hI : ∑ j,(q j).im^2 = (m:ℝ)*I) (hend : factorMean q a 1 ≤ 1)
    (hs : (9999/10000)*(m:ℝ) ≤ ∑ j,‖q j‖^2)
    (hμ : (495/1000)*a*((m:ℝ)*I) ≤ ∑ j,(q j).re) :
    let X := (m:ℝ)*a^2
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), ‖originProduct q a t‖ ≤ Real.exp (-(X*(42/1000*t+40/100*t^2)))) ∧
    (∀ t ∈ Set.Icc (0:ℝ) (49/100), ‖originProduct q a t‖ ≤ Real.exp (-(X*(44/1000*t+405/1000*t^2)))) ∧
    (∀ t ∈ Set.Icc (49/100:ℝ) 1, ‖originProduct q a t‖ ≤ Real.exp (-(475/1000*X*t*(1-t)))) := by
  have hX : 0 ≤ (m:ℝ)*a^2 := by positivity
  have signed (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :=
    small_angular_signed_core q hq ha (by linarith) (K:=102/100) (by norm_num) (by linarith) (η:=34/10000) (by linarith) ht ht1 hI
      (c:=496/1000) (by nlinarith only [hs,Nat.cast_nonneg (α:=ℝ) m]) hμ
  refine ⟨?_,?_,?_⟩
  · intro t ht
    apply (signed t ht.1 (by linarith [ht.2])).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left _ hX)))
    have u : 42/1000+(40/100)*t ≤ (495/1000)*I+(496/1000-I)*t := by
      by_cases hb : t ≤ 495/1000
      · nlinarith only [mul_le_mul_of_nonneg_right hI0 (sub_nonneg.mpr hb),ht.1]
      · nlinarith only [mul_le_mul_of_nonneg_right hI1 (sub_nonneg.mpr (le_of_not_ge hb)),ht.2]
    nlinarith only [mul_le_mul_of_nonneg_right u ht.1]
  · intro t ht
    apply (signed t ht.1 (by linarith [ht.2])).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left _ hX)))
    have u : 44/1000+(405/1000)*t ≤ (495/1000)*I+(496/1000-I)*t := by
      nlinarith only [mul_le_mul_of_nonneg_right hI0 (show 0≤495/1000-t by linarith only [ht.2]),ht.1]
    nlinarith only [mul_le_mul_of_nonneg_right u ht.1]
  · intro t ht
    have ht0 : 0≤t := by linarith [ht.1]
    by_cases hlarge : 97/100 ≤ I
    · have hmean := endpoint_hundredth_angular_bound hm0 q hq ha ha1 hend
        (I:=I) (by rw [hI,mul_comm]) ht0 ht.2
      have hf := originProduct_endpoint_bound hm0 q (a*t)
        (show factorMean q (a*t) 1 ≤ _ by simpa [factorMean,Complex.ofReal_mul] using hmean)
      have hexp := Real.add_one_le_exp (-(49/100*I*a^2*t*(1-t)))
      have hb := (factorMean_nonneg q a t).trans hmean
      have hp := pow_le_pow_left₀ hb (show 1-49/100*I*a^2*t*(1-t) ≤
        Real.exp (-(49/100*I*a^2*t*(1-t))) by linarith only [hexp]) m
      have he := hf.trans hp
      rw [←Real.exp_nat_mul] at he
      have heq : originProduct q (a*t) 1 = originProduct q a t := by
        simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
      rw [heq] at he
      apply he.trans (Real.exp_le_exp.mpr _)
      have hpos := mul_nonneg (mul_nonneg hX ht0) (sub_nonneg.mpr ht.2)
      nlinarith only [mul_le_mul_of_nonneg_right hlarge hpos,hpos]
    · apply (signed t ht0 ht.2).trans (Real.exp_le_exp.mpr _)
      have step : 475/1000*(1-t) ≤ (495/1000)*I+(496/1000-I)*t := by
        by_cases hb : t≤495/1000
        · nlinarith only [mul_le_mul_of_nonneg_right hI0 (sub_nonneg.mpr hb),ht.1]
        · nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) (sub_nonneg.mpr (le_of_not_ge hb)),ht.1]
      nlinarith only [mul_le_mul_of_nonneg_right step (mul_nonneg hX ht0)]

end Borcea
