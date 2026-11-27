import Borcea.EndpointSmallAngularProduct
import Borcea.EndpointInnerMoment

namespace Borcea
open BorceaVariance Set

theorem tenth_mid_angular_product_shape {m : ℕ} (hm0 : 0<m) (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {a I : ℝ} (ha : 0≤a) (ha1 : a≤32/1000) (hI0 : 75/1000 ≤ I) (hI1 : I≤1)
    (hI : ∑ j,(q j).im^2 = (m:ℝ)*I) (hend : factorMean q a 1 ≤ 1)
    (hs : (998/1000)*(m:ℝ) ≤ ∑ j,‖q j‖^2)
    (hμ : (484/1000)*a*((m:ℝ)*I) ≤ ∑ j,(q j).re) :
    let X := (m:ℝ)*a^2
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), ‖originProduct q a t‖ ≤ Real.exp (-(X*(35/1000*t+385/1000*t^2)))) ∧
    (∀ t ∈ Set.Icc (1/2:ℝ) 1, ‖originProduct q a t‖ ≤ Real.exp (-(43/100*X*t*(1-t)))) := by
  have hX : 0 ≤ (m:ℝ)*a^2 := by positivity
  have signed (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :=
    small_angular_signed_core q hq ha (by linarith) (K:=104/100) (by norm_num) (by linarith) (η:=12/1000) (by linarith) ht ht1 hI
      (c:=487/1000) (by nlinarith only [hs,Nat.cast_nonneg (α:=ℝ) m]) hμ
  constructor
  · intro t ht
    apply (signed t ht.1 (by linarith [ht.2])).trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left _ hX)))
    have u : 35/1000+(385/1000)*t ≤ (484/1000)*I+(487/1000-I)*t := by
      by_cases hb : t ≤ 484/1000
      · nlinarith only [mul_le_mul_of_nonneg_right hI0 (sub_nonneg.mpr hb),ht.1]
      · nlinarith only [mul_le_mul_of_nonneg_right hI1 (sub_nonneg.mpr (le_of_not_ge hb)),ht.2]
    nlinarith only [mul_le_mul_of_nonneg_right u ht.1]
  · intro t ht
    have ht0 : 0≤t := by linarith [ht.1]
    by_cases hlarge : 94/100 ≤ I
    · have hmean := endpoint_angular_factor_cap hm0 q hq ha (K:=2064/1000) (c:=469/1000) (by linarith) (by norm_num) (by norm_num) hend
        (I:=I) (by rw [hI,mul_comm]) ht0 ht.2
      have hf := originProduct_endpoint_bound hm0 q (a*t)
        (show factorMean q (a*t) 1 ≤ _ by simpa [factorMean,Complex.ofReal_mul] using hmean)
      have hexp := Real.add_one_le_exp (-(469/1000*I*a^2*t*(1-t)))
      have hb := (factorMean_nonneg q a t).trans hmean
      have hp := pow_le_pow_left₀ hb (show 1-469/1000*I*a^2*t*(1-t) ≤
        Real.exp (-(469/1000*I*a^2*t*(1-t))) by linarith only [hexp]) m
      have he := hf.trans hp
      rw [←Real.exp_nat_mul] at he
      have heq : originProduct q (a*t) 1 = originProduct q a t := by
        simp [originProduct,QuadraticTangZhang.originProduct,Complex.ofReal_mul]
      rw [heq] at he
      apply he.trans (Real.exp_le_exp.mpr _)
      have hpos := mul_nonneg (mul_nonneg hX ht0) (sub_nonneg.mpr ht.2)
      nlinarith only [mul_le_mul_of_nonneg_right hlarge hpos,hpos]
    · apply (signed t ht0 ht.2).trans (Real.exp_le_exp.mpr _)
      have step : 43/100*(1-t) ≤ (484/1000)*I+(487/1000-I)*t := by
        nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hlarge) (show 0≤t-484/1000 by linarith only [ht.1]),ht.2]
      nlinarith only [mul_le_mul_of_nonneg_right step (mul_nonneg hX ht0)]

theorem EndpointViolation.tenth_mid_angular_envelopes {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤32/1000) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI' : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)) :
    let q := reciprocalFamily a ζ
    let X := (m:ℝ)*a^2
    (∀ t ∈ Icc (0:ℝ) (1/2), ‖originProduct q a t‖ ≤
      Real.exp (-(X*(35/1000*t+385/1000*t^2)))) ∧
    (∀ t ∈ Icc (1/2:ℝ) 1, ‖originProduct q a t‖ ≤
      Real.exp (-(43/100*X*t*(1-t)))) := by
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
  have hI0 : 75/1000 ≤ I := hI'
  have hW0 : 0≤W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmoment := v.inner_reciprocal_moment hm (by linarith) ζ hζ
  have hlog : 1 ≤ Real.log ((m:ℝ)+1) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (by omega : 3≤m+1)))
  have hpositive : 0 ≤ secondMoment q-1+Real.log (1+a^2) := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 2*(Real.log ((m:ℝ)+1)-1) by linarith).trans hmoment) hmR
  have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a^2)
  have hW : (998/1000:ℝ)*(m:ℝ) ≤ W := by
    have hslow : 998/1000 ≤ secondMoment q := by
      nlinarith only [hpositive,hlog',pow_le_pow_left₀ ha0.le ha 2]
    rw [show W=(m:ℝ)*secondMoment q from sum_sq_eq_card_mul_secondMoment hm0 q]
    nlinarith only [mul_le_mul_of_nonneg_left hslow hmR.le]
  have hμ : 484/1000*a*((m:ℝ)*I) ≤ ∑ j,(q j).re := by
    rw [← hJ,← Complex.re_sum]
    have hJ0 : 0≤J := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hM : 0≤(∑j,q j).re := nonneg_of_mul_nonneg_right
      ((mul_nonneg ha0.le hJ0).trans hang) (by positivity)
    nlinarith only [hang,mul_le_mul_of_nonneg_right ha hM,hM]
  have hend : factorMean q a 1 ≤ 1 := by
    simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmR,q] using
      (show (∑ j, ‖1-(a:ℂ)*reciprocalFamily a ζ j‖) ≤ m from
        v.segment_factor_budget hm0 ζ hζ ha0.le le_rfl)
  exact tenth_mid_angular_product_shape hm0 q hq ha0.le ha hI0 hJ1 hJ hend hW hμ


end Borcea
