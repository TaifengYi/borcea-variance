import Borcea.EndpointSmallAngularProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Borcea
open BorceaVariance

private theorem signed_cubic_atom (q : ℂ) (hq : ‖q‖≤1) {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    Real.log ‖1-(u:ℂ)*q‖ ≤ -u*q.re-u^2/2*(q^2).re-u^3/3*(q^3).re
      + (u^4/(4*(1-u)))*‖q‖^2 := by
  let w := -((u:ℂ)*q)
  have hw : ‖w‖ = u*‖q‖ := by simp [w,Real.norm_of_nonneg hu]
  have hwu : ‖w‖≤u := hw.trans_le (mul_le_of_le_one_right hu hq)
  have he := (Complex.re_le_norm _).trans (Complex.norm_log_sub_logTaylor_le 3 (hwu.trans_lt hu1))
  have hT : Complex.logTaylor (3+1) w=w-w^2/2+w^3/3 := by norm_num [Complex.logTaylor,Finset.sum_range_succ]; ring
  have ID : w-w^2/2+w^3/3 = -((u:ℂ)*q)-((u^2/2:ℝ):ℂ)*q^2-((u^3/3:ℝ):ℂ)*q^3 := by dsimp [w]; push_cast; ring
  rw [hT,ID,Complex.sub_re,Complex.log_re] at he
  simp only [sub_self,neg_zero,Complex.ofReal_zero,zero_sub,Complex.sub_re,Complex.neg_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at he
  have hi := inv_anti₀ (sub_pos.mpr hu1) (sub_le_sub_left hwu 1)
  have hq4 : ‖q‖^4≤‖q‖^2 := pow_le_pow_of_le_one (norm_nonneg _) hq (by decide)
  have hp := mul_le_mul_of_nonneg_left hq4 (pow_nonneg hu 4)
  rw [←mul_pow,←hw] at hp
  have ht := mul_le_mul hp hi (inv_nonneg.mpr (sub_nonneg.mpr (hwu.trans hu1.le))) (by positivity)
  norm_num at he
  change Real.log ‖1+w‖ ≤ _
  have hex : (u^4*‖q‖^2)*(1-u)⁻¹/4 = (u^4/(4*(1-u)))*‖q‖^2 := by field_simp [ne_of_gt (sub_pos.mpr hu1)]
  nlinarith only [he,ht,hex]

/-- The signed cubic upper bound for the critical-point product in the
registered bridge calculation. Its quartic remainder retains the second
moment, and the cubic coefficient keeps its sign. -/
theorem endpoint_signed_cubic_product {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    Real.log ‖∏ j, (1-(u:ℂ)*q j)‖ ≤
      -u*(∑ j,(q j).re) - u^2/2*(∑j,(q j^2).re) - u^3/3*(∑j,(q j^3).re) +
      (u^4/(4*(1-u)))*(∑j,‖q j‖^2) := by
  have hn (j : Fin m) : 1-(u:ℂ)*q j ≠ 0 := by
    intro h
    have he : (u:ℂ)*q j=1 := by linear_combination -h
    have hn : ‖(u:ℂ)*q j‖≤u := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]; exact mul_le_of_le_one_right hu (hq j)
    rw [he,norm_one] at hn; linarith
  rw [norm_prod,Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hn j))]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => signed_cubic_atom (q j) (hq j) hu hu1)
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] using h

/-- The signed angular moment bounds the real cubic coefficient. This
is the unnormalized inequality Re(k₃) ≥ (ν+s−1)/s + 4 U T₃. -/
theorem endpoint_signed_cubic_moment {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1) :
    (∑ j,(q j).re) + (∑ j,‖q j‖^2) - (m:ℝ) - 4*∑ j,(q j).re*(q j).im^2 ≤
      ∑ j,(q j^3).re := by
  have h (j : Fin m) : (q j).re+‖q j‖^2-1-4*((q j).re*(q j).im^2)≤(q j^3).re := by
    have hr := (Complex.re_le_norm (q j)).trans (hq j)
    have hs := pow_le_pow_left₀ (norm_nonneg (q j)) (hq j) 2
    have hn := mul_nonneg (sub_nonneg.mpr hr) (show 0≤1-‖q j‖^2 by linarith only [hs])
    have hnorm : ‖q j‖^2=(q j).re^2+(q j).im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    rw [hnorm] at hn ⊢
    simp only [pow_succ,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,pow_zero] 
    nlinarith only [hn]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  simpa only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,←Finset.mul_sum] using hh

/-- The normalized cubic estimate used by the moderate-mark sector boxes.
The variables are the reciprocal angular fraction, normalized drift and a
lower endpoint for the normalized real cubic moment. -/
theorem endpoint_signed_cubic_scaled {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a t W U ρ K : ℝ} (ha : 0≤a) (ha1 : a<1) (ht : 0≤t) (ht1 : t≤1)
    (hW : ∑ j,‖q j‖^2 = W) (hU : ∑ j,(q j).im^2 = W*U)
    (hρ : ∑ j,(q j).re = a*W*ρ) (hK : W*K ≤ ∑j,(q j^3).re) :
    (a^2*W)*(ρ*t+(1/2-U)*t^2+(a/3)*K*t^3-a^2*t^4/(4*(1-a))) ≤
      -Real.log ‖∏ j, (1-((a*t:ℝ):ℂ)*q j)‖ := by
  let u := a*t
  have hu : 0≤u := mul_nonneg ha ht
  have hua : u≤a := mul_le_of_le_one_right ha ht1
  have hw : 0≤W := hW ▸ Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  have hQ : (∑ j,(q j^2).re)=W-2*(W*U) := by
    have eq (j : Fin m) : (q j^2).re=‖q j‖^2-2*(q j).im^2 := by
      rw [pow_two,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring
    simp only [eq,Finset.sum_sub_distrib,←Finset.mul_sum,hW,hU]
  have h := endpoint_signed_cubic_product q hq hu (hua.trans_lt ha1)
  rw [hW,hQ,hρ] at h
  have hi : (1-u)⁻¹≤(1-a)⁻¹ := inv_anti₀ (sub_pos.mpr ha1) (sub_le_sub_left hua 1)
  have hrem : (u^4/(4*(1-u)))*W ≤ (u^4/(4*(1-a)))*W := by
    apply mul_le_mul_of_nonneg_right _ hw
    exact div_le_div_of_nonneg_left (pow_nonneg hu 4) (by positivity) (by linarith only [hua])
  have ht3 := mul_le_mul_of_nonneg_left hK (by positivity : 0≤u^3/3)
  have hrew : (a^2*W)*(ρ*t+(1/2-U)*t^2+(a/3)*K*t^3-a^2*t^4/(4*(1-a))) =
      u*(a*W*ρ)+u^2/2*(W-2*(W*U))+u^3/3*(W*K)-(u^4/(4*(1-a)))*W := by
    dsimp only [u]; ring
  rw [hrew]; change _ ≤ -Real.log ‖∏ j,(1-(u:ℂ)*q j)‖
  linarith only [h,hrem,ht3]

end Borcea
