import Borcea.EndpointMiddleAdjointCells
import Borcea.EndpointMiddleSignedIntegral

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Signed log-product price before dividing by the omitted factor. The
quadratic lower bound and cubic upper loss may be varied by the caller. -/
theorem middle_signed_product_price {m : ℕ} (q : Fin m → ℂ) (hq : ∀j,‖q j‖≤1)
    {u W R C : ℝ} (hu : 0≤u) (hu1 : u<1) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hQ : C*W≤∑j,(q j^2).re) :
    ‖∏j,(1-(u:ℂ)*q j)‖ ≤ Real.exp (-R*u-u^2/2*(C*W)+u^3/3*W+u^4/(4*(1-u))*W) := by
  have h₃ : -W ≤ ∑j,(q j^3).re := by
    have h (j : Fin m) : -‖q j‖^2≤(q j^3).re := by
      have h1 := Complex.re_le_norm (-(q j^3))
      rw [Complex.neg_re,norm_neg,norm_pow] at h1
      linarith only [h1,pow_le_pow_of_le_one (norm_nonneg (q j)) (hq j) (by decide : 2≤3)]
    simpa only [Finset.sum_neg_distrib,hW] using (Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j)
  have he := endpoint_signed_cubic_product q hq hu hu1
  rw [hR,hW] at he
  by_cases hz : ‖∏j,(1-(u:ℂ)*q j)‖=0
  · rw [hz]; positivity
  · apply (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mp
    nlinarith only [he,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hu 3)]

/-- Scaling the local signed product by the missing factor gives a
time-cell upper bound for the exact physical cubic remainder. -/
theorem middle_deleted_price_of_full {m : ℕ} (q : Fin m → ℂ) (hq : ∀j,‖q j‖≤1)
    {u a t W P : ℝ} (hu : 0≤u) (hu1 : u<1) (hut : a*t=u)
    (hW : ∑j,‖q j‖^2=W) (hP : ‖∏j,(1-(u:ℂ)*q j)‖≤P) :
    directMajorant q a t ≤ W*(P/(1-u)) := by
  let F j := ‖(1:ℂ)-(u:ℂ)*q j‖
  have hF j : 1-u≤F j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at h
    dsimp only [F]; linarith only [h,mul_le_of_le_one_right hu (hq j)]
  rw [norm_prod] at hP
  have hd j : ∏ k ∈ Finset.univ.erase j,F k≤P/(1-u) := by
    apply (le_div_iff₀ (sub_pos.mpr hu1)).mpr
    have h := mul_le_mul_of_nonneg_left (hF j) (Finset.prod_nonneg (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤F k)))
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ j)] at h
    exact h.trans hP
  have h := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mul_le_mul_of_nonneg_left (hd j) (sq_nonneg ‖q j‖)
  rw [←Finset.sum_mul,hW] at h
  simpa only [directMajorant,←Complex.ofReal_mul,hut,F] using h

/-- At most half a unit along the ray, angular energy below six percent
leaves a signed Gaussian curvature of 0.148 times the second moment. -/
theorem middle_signed_half_product {m : ℕ} (q : Fin m → ℂ) (hq : ∀j,‖q j‖≤1)
    {u W R : ℝ} (hu : 0≤u) (hu1 : u≤1/2) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hQ : 88/100*W≤∑j,(q j^2).re) :
    ‖∏j,(1-(u:ℂ)*q j)‖ ≤ Real.exp (-R*u-(37/250)*W*u^2) := by
  apply (middle_signed_product_price q hq hu (by linarith) hW hR hQ).trans
  apply Real.exp_le_exp.mpr
  have hw : 0≤W := hW ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h4 : u^4/(4*(1-u)) ≤ u^2/8 := by
    rw [div_le_iff₀ (show 0<4*(1-u) by linarith only [hu1])]
    have h2 := pow_le_pow_left₀ hu hu1 2
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg u),mul_le_mul_of_nonneg_left hu1 (sq_nonneg u)]
  nlinarith only [mul_le_mul_of_nonneg_right h4 hw,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu1 (sq_nonneg u)) hw,
    mul_nonneg hw (sq_nonneg u)]

end Borcea
