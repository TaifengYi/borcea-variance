import Borcea.EndpointSignedCubic
import Borcea.EndpointShiftedPrimitive

namespace Borcea
open BorceaVariance MeasureTheory

private theorem signed_denominator {q : ℂ} (hq : ‖q‖≤1) {u : ℝ}
    (hu : 0≤u) : 1-u ≤ ‖1-(u:ℂ)*q‖ := by
  have hn : ‖(u:ℂ)*q‖≤u := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    exact mul_le_of_le_one_right hu hq
  have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q)
  exact (sub_le_sub_left hn 1).trans (by simpa only [norm_one] using h)

/-- The retained signed coefficient in the origin remainder, with both
second and third complex moments taken before their norms. -/
theorem endpoint_signed_resolvent {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    ‖∑j,(q j)^2/(1-(u:ℂ)*q j)‖ ≤
      ‖∑j,(q j)^2‖+u*‖∑j,(q j)^3‖+(u^2/(1-u))*(∑j,‖q j‖^2) := by
  have hd j : 0<‖1-(u:ℂ)*q j‖ := (sub_pos.mpr hu1).trans_le (signed_denominator (hq j) hu)
  have eq j : (q j)^2/(1-(u:ℂ)*q j) = (q j)^2+(u:ℂ)*(q j)^3+
      ((u:ℂ)^2)*((q j)^4/(1-(u:ℂ)*q j)) := by
    have he := mul_inv_cancel₀ (norm_pos_iff.mp (hd j))
    simp only [div_eq_mul_inv]
    linear_combination (q j)^2*(1+(u:ℂ)*q j)*he
  have hpt j : ‖(q j)^4/(1-(u:ℂ)*q j)‖ ≤ (1-u)⁻¹*‖q j‖^2 := by
    rw [norm_div,norm_pow,div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (sub_pos.mpr hu1) (signed_denominator (hq j) hu))
      (pow_le_pow_of_le_one (norm_nonneg _) (hq j) (by decide)) (by positivity) (by positivity)
  have hsum := (norm_sum_le (s:=Finset.univ) (fun j => (q j)^4/(1-(u:ℂ)*q j))).trans
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpt j))
  rw [←Finset.mul_sum] at hsum
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu]
  have hh := mul_le_mul_of_nonneg_left hsum (sq_nonneg u)
  rw [div_eq_mul_inv]
  nlinarith only [hh]

/-- Factoring the product leaves the entire signed coefficient inside its
norm; this is the pointwise comparison in the moderate-mark quadrature. -/
theorem endpoint_signed_errorSum {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a t : ℝ} (ha : 0≤a) (ha1 : a<1) (ht : 0≤t) (ht1 : t≤1) :
    ‖QuadraticTangZhang.originErrorSum q a t‖ ≤ ‖originProduct q a t‖*
      (‖∑j,(q j)^2‖+a*t*‖∑j,(q j)^3‖+((a*t)^2/(1-a*t))*(∑j,‖q j‖^2)) := by
  let u := a*t
  have hu : 0≤u := mul_nonneg ha ht
  have hu1 : u<1 := (mul_le_of_le_one_right ha ht1).trans_lt ha1
  have hn j : (1-(u:ℂ)*q j) ≠0 :=
    norm_pos_iff.mp ((sub_pos.mpr hu1).trans_le (signed_denominator (hq j) hu))
  have hh : QuadraticTangZhang.originErrorSum q a t = originProduct q a t *
      (∑j,(q j)^2/(1-(u:ℂ)*q j)) := by
    unfold QuadraticTangZhang.originErrorSum originProduct QuadraticTangZhang.originProduct
    have hc : (a:ℂ)*(t:ℂ)=(u:ℂ) := by simp [u]
    simp_rw [hc]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp only [div_eq_mul_inv]
    have he := mul_inv_cancel₀ (hn j)
    linear_combination -(q j)^2*(∏k ∈ Finset.univ.erase j, (1-(u:ℂ)*q k))*he
  rw [hh,norm_mul]
  exact mul_le_mul_of_nonneg_left (endpoint_signed_resolvent q hq hu hu1) (norm_nonneg _)

/-- Any interval majorant for the retained signed integrand bounds the
remainder appearing in the exact differential identity. -/
theorem endpoint_signed_remainder {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a : ℝ} (ha : 0≤a) (ha1 : a<1) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (h : ∀ t∈Set.Ioc (0:ℝ) 1, t*‖originProduct q a t‖*
      (‖∑j,(q j)^2‖+a*t*‖∑j,(q j)^3‖+((a*t)^2/(1-a*t))*(∑j,‖q j‖^2))≤f t) :
    ‖originRemainder q a‖ ≤ a^2*(∫ t in (0:ℝ)..1,f t) := by
  unfold originRemainder QuadraticTangZhang.originRemainder
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ hf
  apply Filter.Eventually.of_forall
  intro t ht
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
    (endpoint_signed_errorSum q hq ha ha1 ht.1.le ht.2) ht.1.le).trans
    (by simpa only [mul_assoc] using h t ht)

end Borcea
