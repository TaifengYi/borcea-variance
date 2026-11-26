import Borcea.LargeDegree
import Mathlib.Analysis.Polynomial.Fourier

/-! Coefficient estimates in the error term of the ordinary-root separation
test. The mean of the centered reciprocal displacements is zero. -/

namespace Borcea
open Polynomial

/-- Generating polynomial of the elementary symmetric functions. -/
noncomputable def symmetricProduct {ι : Type*} (s : Finset ι) (δ : ι → ℂ) : Polynomial ℂ :=
  ∏ i ∈ s, (1 + C (δ i)*X)

theorem symmetricProduct_first_coefficients {ι : Type*} (s : Finset ι) (δ : ι → ℂ) :
    (symmetricProduct s δ).coeff 0 = 1 ∧
    (symmetricProduct s δ).coeff 1 = ∑ i ∈ s, δ i ∧
    2*(symmetricProduct s δ).coeff 2 = (∑ i ∈ s, δ i)^2 - ∑ i ∈ s, δ i^2 ∧
    6*(symmetricProduct s δ).coeff 3 = (∑ i ∈ s, δ i)^3 -
      3*(∑ i ∈ s, δ i)*(∑ i ∈ s, δ i^2) + 2*(∑ i ∈ s, δ i^3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symmetricProduct,coeff_one]
  | insert i s hi ih =>
    let P := symmetricProduct s δ
    obtain ⟨e₀,e₁,e₂,e₃⟩ := ih
    have fins : symmetricProduct (insert i s) δ = P + (P * C (δ i))*X := by
      simp only [symmetricProduct, Finset.prod_insert hi, P]; ring
    simp only [fins, coeff_add, coeff_mul_X_zero, coeff_mul_X, coeff_mul_C, add_zero,
      Finset.sum_insert hi]
    dsimp only [P]
    refine ⟨e₀, ?_, ?_, ?_⟩
    · rw [e₀, e₁]; ring
    · rw [e₁]; linear_combination e₂
    · linear_combination e₃ + 3*(δ i)*e₂

/-- The k=2 and k=3 estimates used by the table. Here V is the sum of the
squared centered displacements, equal to m times their mean variance. -/
theorem low_centered_coefficients {m : ℕ} (δ : Fin m → ℂ) (hmean : ∑ j, δ j=0)
    {D : ℝ} (hD : ∀ j, ‖δ j‖ ≤ D) :
    2*‖(symmetricProduct Finset.univ δ).coeff 2‖ ≤ ∑ j, ‖δ j‖^2 ∧
    3*‖(symmetricProduct Finset.univ δ).coeff 3‖ ≤ D*(∑ j, ‖δ j‖^2) := by
  obtain ⟨_,_,h₂,h₃⟩ := symmetricProduct_first_coefficients Finset.univ δ
  rw [hmean] at h₂ h₃
  norm_num at h₂ h₃
  have h₂' := congrArg (fun x : ℂ => ‖x‖) h₂
  have h₃' := congrArg (fun x : ℂ => ‖x‖) h₃
  norm_num [norm_mul] at h₂' h₃'
  have h₂s := norm_sum_le Finset.univ (fun j => δ j^2)
  have h₃s := norm_sum_le Finset.univ (fun j => δ j^3)
  simp only [norm_pow] at h₂s h₃s
  have hDs : (∑ j, ‖δ j‖^3) ≤ D*(∑ j, ‖δ j‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (hD j) (sq_nonneg (‖δ j‖))
  exact ⟨by linarith, by linarith⟩

/-- Parseval bounds any coefficient by the maximum modulus on a test circle.
Squaring gives the form used before the optimal radius is substituted. -/
private theorem circle_coefficient_bound (P : Polynomial ℂ) (k : ℕ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (h : ∀ z : ℂ, ‖z‖=R → ‖P.eval z‖^2 ≤ C) :
    ‖P.coeff k‖^2 * R^(2*k) ≤ C := by
  let Q := P.comp (Polynomial.C (R:ℂ)*X)
  have he : ‖Q.coeff k‖^2 = ‖P.coeff k‖^2 * R^(2*k) := by
    simp only [Q,comp_C_mul_X_coeff,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hR,mul_pow,← pow_mul]
    rw [Nat.mul_comm]
  rw [← he]
  by_cases hk : k ∈ Q.support
  · calc
      _ ≤ ∑ j ∈ Q.support, ‖Q.coeff j‖^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) hk
      _ = _ := Q.sum_sq_norm_coeff_eq_circleAverage
      _ ≤ C := by
        apply Real.circleAverage_mono_on_of_le_circle (Q.continuous.norm.pow 2).continuousOn.circleIntegrable'
        intro w hw
        have hw' : ‖w‖=1 := by simpa using hw
        simp only [Q,eval_comp,eval_mul,eval_C,eval_X]
        apply h
        simp [hw',abs_of_nonneg hR]
  · simpa [(notMem_support_iff.mp hk)] using hC

/-- Uniform Cauchy bound for every centered elementary symmetric coefficient.
The inequality holds for every test radius, including zero. -/
theorem centered_coefficient_at_radius {m : ℕ} (hm : 0 < m) (δ : Fin m → ℂ)
    (hmean : ∑ i, δ i=0) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) :
    ‖(symmetricProduct Finset.univ δ).coeff k‖^2 * R^(2*k) ≤
      (1 + R^2*((∑ i, ‖δ i‖^2)/(m:ℝ)))^m := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  apply circle_coefficient_bound _ _ (by positivity) hR
  intro z hz
  simp only [symmetricProduct,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X,
    norm_prod, ← Finset.prod_pow]
  have one_sq (i : Fin m) : ‖1+δ i*z‖^2 = 1 + 2*(δ i*z).re + R^2*‖δ i‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add]
    simp [Complex.normSq_eq_norm_sq, hz]
    ring
  apply (prod_le_mean_pow Finset.univ (fun i => ‖1+δ i*z‖^2) (by simpa using hm)
    (fun i _ => sq_nonneg _)).trans_eq
  simp only [Fintype.card_fin,Finset.card_univ,one_sq,Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul,mul_one,← Finset.mul_sum,← Complex.re_sum,← Finset.sum_mul,hmean,
    zero_mul,Complex.zero_re,mul_zero,add_zero]
  congr 1
  field_simp

/-- The optimized squared coefficient bound when the variance and m−k are
positive. The integer-power form avoids any numerical choice of test radius. -/
theorem centered_coefficient_optimized {m k : ℕ} (hk : k < m) (δ : Fin m → ℂ)
    (hmean : ∑ i, δ i=0) {v : ℝ} (hv : 0 < v)
    (hvar : (∑ i, ‖δ i‖^2)/(m:ℝ) = v) :
    ‖(symmetricProduct Finset.univ δ).coeff k‖^2 * (k:ℝ)^k * ((m-k:ℕ):ℝ)^(m-k) ≤
      (m:ℝ)^m * v^k := by
  let d : ℝ := (m-k:ℕ)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Nat.sub_pos_of_lt hk
  have hdk : d+(k:ℝ)=m := by dsimp [d]; exact_mod_cast Nat.sub_add_cancel hk.le
  let R := Real.sqrt ((k:ℝ)/(d*v))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = (k:ℝ)/(d*v) := Real.sq_sqrt (by positivity)
  have hc := centered_coefficient_at_radius (by omega) δ hmean hR k
  rw [pow_mul,hR2,hvar] at hc
  have hbase : 1+(k:ℝ)/(d*v)*v = (m:ℝ)/d := by
    field_simp
    exact hdk
  rw [hbase,div_pow,div_pow, mul_pow,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)] at hc
  have hpd : d^m=d^(m-k)*d^k := by rw [← pow_add,Nat.sub_add_cancel hk.le]
  rw [hpd] at hc
  apply le_of_mul_le_mul_right (a := d^k) _ (by positivity)
  convert hc using 1 <;> ring

/-- The highest coefficient is the product of all centered displacements. -/
theorem centered_coefficient_top {m : ℕ} (hm : 0 < m) (δ : Fin m → ℂ) :
    ‖(symmetricProduct Finset.univ δ).coeff m‖^2 ≤ ((∑ i, ‖δ i‖^2)/(m:ℝ))^m := by
  have hdeg (i : Fin m) : (1+C (δ i)*X).natDegree ≤ 1 := by compute_degree
  have he := coeff_prod_of_natDegree_le Finset.univ (fun i => 1+C (δ i)*X) 1 (fun i _ => hdeg i)
  simp only [Finset.card_univ,Fintype.card_fin,mul_one,coeff_add,coeff_one,coeff_C_mul_X] at he
  norm_num at he
  rw [symmetricProduct,he, norm_prod, ← Finset.prod_pow]
  simpa using prod_le_mean_pow Finset.univ (fun i => ‖δ i‖^2) (by simpa using hm)
    (fun i _ => sq_nonneg _)

/-- The complete optimized bound, including zero variance and the leading
coefficient. Both cleared factors are natural powers, so the convention 0^0=1
is automatic when k=m. -/
theorem centered_coefficient_bound {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (δ : Fin m → ℂ)
    (hmean : ∑ i, δ i=0) :
    ‖(symmetricProduct Finset.univ δ).coeff k‖^2 * (k:ℝ)^k * ((m-k:ℕ):ℝ)^(m-k) ≤
      (m:ℝ)^m * ((∑ i, ‖δ i‖^2)/(m:ℝ))^k := by
  rcases eq_or_lt_of_le hk with rfl | hl
  · simp only [Nat.sub_self,pow_zero,mul_one]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (centered_coefficient_top hm δ)
      (show 0 ≤ (k:ℝ)^k by positivity)
  let v := (∑ i, ‖δ i‖^2)/(m:ℝ)
  rcases eq_or_lt_of_le (show 0 ≤ v by dsimp [v]; positivity) with hv | hv
  · have hsum : ∑ i, ‖δ i‖^2 = 0 := by
      exact (div_eq_zero_iff.mp hv.symm).resolve_right (by exact_mod_cast hm.ne')
    have hzero (i : Fin m) : δ i=0 := by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖δ j‖)).mp
        hsum i (Finset.mem_univ _)
      simpa using hi
    by_cases h : k=0
    · simp [h,hzero,symmetricProduct]
    · simp [hzero,symmetricProduct,coeff_one,h]
  · exact centered_coefficient_optimized hl δ hmean hv rfl

end Borcea
