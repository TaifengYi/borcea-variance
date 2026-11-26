import Borcea.BetaWeights
import Borcea.CenteredCoefficients
import Borcea.Separation

/-! Exact error expansion and modulus bound in the Rouché separation test. -/

namespace Borcea
open Polynomial

private theorem split_product {m : ℕ} (δ : Fin m → ℂ) {a : ℂ} (ha : a≠0) (b : ℂ) :
    ∏ j, (a+δ j*b) = ∑ k ∈ Finset.range (m+1),
      (symmetricProduct Finset.univ δ).coeff k * b^k * a^(m-k) := by
  let P := symmetricProduct Finset.univ δ
  have hdeg : P.natDegree ≤ m := by
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun i _ => by compute_degree
      _ = _ := by simp
  have hf (j : Fin m) : a+δ j*b = a*(1+δ j*(b/a)) := by field_simp
  calc
    _ = a^m * P.eval (b/a) := by simp [P,symmetricProduct,eval_prod,hf,Finset.prod_mul_distrib]
    _ = _ := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [div_pow]
      conv_lhs => rw [show a^m=a^(m-k)*a^k by rw [← pow_add,Nat.sub_add_cancel hk']]
      field_simp
      ring

/-- Complex coefficient multiplying the centered k-th elementary symmetric
function, before division by m+1. -/
private noncomputable def betaRow (m k : ℕ) (b : ℂ) : ℂ :=
  (∑ l ∈ Finset.range (m-k+1), ((k+l).choose l:ℂ)*b^l)/(m.choose k:ℂ)

private theorem betaRow_integral {m k : ℕ} (hk : k ≤ m) (b : ℂ) :
    ((m+1:ℕ):ℂ)*(∫ t : ℝ in (0:ℝ)..1, (t:ℂ)^k*(1-(t:ℂ)+t*b)^(m-k)) =
      betaRow m k b := by
  have hw := primitive_beta_weights k (m-k) b
  rw [show k+(m-k)=m by omega] at hw
  have hpos : (m.choose k:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  unfold betaRow
  apply (eq_div_iff hpos).2
  convert hw using 1; ring

private theorem betaRow_modulus (m k : ℕ) (b : ℂ) :
    ‖betaRow m k b‖ ≤
      (∑ l ∈ Finset.range (m-k+1), ((k+l).choose l:ℝ)*‖b‖^l)/(m.choose k:ℝ) := by
  rw [betaRow, norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simpa only [norm_mul, Complex.norm_natCast, norm_pow] using
    norm_sum_le (Finset.range (m-k+1)) (fun l => ((k+l).choose l:ℂ)*b^l)

/-- The complete boundary error estimate in `rouche.hpp`. The zero first
centered coefficient removes the linear term exactly. -/
theorem primitive_error_bound {m : ℕ} (δ : Fin m → ℂ) (hm : ∑ j, δ j=0)
    (μ Y : ℂ) (hr : ‖μ*Y‖ < 1) :
    ((m+1:ℕ):ℝ) * ‖(∫ t : ℝ in (0:ℝ)..1, ∏ j, (1-(μ+δ j)*Y*t)) -
      (equalMeanPrimitive (m+1) μ).eval Y‖ ≤
      ∑ k ∈ (Finset.range (m+1)).filter (2 ≤ ·),
        ‖(symmetricProduct Finset.univ δ).coeff k‖ * ‖Y‖^k *
        ((∑ l ∈ Finset.range (m-k+1), ((k+l).choose l:ℝ)*‖1-μ*Y‖^l)/(m.choose k:ℝ)) := by
  let E (k : ℕ) := (symmetricProduct Finset.univ δ).coeff k
  let b := 1-μ*Y
  let T := (Finset.range (m+1)).filter (2 ≤ ·)
  obtain ⟨he₀,he₁,_,_⟩ := symmetricProduct_first_coefficients Finset.univ δ
  have hzero : E 0 = 1 := he₀
  have hone : E 1 = 0 := he₁.trans hm
  let row (k : ℕ) (t : ℝ) := (E k * (-Y)^k)*((t:ℂ)^k*(1-(t:ℂ)+t*b)^(m-k))
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      (∏ j, (1-(μ+δ j)*Y*t)) - (1-(μ*Y)*t)^m = ∑ k ∈ T, row k t := by
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := by simpa using ht
    have small : ‖(μ*Y)*(t:ℂ)‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) ht'.2).trans_lt hr
    have hn : (1-(μ*Y)*t:ℂ) ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h, norm_one] at small
      exact lt_irrefl _ small
    have hsplit := split_product δ hn ((-Y)*t)
    have heq (j : Fin m) : 1-(μ+δ j)*Y*t = 1-μ*Y*t + δ j*((-Y)*t) := by ring
    simp_rw [heq]
    rw [hsplit]
    have hrow (k : ℕ) : E k*((-Y)*t)^k*(1-μ*Y*t)^(m-k) = row k t := by
      dsimp [row,b]; rw [mul_pow,show (1-(t:ℂ)+t*(1-μ*Y))=1-μ*Y*t by ring]; ring
    change (∑ k ∈ Finset.range (m+1), E k*((-Y)*t)^k*(1-μ*Y*t)^(m-k)) - _ = _
    simp_rw [hrow]
    have hrest : ∑ k ∈ (Finset.range (m+1)).filter (fun k => ¬2 ≤ k), row k t =
        (1-μ*Y*t)^m := by
      rw [Finset.sum_eq_single 0]
      · simp [row,hzero,b,show (1-(t:ℂ)+t*(1-μ*Y))=1-μ*Y*t by ring]
      · intro k hk hne
        have hlt := (Finset.mem_filter.mp hk).2
        have : k=1 := by omega
        simp [this,row,hone]
      · simp
    have HS := Finset.sum_filter_add_sum_filter_not (Finset.range (m+1)) (fun k => 2 ≤ k) (fun k => row k t)
    rw [hrest] at HS
    change _ = ∑ k ∈ (Finset.range (m+1)).filter (2 ≤ ·), row k t
    rw [← HS]; ring
  have hA : Continuous (fun t : ℝ => ∏ j, (1-(μ+δ j)*Y*t)) := by fun_prop
  have hB : Continuous (fun t : ℝ => (1-(μ*Y)*t)^m) := by fun_prop
  have hrow (k : ℕ) : Continuous (row k) := by dsimp [row]; fun_prop
  have hi := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hp
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun k _ => (hrow k).intervalIntegrable _ _)] at hi
  rw [equalMeanPrimitive_integral (Nat.succ_ne_zero m), Nat.succ_sub_one,hi]
  have hw (k) (hk : k ∈ T) :
      ((m+1:ℕ):ℂ)*(∫ t : ℝ in (0:ℝ)..1, row k t) = (E k*(-Y)^k)*betaRow m k b := by
    dsimp [row]
    rw [intervalIntegral.integral_const_mul, mul_left_comm]
    rw [betaRow_integral (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)]
  have hnm : ((m+1:ℕ):ℝ) = ‖((m+1:ℕ):ℂ)‖ := (Complex.norm_natCast _).symm
  rw [hnm,← norm_mul,Finset.mul_sum,Finset.sum_congr rfl hw]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul,norm_mul,norm_pow,norm_neg]
  exact mul_le_mul_of_nonneg_left (betaRow_modulus _ _ _) (by positivity)

end Borcea
