import Borcea.DirectPrimitive
import BorceaVariance.Integral.IntegralPolynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exact integration of the quadratic majorant in the direct test.
For an integer exponent, the rational recurrence takes one step per degree.
It replaces the time subdivisions by an identity for the complete interval. -/

namespace Borcea
open MeasureTheory

def quadraticIntegral (A B : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
    ((2*A+B)*(1+B+A)^(k+1)-B-(k+1:ℕ)*(B^2-4*A)*quadraticIntegral A B k) /
      (2*A*(2*(k+1:ℕ)+1))

def weightedQuadraticIntegral (A B : ℚ) (k : ℕ) : ℚ :=
  (((1+B+A)^(k+1)-1)/(k+1:ℕ)-B*quadraticIntegral A B k)/(2*A)

private lemma quadratic_deriv (A B t : ℝ) :
    HasDerivAt (fun x : ℝ => 1+B*x+A*x^2) (2*A*t+B) t := by
  convert (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).const_mul B)).add
    ((hasDerivAt_pow 2 t).const_mul A)) using 1 <;> first | rfl | (simp; ring)

theorem quadraticIntegral_eq (A B : ℚ) (hA : A ≠ 0) (k : ℕ) :
    (∫ t in (0:ℝ)..1, (1+(B:ℝ)*t+(A:ℝ)*t^2)^k) = (quadraticIntegral A B k : ℝ) := by
  let P := fun t : ℝ => 1+(B:ℝ)*t+(A:ℝ)*t^2
  have hc : Continuous P := by dsimp [P]; fun_prop
  have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  change (∫ t in (0:ℝ)..1, (P t)^k) = _
  induction k with
  | zero => simp [quadraticIntegral]
  | succ k ih =>
    let L : ℝ := 2*(A:ℝ)*(2*((k:ℝ)+1)+1)
    let D : ℝ := ((k:ℝ)+1)*((B:ℝ)^2-4*A)
    have der (t : ℝ) : HasDerivAt (fun x : ℝ => (2*(A:ℝ)*x+B)*(P x)^(k+1))
        (L*(P t)^(k+1)+D*(P t)^k) t := by
      have dp : HasDerivAt P (2*(A:ℝ)*t+B) t := quadratic_deriv _ _ _
      have dl := ((hasDerivAt_id t).const_mul (2*(A:ℝ))).add_const (B:ℝ)
      convert dl.mul (dp.pow (k+1)) using 1 <;> first | rfl | (
        simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,id_eq,mul_one,pow_succ (P t) k]
        dsimp [L,D,P]
        ring)
    have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun t _ => der t) ((by fun_prop : Continuous (fun t : ℝ => L*(P t)^(k+1)+D*(P t)^k)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun t : ℝ => L*(P t)^(k+1))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => D*(P t)^k)).intervalIntegrable _ _)] at FTC
    simp only [intervalIntegral.integral_const_mul,ih] at FTC
    simp only [show P 0 = 1 by simp [P],show P 1 = 1+(B:ℝ)+A by simp [P],
      mul_zero,mul_one,one_pow,zero_add] at FTC
    simp only [quadraticIntegral,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,
      Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,Nat.cast_add,Nat.cast_one]
    change (∫ t in (0:ℝ)..1, (P t)^(k+1)) = _ / L
    apply (eq_div_iff (show L ≠ 0 by dsimp [L]; exact mul_ne_zero (mul_ne_zero (by norm_num) hAr) (by positivity))).2
    dsimp only [L,D] at FTC ⊢
    linarith only [FTC]

theorem weightedQuadraticIntegral_eq (A B : ℚ) (hA : A ≠ 0) (k : ℕ) :
    (∫ t in (0:ℝ)..1, t*(1+(B:ℝ)*t+(A:ℝ)*t^2)^k) =
      (weightedQuadraticIntegral A B k : ℝ) := by
  let P := fun t : ℝ => 1+(B:ℝ)*t+(A:ℝ)*t^2
  have hc : Continuous P := by dsimp [P]; fun_prop
  have der (t : ℝ) : HasDerivAt (fun x : ℝ => (P x)^(k+1))
      ((((k:ℝ)+1)*2*A)*(t*(P t)^k)+(((k:ℝ)+1)*B)*(P t)^k) t := by
    have dp : HasDerivAt P (2*(A:ℝ)*t+B) t := quadratic_deriv _ _ _
    convert dp.pow (k+1) using 1 <;> (try rfl) <;>
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] <;> ring
  have FTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => der t) ((by fun_prop : Continuous (fun t : ℝ =>
      (((k:ℝ)+1)*2*A)*(t*(P t)^k)+(((k:ℝ)+1)*B)*(P t)^k)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun t : ℝ => (((k:ℝ)+1)*2*A)*(t*(P t)^k))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => (((k:ℝ)+1)*B)*(P t)^k)).intervalIntegrable _ _)] at FTC
  simp only [intervalIntegral.integral_const_mul] at FTC
  have hj : (∫ t in (0:ℝ)..1, (P t)^k) = _ := quadraticIntegral_eq A B hA k
  rw [hj] at FTC
  simp only [show P 0 = 1 by simp [P],show P 1 = 1+(B:ℝ)+A by simp [P],one_pow] at FTC
  simp only [weightedQuadraticIntegral,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,Nat.cast_add,Nat.cast_one]
  have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  change (∫ t in (0:ℝ)..1, t*(P t)^k) = _
  generalize (∫ t in (0:ℝ)..1, t*(P t)^k) = I at FTC ⊢
  field_simp [hAr,(by positivity : (k:ℝ)+1 ≠ 0)]
  linarith only [FTC]

/-- Exact linear limiting case of the quadratic time bound. -/
def weightedLinearIntegral (B : ℚ) (k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (k+1), ((1+j).choose 1:ℚ)*(1+B)^j) /
    ((1+k+1:ℕ)*((1+k).choose 1:ℚ))

theorem weightedLinearIntegral_eq (B : ℚ) (k : ℕ) :
    (∫ t in (0:ℝ)..1, t*(1+(B:ℝ)*t)^k) = (weightedLinearIntegral B k:ℝ) := by
  have h := BorceaVariance.integral_polynomial_identity 1 k (1+(B:ℝ))
  have he (t : ℝ) : 1-t+(1+(B:ℝ))*t = 1+(B:ℝ)*t := by ring
  simp only [he,pow_one] at h
  simpa only [weightedLinearIntegral,BorceaVariance.integralPolynomial,BorceaVariance.integralPowerSum,
    Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Rat.cast_pow] using h

def weightedBetaIntegral (A B : ℚ) (k : ℕ) : ℚ :=
  if A = 0 then weightedLinearIntegral B k else weightedQuadraticIntegral A B k

theorem weightedBetaIntegral_eq (A B : ℚ) (k : ℕ) :
    (∫ t in (0:ℝ)..1, t*(1+(B:ℝ)*t+(A:ℝ)*t^2)^k) =
      (weightedBetaIntegral A B k:ℝ) := by
  by_cases h : A = 0
  · subst A
    simpa [weightedBetaIntegral] using weightedLinearIntegral_eq B k
  · simpa [weightedBetaIntegral,h] using weightedQuadraticIntegral_eq A B h k

end Borcea
