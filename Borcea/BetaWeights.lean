import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! Exact beta-integral weights of the centered primitive comparison. -/

namespace Borcea

private theorem beta_monomial (k d : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, (t:ℂ)^k*(1-(t:ℂ))^d) =
      ((d.factorial:ℂ)*k.factorial)/(k+d+1).factorial := by
  have hb := Complex.betaIntegral_eval_nat_add_one_right (u := (k:ℂ)+1) (by simp; positivity) d
  simp only [Complex.betaIntegral, add_sub_cancel_right, Complex.cpow_natCast] at hb
  rw [hb]
  have hprod : (∏ j ∈ Finset.range (d+1), ((k:ℂ)+1+j)) = ((k+1).ascFactorial (d+1):ℂ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  rw [hprod]
  have h := Nat.factorial_mul_ascFactorial k (d+1)
  have he : (k.factorial:ℂ)*((k+1).ascFactorial (d+1):ℂ)=(k+d+1).factorial := by
    exact_mod_cast h.trans (by rw [Nat.add_assoc])
  rw [← he]
  have hf : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

private theorem choose_factorials (a b : ℕ) :
    ((a+b).choose a : ℂ) = (a+b).factorial/((a.factorial:ℂ)*b.factorial) := by
  have hn : (a.factorial:ℂ)*b.factorial ≠ 0 :=
    mul_ne_zero (by exact_mod_cast a.factorial_ne_zero) (by exact_mod_cast b.factorial_ne_zero)
  apply (eq_div_iff hn).2
  norm_cast
  simpa only [Nat.add_sub_cancel_left, Nat.mul_assoc] using
    Nat.choose_mul_factorial_mul_factorial (n := a+b) (k := a) (by omega)

/-- Integrating the Taylor term of order k in the mean displacement produces
the exact binomial weights used by the Rouché table. -/
theorem primitive_beta_weights (k d : ℕ) (b : ℂ) :
    (((k+d+1:ℕ):ℂ)*((k+d).choose k:ℂ)) *
      (∫ t : ℝ in (0:ℝ)..1, (t:ℂ)^k*(1-(t:ℂ)+t*b)^d) =
      ∑ l ∈ Finset.range (d+1), ((k+l).choose l:ℂ)*b^l := by
  let A (l : ℕ) := ((d.choose l:ℂ)*b^l)
  have expan (t : ℝ) : (t:ℂ)^k*(1-(t:ℂ)+t*b)^d =
      ∑ l ∈ Finset.range (d+1), A l * ((t:ℂ)^(k+l)*(1-(t:ℂ))^(d-l)) := by
    rw [add_comm (1-(t:ℂ)), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [A,mul_pow,pow_add]
    ring
  simp_rw [expan]
  rw [intervalIntegral.integral_finsetSum (fun l hl => (show Continuous (fun t : ℝ =>
    A l * ((t:ℂ)^(k+l)*(1-(t:ℂ))^(d-l))) by fun_prop).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, beta_monomial]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hld : l ≤ d := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hl
  have he : k+l+(d-l)+1=k+d+1 := by omega
  rw [he, Nat.factorial_succ (k+d)]
  dsimp [A]
  rw [choose_factorials k d,
    show (d.choose l:ℂ) = d.factorial/((l.factorial:ℂ)*(d-l).factorial) by
      simpa only [show l+(d-l)=d by omega] using choose_factorials l (d-l),
    show ((k+l).choose l:ℂ) = (k+l).factorial/((l.factorial:ℂ)*k.factorial) by
      simpa only [Nat.add_comm l k] using choose_factorials l k]
  push_cast
  have hfac (i : ℕ) : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hden : (k:ℂ)+d+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k+d))
  field_simp [hfac, hden]

end Borcea
