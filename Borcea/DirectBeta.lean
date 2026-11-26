import Borcea.ExactQuadrature

namespace Borcea
open BorceaVariance MeasureTheory

/-- Cauchy–Schwarz and Maclaurin give the square-root coefficient of the
quadratic majorant in the direct primitive test. -/
theorem direct_majorant_square {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (a t : ℝ) :
    (directMajorant q a t)^2 ≤ ((m:ℝ)*secondMoment q)*
      ((m:ℝ)*(beta a (mean q) (secondMoment q) t)^(m-1)) := by
  classical
  let f := fun j => (1:ℂ)-(a:ℂ)*(t:ℂ)*q j
  let d := fun j => ∏ k ∈ Finset.univ.erase j, ‖f k‖
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖q j‖^2) d
  have hfour (j : Fin m) : (‖q j‖^2)^2 ≤ ‖q j‖^2 := by
    have htwo : ‖q j‖^2 ≤ 1 := by nlinarith [hq j,norm_nonneg (q j)]
    simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left htwo (sq_nonneg ‖q j‖)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hfour j)
  rw [sum_sq_eq_card_mul_secondMoment hm q] at hs
  have hd := sum_deleted_prod_le_mean hm (fun j => ‖f j‖^2) (fun j => sq_nonneg _)
  have hsum : (∑ j, ‖f j‖^2) = (m:ℝ)*beta a (mean q) (secondMoment q) t := sum_beta hm q a t
  rw [hsum,mul_div_cancel_left₀ _ hp.ne'] at hd
  have hd' : (∑ j, (d j)^2) ≤ (m:ℝ)*(beta a (mean q) (secondMoment q) t)^(m-1) := by
    simpa only [d,Finset.prod_pow] using hd
  exact cs.trans (mul_le_mul hs hd' (Finset.sum_nonneg (fun j _ => sq_nonneg _))
    (mul_nonneg hp.le (QuadraticTangZhang.secondMoment_nonneg q)))

/-- For even polynomial degrees the quadratic bound integrates exactly as
a rational number, with no test mesh and no relaxation of its exponent. -/
theorem direct_exact_quadratic_remainder {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ)
    (hq : ∀ j, ‖q j‖ ≤ 1) (a : ℝ) (k : ℕ) (hdeg : m-1 = 2*k)
    (A B : ℚ) (hA : A ≠ 0) (hβ : ∀ t ∈ Set.Icc (0:ℝ) 1,
      beta a (mean q) (secondMoment q) t ≤ 1+(B:ℝ)*t+(A:ℝ)*t^2) :
    (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      (m:ℝ)*Real.sqrt (secondMoment q)*(weightedQuadraticIntegral A B k:ℝ) := by
  let P := fun t : ℝ => 1+(B:ℝ)*t+(A:ℝ)*t^2
  let s := secondMoment q
  have hs : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have point (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      directMajorant q a t ≤ ((m:ℝ)*Real.sqrt s)*(P t)^k := by
    have h := direct_majorant_square hm q hq a t
    have hpos := beta_nonneg hm q a t
    have hpow := pow_le_pow_left₀ hpos (hβ t ht) (m-1)
    have h' := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m)) (mul_nonneg (Nat.cast_nonneg m) hs)
    have hsq := h.trans h'
    rw [hdeg,Nat.mul_comm 2 k,pow_mul] at hsq
    have hn : 0 ≤ ((m:ℝ)*Real.sqrt s)*(P t)^k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg _)) (pow_nonneg (hpos.trans (hβ t ht)) _)
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hn
    rw [mul_pow,mul_pow,Real.sq_sqrt hs]
    convert hsq using 1 <;> first | rfl | ring
  have hI : (∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      ∫ t in (0:ℝ)..1, ((m:ℝ)*Real.sqrt s)*(t*(P t)^k) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by unfold directMajorant; fun_prop : Continuous _).intervalIntegrable _ _
    · exact (by dsimp [P]; fun_prop : Continuous _).intervalIntegrable _ _
    · intro t ht
      convert mul_le_mul_of_nonneg_left (point t ht) ht.1 using 1 <;> first | rfl | ring
  rw [intervalIntegral.integral_const_mul,show (∫ t in (0:ℝ)..1, t*(P t)^k) = _ from
    weightedQuadraticIntegral_eq A B hA k] at hI
  exact hI

end Borcea
