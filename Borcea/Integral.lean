import Borcea.Analytic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-! Marked polynomial integration, in the notation of the section
“Moment and product estimates” of the supplied variance manuscript. -/

open Polynomial
open scoped Interval

namespace Borcea

/-- Integrating the derivative of a complex polynomial along an affine segment. -/
private theorem integrate_segment (P : Polynomial ℂ) (a d : ℂ) :
    (∫ t : ℝ in 0..1, d * P.derivative.eval (a + d * t)) =
      P.eval (a + d) - P.eval a := by
  let Q := P.comp (C a + C d * X)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => Q.eval (t : ℂ))
    (f' := fun t : ℝ => Q.derivative.eval (t : ℂ))
    (fun t _ => (Q.hasDerivAt (t : ℂ)).comp_ofReal)
    ((Q.derivative.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _)
  simpa [Q, derivative_comp, derivative_C_mul, eval_comp] using h

/-- The first marked integral identity, for a segment from the mark to an arbitrary
center. Setting the center to zero gives equation (i1) after cancellation of the
nonzero marked factor and the leading coefficient of the derivative. -/
theorem marked_integral_identity {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hsimple : (rootPoly z).derivative.eval (z i) ≠ 0) :
    ((c - z i) * (rootPoly z).derivative.eval (z i)) *
      (∫ t : ℝ in 0..1, ((rootPoly z).derivative.roots.map
        (fun w => 1 + (z i - w)⁻¹ * ((c - z i) * t))).prod) =
      (rootPoly z).eval c := by
  have ha : (rootPoly z).eval (z i) = 0 := by
    classical
    simp only [rootPoly, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have h := integrate_segment (rootPoly z) (z i) (c - z i)
  rw [show z i + (c - z i) = c by ring, ha, sub_zero] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have he := congrArg (eval ((c - z i) * t))
    (shifted_poly_eq_reciprocal_product (rootPoly z).derivative (z i) hsimple)
  simp only [eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_multiset_prod, Multiset.map_map,
    Function.comp_def, eval_one] at he
  rw [add_comm] at he
  dsimp only
  rw [he]
  ring

/-- The second marked integral identity, including the exact quadratic remainder.
Apply it with `q j` the reciprocal displacement of a critical root. -/
theorem marked_integral_remainder {m : ℕ} (q : Fin m → ℂ) (a : ℂ) :
    1 = (∏ j, (1 - a * q j)) +
      (a * ∑ j, q j) * (∫ t : ℝ in 0..1, ∏ j, (1 - a * q j * t)) +
      a ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * ∑ j, q j ^ 2 *
        ∏ k ∈ Finset.univ.erase j, (1 - a * q k * t)) := by
  classical
  let f (j : Fin m) : Polynomial ℂ := 1 - C (a * q j) * X
  let P : Polynomial ℂ := ∏ j, f j
  let V (t : ℝ) := ∏ j, (1 - a * q j * (t : ℂ))
  let W (t : ℝ) := (t : ℂ) * ∑ j, q j ^ 2 * ∏ k ∈ Finset.univ.erase j, (1 - a * q k * t)
  have hV : Continuous (fun t : ℝ => (a * ∑ j, q j) * V t) := by unfold V; fun_prop
  have hW : Continuous (fun t : ℝ => a ^ 2 * W t) := by unfold W; fun_prop
  have hd (t : ℝ) : -(P.derivative.eval (t : ℂ)) = (a * ∑ j, q j) * V t + a ^ 2 * W t := by
    simp only [P, derivative_prod_finset, f, eval_finsetSum, eval_mul, eval_prod, eval_sub,
      eval_one, eval_C, eval_X, map_sub, derivative_one, derivative_C_mul_X, zero_sub,
      eval_neg, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [W, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold V
    rw [← Finset.mul_prod_erase Finset.univ (fun k => 1 - a * q k * (t : ℂ)) hj]
    ring
  have h := integrate_segment P 0 1
  simp only [P, f, zero_add, one_mul, eval_prod, eval_sub, eval_one, eval_mul,
    eval_C, eval_X, mul_one, mul_zero, sub_zero, Finset.prod_const_one] at h
  have h' : (∫ t : ℝ in 0..1, -(P.derivative.eval (t : ℂ))) = 1 - ∏ j, (1 - a * q j) := by
    rw [intervalIntegral.integral_neg, ← neg_sub]
    exact congrArg Neg.neg h
  simp_rw [hd] at h'
  rw [intervalIntegral.integral_add (hV.intervalIntegrable _ _) (hW.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h'
  change 1 = _ + (a * ∑ j, q j) * (∫ t : ℝ in 0..1, V t) + a ^ 2 * (∫ t : ℝ in 0..1, W t)
  linear_combination -h'

end Borcea
