import Borcea.Integral
import Borcea.LargeDegree

/-! The upper bound on the normalized primitive used in the median-centered
exterior tests, including the comparison in `radius_six.tex`. -/

namespace Borcea

open Polynomial
open scoped Interval

/-- At any center with mean distance one, the unmarked distance product is
bounded by exp(1−a), where a is the marked distance to that center. -/
theorem unmarked_product_exterior {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (hc : (∑ j, dist (z j) c) = (n:ℝ)) :
    ∏ j ∈ Finset.univ.erase i, dist (z j) c ≤ Real.exp (1-dist (z i) c) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).erase i
  have hsn : s.card = n-1 := by simp [s]
  have hpos : 0 < s.card := by omega
  have hsr : (s.card:ℝ) = n-1 := by rw [hsn,Nat.cast_sub (by omega : 1≤n)]; simp
  have hposR : 0 < (s.card:ℝ) := by exact_mod_cast hpos
  have hs := (Finset.add_sum_erase Finset.univ (fun j => dist (z j) c) (Finset.mem_univ i)).trans hc
  change dist (z i) c + (∑ j ∈ s, dist (z j) c) = (n:ℝ) at hs
  let q := (∑ j ∈ s, dist (z j) c)/(s.card:ℝ)
  have hq : 0 ≤ q := div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hposR.le
  have he : (s.card:ℝ) * (q-1) = 1-dist (z i) c := by
    dsimp [q]
    rw [mul_sub, mul_div_cancel₀ _ hposR.ne', mul_one]
    linarith
  calc
    _ ≤ q^s.card := prod_le_mean_pow s _ hpos (fun _ _ => dist_nonneg)
    _ ≤ (Real.exp (q-1))^s.card := pow_le_pow_left₀ hq
      (by linarith [Real.add_one_le_exp (q-1)]) _
    _ = _ := by rw [← Real.exp_nat_mul, he]

/-- The exterior primitive estimate derives its small right side directly
from the ordinary root budget and the distances to all critical points. -/
theorem exterior_primitive_bound {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (ha : z i ≠ c) (hc : (∑ j, dist (z j) c) = (n:ℝ))
    (hcritical : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    (n:ℝ) * ‖∫ t : ℝ in 0..1, ((rootPoly z).derivative.roots.map
      (fun w => 1 + (z i-w)⁻¹ * ((c-z i)*t))).prod‖ ≤ Real.exp (1-dist (z i) c) := by
  classical
  let P := rootPoly z
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : (n:ℝ) ≤ ‖P.derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product]
    have h1 : 1 ≤ (P.derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
      exact hcritical w (Polynomial.isRoot_of_mem_roots hw)
    nlinarith only [mul_nonneg hnR.le (sub_nonneg.mpr h1)]
  have hsimple : P.derivative.eval (z i) ≠ 0 := norm_pos_iff.mp (hnR.trans_le hd)
  have hi := congrArg norm (marked_integral_identity z i c hsimple)
  simp only [norm_mul, rootPoly, eval_prod, eval_sub, eval_X, eval_C, norm_prod] at hi
  have hp := Finset.mul_prod_erase Finset.univ (fun j => ‖c-z j‖) (Finset.mem_univ i)
  rw [← hp] at hi
  change (‖c-z i‖ * ‖P.derivative.eval (z i)‖) * _ = _ at hi
  rw [mul_assoc] at hi
  have hi' := mul_left_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ha.symm)).ne' hi
  apply (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
  apply hi'.le.trans
  simpa only [dist_eq_norm, norm_sub_rev (a := c)] using unmarked_product_exterior hn z i c hc

end Borcea
