import Borcea.Definitions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial identities used in the moment arguments of
`Borcea_Lean/modules/original/Borcea_Variance_Proof.tex`. -/

open Polynomial
open scoped BigOperators

namespace Borcea

/-- Differentiation at a marked zero removes its indexed linear factor. -/
theorem derivative_eval_mark {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    (rootPoly z).derivative.eval (z i) =
      ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  classical
  rw [rootPoly, ← Finset.mul_prod_erase Finset.univ
    (fun j => X - C (z j)) (Finset.mem_univ i), derivative_mul]
  simp [eval_prod]

/-- A second occurrence of the marked value makes the mark a critical point. -/
theorem markedBound_of_repetition {n : ℕ} {p : ℝ} (hp : 0 < p)
    (z : Fin n → ℂ) {i j : Fin n} (hij : j ≠ i) (hz : z j = z i) :
    MarkedBound p z i := by
  intro c
  refine ⟨z i, ?_, ?_⟩
  · rw [derivative_eval_mark]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (by rw [hz, sub_self])
  · rw [dist_self, Real.zero_rpow hp.ne']
    positivity

private theorem shifted_factor (a r : ℂ) (h : a - r ≠ 0) :
    (X + C a) - C r = C (a - r) * (1 + C ((a - r)⁻¹) * X) := by
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul, map_sub]
  ring

/-- Taylor expansion at a point away from the roots as a product of normalized
linear factors. This applies also to the derivative with repeated critical roots. -/
theorem shifted_poly_eq_reciprocal_product (P : Polynomial ℂ) (a : ℂ) (ha : P.eval a ≠ 0) :
    P.comp (X + C a) =
      C (P.eval a) * (P.roots.map (fun r => 1 + C ((a - r)⁻¹) * X)).prod := by
  classical
  have hs := IsAlgClosed.splits P
  conv_lhs => rw [hs.eq_prod_roots, mul_comp, C_comp, multiset_prod_comp]
  rw [hs.eval_eq_prod_roots, map_mul, mul_assoc, map_multiset_prod]
  congr 1
  simp only [Multiset.map_map, Function.comp_def]
  rw [← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun r hr => ?_
  rw [sub_comp, X_comp, C_comp]
  apply shifted_factor
  intro he
  exact ha ((sub_eq_zero.mp he).symm ▸ (isRoot_of_mem_roots hr : P.eval r = 0))

/-- At a simple marked root, the elementary symmetric function of order `k`
of the critical reciprocals is `k+1` times that of the unmarked ordinary
reciprocals. Both functions are coefficients of their generating products. -/
theorem reciprocal_coefficient_identity {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    (hsimple : (rootPoly z).derivative.eval (z i) ≠ 0) (k : ℕ) :
    (((rootPoly z).derivative.roots.map
        (fun w => 1 + C ((z i - w)⁻¹) * X)).prod).coeff k =
      (k + 1 : ℂ) * (∏ j ∈ Finset.univ.erase i,
        (1 + C ((z i - z j)⁻¹) * X)).coeff k := by
  classical
  let U : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (1 + C ((z i - z j)⁻¹) * X)
  let D := (rootPoly z).derivative.eval (z i)
  have hprod : ∀ j ∈ Finset.univ.erase i, z i - z j ≠ 0 := by
    rwa [derivative_eval_mark, Finset.prod_ne_zero_iff] at hsimple
  have hshift : (rootPoly z).comp (X + C (z i)) = C D * (X * U) := by
    conv_lhs =>
      rw [rootPoly, ← Finset.mul_prod_erase Finset.univ
        (fun j => X - C (z j)) (Finset.mem_univ i), mul_comp, sub_comp, X_comp, C_comp,
        add_sub_cancel_right, prod_comp]
    have hparts :
        ∏ j ∈ Finset.univ.erase i, ((X - C (z j)).comp (X + C (z i))) =
          (C D) * U := by
      unfold D U
      rw [derivative_eval_mark, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [sub_comp, X_comp, C_comp]
      exact shifted_factor _ _ (hprod j hj)
    rw [hparts]
    ring
  have hderiv := congrArg derivative hshift
  simp only [derivative_comp, map_add, derivative_X, derivative_C, add_zero, one_mul,
    derivative_C_mul] at hderiv
  rw [shifted_poly_eq_reciprocal_product _ _ hsimple] at hderiv
  have hc := congrArg (fun f : Polynomial ℂ => f.coeff k) hderiv
  simp only [coeff_C_mul, coeff_derivative, coeff_X_mul] at hc
  exact (mul_left_cancel₀ hsimple hc).trans (mul_comm _ _)

/-- The simple mark of a two-site configuration has an explicit critical point
on the segment joining the sites, at one degree-th of their separation. -/
theorem markedBound_of_single_other {m : ℕ} (z : Fin (m + 2) → ℂ) (i : Fin (m + 2))
    (b : ℂ) (hb : ∀ j, j ≠ i → z j = b) : MarkedBound 1 z i := by
  classical
  let a := z i
  let w := a + (b - a) / ((m : ℂ) + 2)
  have hden : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : m + 2 ≠ 0)
  have hw : (w - b) + ((m : ℂ) + 1) * (w - a) = 0 := by
    dsimp [w]
    field_simp
    ring
  have hcard : (Finset.univ.erase i).card = m + 1 := by simp
  have hP : rootPoly z = (X - C a) * (X - C b) ^ (m + 1) := by
    rw [rootPoly, ← Finset.mul_prod_erase Finset.univ (fun j => X - C (z j)) (Finset.mem_univ i)]
    congr 1
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, (X - C b) := by
        exact Finset.prod_congr rfl fun j hj => by rw [hb j (Finset.mem_erase.mp hj).1]
      _ = _ := by simp [hcard]
  intro c
  refine ⟨w, ?_, ?_⟩
  · rw [hP, derivative_mul, derivative_pow]
    simp only [map_sub, derivative_X, derivative_C, sub_zero, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, eval_pow, mul_one, one_mul, Nat.cast_add,
      Nat.cast_one, Nat.add_sub_cancel]
    rw [pow_succ]
    linear_combination (w - b) ^ m * hw
  · have hsum :
        ∑ j, dist (z j) c = dist a c + ((m : ℝ) + 1) * dist b c := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => dist (z j) c) (Finset.mem_univ i)]
      congr 1
      calc
        _ = ∑ _j ∈ Finset.univ.erase i, dist b c := by
          exact Finset.sum_congr rfl fun j hj => by rw [hb j (Finset.mem_erase.mp hj).1]
        _ = _ := by simp [hcard, nsmul_eq_mul]
    have hdist : dist (z i) w = dist a b / ((m : ℝ) + 2) := by
      change dist a (a + (b - a) / ((m : ℂ) + 2)) = _
      rw [dist_eq_norm, show a - (a + (b-a) / ((m : ℂ) + 2)) = -((b-a) / ((m : ℂ) + 2)) by ring,
        norm_neg, norm_div, ← dist_eq_norm, dist_comm b a]
      congr 1
      exact_mod_cast Complex.norm_real (m + 2 : ℝ) |>.trans (Real.norm_of_nonneg (by positivity))
    simp only [Real.rpow_one, hdist, hsum, Nat.cast_add, Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have ht := dist_triangle a c b
    rw [dist_comm c b] at ht
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (dist_nonneg (x := b) (y := c))]

/-- The first-variance bound for every configuration supported on two given sites,
with unrestricted multiplicities. Equal sites are allowed. -/
theorem markedBound_of_two_sites {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (a b : ℂ) (h : ∀ j, z j = a ∨ z j = b) : MarkedBound 1 z i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases hrep : ∃ j, j ≠ i ∧ z j = z i
  · obtain ⟨j, hji, hz⟩ := hrep
    exact markedBound_of_repetition (by norm_num) z hji hz
  · rcases h i with hi | hi
    · apply markedBound_of_single_other z i b
      intro j hji
      exact (h j).resolve_left (fun ha => hrep ⟨j, hji, ha.trans hi.symm⟩)
    · apply markedBound_of_single_other z i a
      intro j hji
      exact (h j).resolve_right (fun hb => hrep ⟨j, hji, hb.trans hi.symm⟩)

/-- At degree two the free critical point of the two-site formula is the midpoint. -/
theorem degreeBound_two_endpoint : DegreeBound 2 1 := by
  intro z i
  apply markedBound_of_two_sites (by decide) z i (z 0) (z 1)
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

end Borcea
