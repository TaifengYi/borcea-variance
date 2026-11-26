import Borcea.Definitions
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

namespace Borcea

open Polynomial

private noncomputable def linearFactors (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map (X - C ·)).prod

/-- A power sum of reciprocals of the displacements from the mark. -/
noncomputable def reciprocalTrace (a : ℂ) (s : Multiset ℂ) (k : ℕ) : ℂ :=
  (s.map (fun x => ((a - x)⁻¹) ^ k)).sum

private lemma derivatives_of_factors (s : Multiset ℂ) (a : ℂ)
    (ha : ∀ x ∈ s, a - x ≠ 0) :
    (linearFactors s).derivative.eval a =
      (linearFactors s).eval a * reciprocalTrace a s 1 ∧
    (linearFactors s).derivative.derivative.eval a =
      (linearFactors s).eval a * (reciprocalTrace a s 1 ^ 2 - reciprocalTrace a s 2) := by
  induction s using Multiset.induction_on with
  | empty => simp [linearFactors, reciprocalTrace]
  | cons x s ih =>
    have hx := ha x (Multiset.mem_cons_self _ _)
    obtain ⟨h₁, h₂⟩ := ih (fun y hy => ha y (Multiset.mem_cons_of_mem hy))
    have hfact : linearFactors (x ::ₘ s) = (X - C x) * linearFactors s := by
      simp [linearFactors]
    have tr (k : ℕ) : reciprocalTrace a (x ::ₘ s) k =
        ((a - x)⁻¹) ^ k + reciprocalTrace a s k := by simp [reciprocalTrace]
    simp only [hfact, tr, derivative_mul, derivative_add, derivative_X_sub_C,
      one_mul, eval_add, eval_mul, eval_X, eval_sub, eval_C, h₁, h₂, pow_one]
    constructor <;> field_simp [hx]
    all_goals ring

private lemma polynomial_traces (F : Polynomial ℂ) (a : ℂ) (ha : F.eval a ≠ 0) :
    F.derivative.eval a = F.eval a * reciprocalTrace a F.roots 1 ∧
    F.derivative.derivative.eval a =
      F.eval a * (reciprocalTrace a F.roots 1 ^ 2 - reciprocalTrace a F.roots 2) := by
  have havoid (x) (hx : x ∈ F.roots) : a - x ≠ 0 := by
    intro he
    have hax := sub_eq_zero.mp he
    subst x
    exact ha ((Polynomial.mem_roots'.mp hx).2)
  obtain ⟨h₁, h₂⟩ := derivatives_of_factors F.roots a havoid
  have hF : F = C F.leadingCoeff * linearFactors F.roots := (IsAlgClosed.splits F).eq_prod_roots
  constructor
  · calc
      _ = F.leadingCoeff * (linearFactors F.roots).derivative.eval a := by
        conv_lhs => rw [hF]
        simp
      _ = _ := by rw [h₁, ← mul_assoc]; congr 1; conv_rhs => rw [hF]; simp
  · calc
      _ = F.leadingCoeff * (linearFactors F.roots).derivative.derivative.eval a := by
        conv_lhs => rw [hF]
        simp
      _ = _ := by rw [h₂, ← mul_assoc]; congr 1; conv_rhs => rw [hF]; simp

/-- At the mark the first critical trace is twice the first unmarked
ordinary trace. Both multisets include multiplicities. -/
theorem marked_first_reciprocal_trace (Q : Polynomial ℂ) (a : ℂ) (ha : Q.eval a ≠ 0) :
    reciprocalTrace a ((X-C a)*Q).derivative.roots 1 = 2*reciprocalTrace a Q.roots 1 := by
  let D := ((X-C a)*Q).derivative
  have h₀ : D.eval a=Q.eval a := by simp [D,derivative_mul]
  have h₁ : D.derivative.eval a=2*Q.derivative.eval a := by simp [D,derivative_mul,two_mul]
  have q := (polynomial_traces Q a ha).1
  have d := (polynomial_traces D a (h₀ ▸ ha)).1
  rw [h₀,h₁,q] at d
  change reciprocalTrace a D.roots 1 = _
  apply mul_left_cancel₀ ha
  linear_combination -d

/-- Exact second trace used for the reciprocal-dual iteration. Writing P as
(X − a)Q singles out a simple mark. Both traces count roots with multiplicity. -/
theorem marked_second_reciprocal_trace (Q : Polynomial ℂ) (a : ℂ) (ha : Q.eval a ≠ 0) :
    let D := ((X - C a) * Q).derivative
    12 * reciprocalTrace a Q.roots 2 =
      4 * reciprocalTrace a D.roots 2 - reciprocalTrace a D.roots 1 ^ 2 := by
  let D := ((X - C a) * Q).derivative
  have h₀ : D.eval a = Q.eval a := by simp [D, derivative_mul]
  have h₁ : D.derivative.eval a = 2 * Q.derivative.eval a := by
    simp [D, derivative_mul, two_mul]
  have h₂ : D.derivative.derivative.eval a = 3 * Q.derivative.derivative.eval a := by
    simp [D, derivative_mul]
    ring
  obtain ⟨q₁, q₂⟩ := polynomial_traces Q a ha
  obtain ⟨d₁, d₂⟩ := polynomial_traces D a (h₀ ▸ ha)
  rw [h₀, h₁, q₁] at d₁
  rw [h₀, h₂, q₂] at d₂
  have first : reciprocalTrace a D.roots 1 = 2 * reciprocalTrace a Q.roots 1 := by
    apply mul_left_cancel₀ ha
    linear_combination -d₁
  change 12 * reciprocalTrace a Q.roots 2 =
    4 * reciprocalTrace a D.roots 2 - reciprocalTrace a D.roots 1 ^ 2
  rw [first] at d₂ ⊢
  apply mul_left_cancel₀ ha
  linear_combination -4 * d₂

/-- Bound for the real second trace on an iteration with certified lower
bound β for the real first critical trace divided by the number of critical points. -/
theorem marked_second_trace_bound (Q : Polynomial ℂ) (a : ℂ) (ha : Q.eval a ≠ 0)
    (hn : 0 < Q.natDegree) (β : ℝ) :
    let D := ((X - C a) * Q).derivative
    let m := (Q.natDegree : ℝ)
    let T := reciprocalTrace a D.roots 1
    let V := (D.roots.map (fun x => ‖(a - x)⁻¹‖ ^ 2)).sum
    β ≤ T.re / m →
      (reciprocalTrace a Q.roots 2).re / m ≤
        (V / m - m / 4 * (2 * (max β 0) ^ 2 - (‖T‖ / m) ^ 2)) / 3 := by
  dsimp only
  let D := ((X - C a) * Q).derivative
  let T := reciprocalTrace a D.roots 1
  let U := reciprocalTrace a Q.roots 2
  let W := reciprocalTrace a D.roots 2
  let V := (D.roots.map (fun x => ‖(a - x)⁻¹‖ ^ 2)).sum
  let m := (Q.natDegree : ℝ)
  intro hβ
  change β ≤ T.re / m at hβ
  change U.re / m ≤ (V / m - m / 4 * (2 * max β 0 ^ 2 - (‖T‖ / m) ^ 2)) / 3
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hn
  have htrace : 12 * U = 4 * W - T ^ 2 := marked_second_reciprocal_trace Q a ha
  have hr : 12 * U.re = 4 * W.re - (2 * T.re ^ 2 - ‖T‖ ^ 2) := by
    have he := congrArg Complex.re htrace
    norm_num [sq, Complex.mul_re] at he
    nlinarith [Complex.sq_norm_sub_sq_re T]
  have hW : W.re ≤ V := by
    calc
      W.re ≤ ‖W‖ := Complex.re_le_norm _
      _ ≤ _ := by
        have hbound := norm_multiset_sum_le (D.roots.map (fun x => ((a - x)⁻¹) ^ 2))
        simpa [W, reciprocalTrace, V, Multiset.map_map, Function.comp_def] using hbound
  have hb : max β 0 * m ≤ |T.re| := by
    rw [max_mul_of_nonneg _ _ hm.le, zero_mul]
    exact max_le (((le_div_iff₀ hm).1 hβ).trans (le_abs_self _)) (abs_nonneg _)
  have hsq := pow_le_pow_left₀ (mul_nonneg (le_max_right β 0) hm.le) hb 2
  rw [sq_abs] at hsq
  have hnum : 12 * U.re ≤ 4 * V - 2 * (max β 0 * m) ^ 2 + ‖T‖ ^ 2 := by
    linarith
  apply (div_le_iff₀ hm).2
  calc
    U.re ≤ (4 * V - 2 * (max β 0 * m) ^ 2 + ‖T‖ ^ 2) / 12 := by linarith
    _ = _ := by field_simp; ring

end Borcea
