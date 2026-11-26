import Borcea.Integral
import Borcea.Rouche
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Zero exclusion for the comparison primitive in the 33/20 separation test. -/

namespace Borcea

open Metric Polynomial
open scoped Real


/-- Equal-reciprocal comparison primitive of degree `n-1`, in geometric-sum form. -/
noncomputable def equalMeanPrimitive (n : ℕ) (μ : ℂ) : Polynomial ℂ :=
  C ((n : ℂ)⁻¹) * ∑ k ∈ Finset.range n, (1-C μ*X)^k

theorem equalMeanPrimitive_eval (n : ℕ) (μ Y : ℂ) :
    (equalMeanPrimitive n μ).eval Y =
      (n:ℂ)⁻¹ * ∑ k ∈ Finset.range n, (1-μ*Y)^k := by
  simp [equalMeanPrimitive, eval_finsetSum]

/-- The geometric-sum polynomial is exactly the comparison integral, including
the removable case `μY = 0`. -/
theorem equalMeanPrimitive_integral {n : ℕ} (hn : n ≠ 0) (μ Y : ℂ) :
    (equalMeanPrimitive n μ).eval Y = ∫ t : ℝ in (0:ℝ)..1, (1-(μ*Y)*t)^(n-1) := by
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  rw [equalMeanPrimitive_eval]
  by_cases hd : μ*Y=0
  · simp [hd,hnC]
  let d := μ*Y
  let Q : Polynomial ℂ := (1-C d*X)^n
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => Q.eval (t:ℂ))
    (f' := fun t : ℝ => Q.derivative.eval (t:ℂ))
    (fun t _ => (Q.hasDerivAt (t:ℂ)).comp_ofReal)
    ((Q.derivative.continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _)
  have hev (t : ℝ) : Q.derivative.eval (t:ℂ) =
      (-(n:ℂ)*d) * (1-d*t)^(n-1) := by
    simp [Q, derivative_pow]
    ring
  simp_rw [hev] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [Q,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X, Complex.ofReal_one,
    Complex.ofReal_zero,mul_one,mul_zero,sub_zero,one_pow] at h
  have hs := geom_sum_mul (1-d) n
  rw [show 1-d-1 = -d by ring] at hs
  change (n:ℂ)⁻¹*(∑ k ∈ Finset.range n, (1-d)^k) =
    ∫ t : ℝ in (0:ℝ)..1, (1-d*t)^(n-1)
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hnC) hd)
  rw [h]
  calc
    _ = (∑ k ∈ Finset.range n, (1-d)^k) * (-d) := by field_simp; rfl
    _ = _ := hs

theorem rootOfUnity_distance {n : ℕ} (hn : 2 ≤ n) {b : ℂ} (hb : b^n=1) (h1 : b≠1) :
    2*Real.sin (π/n) ≤ ‖b-1‖ := by
  have hn0 : n ≠ 0 := by omega
  let _ : NeZero n := ⟨hn0⟩
  have hnR : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  obtain ⟨k,hk,he⟩ := (Complex.isPrimitiveRoot_exp n hn0).eq_pow_of_pow_eq_one hb
  have hk0 : k ≠ 0 := by intro h; apply h1; simpa [h] using he.symm
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hkR' : (k:ℝ) ≤ n-1 := by
    have h' : (k:ℝ)+1 ≤ n := by exact_mod_cast hk
    linarith
  have hre : b = Complex.exp (Complex.I * (2*π*k/n : ℝ)) := by
    rw [← he, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [hre, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  let t := π*k/n
  have ht : 2*π*k/n/2 = t := by dsimp [t]; ring
  rw [ht]
  have ht₁ : π/n ≤ t :=
    div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hkR)]) hnR.le
  have ht₂ : t ≤ π-π/n := by
    dsimp [t]
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hnR]
    nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hkR')]
  have hs : Real.sin (π/n) ≤ Real.sin t := by
    have hlo : -(π / 2) ≤ π/n := by linarith [Real.pi_pos, div_pos Real.pi_pos hnR]
    by_cases h : t ≤ π/2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two hlo h ht₁
    · rw [← Real.sin_pi_sub t]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two hlo
        (by linarith) (by linarith)
  linarith [le_abs_self (2*Real.sin t)]

theorem six_div_lt_rootSeparation {n : ℕ} (hn : 7 ≤ n) :
    6/(n:ℝ) < 2*Real.sin (π/n) := by
  have hnR : (7:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hsmall : π/n < 0.45 := (div_lt_iff₀ hn0).2 (by linarith [Real.pi_lt_d2])
  have hx : 0 < π/(n:ℝ) := div_pos Real.pi_pos hn0
  have h2 : (π/(n:ℝ))^2 ≤ (0.45:ℝ)^2 := pow_le_pow_left₀ hx.le hsmall.le 2
  have h3 := mul_le_mul_of_nonneg_left h2 hx.le
  have hπ : 3/(n:ℝ) < (1-(0.45:ℝ)^2/6)*(π/n) := by
    rw [← mul_div_assoc]
    apply div_lt_div_of_pos_right _ hn0
    linarith only [Real.pi_gt_d2]
  calc
    6/(n:ℝ) = 2*(3/n) := by ring
    _ < _ := by nlinarith only [h3,hπ,Real.sin_gt_sub_cube hx]

/-- No zero of the comparison polynomial lies in the closed test disk when
`R‖μ‖ < 6/n`, the guard used by `rouche.hpp`. -/
theorem equalMeanPrimitive_nonzero {n : ℕ} (hn : 7 ≤ n) (μ : ℂ) {R : ℝ}
    (h : R*‖μ‖ < 6/(n:ℝ)) {Y : ℂ} (hy : ‖Y‖ ≤ R) :
    (equalMeanPrimitive n μ).eval Y ≠ 0 := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [equalMeanPrimitive_eval]
  intro he
  have hs := (mul_eq_zero.mp he).resolve_left (inv_ne_zero hn0)
  let b := 1-μ*Y
  change ∑ k ∈ Finset.range n, b^k = 0 at hs
  have hne : b≠1 := by intro h'; simp [h',hn0] at hs
  have hroot : b^n=1 := by
    have hgeom := geom_sum_mul b n
    rw [hs, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hbound := rootOfUnity_distance (by omega) hroot hne
  have hdist : ‖b-1‖ = ‖Y‖*‖μ‖ := by dsimp [b]; simp [mul_comm]
  rw [hdist] at hbound
  exact (not_le_of_gt (six_div_lt_rootSeparation hn))
    ((hbound.trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))).trans h.le)

/-- The normalized marked primitive, expressed through the ordinary zeros. -/
noncomputable def markedPrimitive {n : ℕ} (z : Fin n → ℂ) (i : Fin n) : Polynomial ℂ :=
  ∏ j ∈ Finset.univ.erase i, (1-C ((z i-z j)⁻¹)*X)

private theorem mark_difference_ne {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    (h : (rootPoly z).derivative.eval (z i) ≠ 0) {j : Fin n} (hj : j ∈ Finset.univ.erase i) :
    z i-z j ≠ 0 := by
  intro h'
  apply h
  rw [derivative_eval_mark]
  exact Finset.prod_eq_zero hj h'

theorem markedPrimitive_integral {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    (hs : (rootPoly z).derivative.eval (z i) ≠ 0) (Y : ℂ) :
    (markedPrimitive z i).eval Y =
      ∫ t : ℝ in (0:ℝ)..1, ((rootPoly z).derivative.roots.map
        (fun w => 1 + (z i-w)⁻¹*((-Y)*t))).prod := by
  classical
  by_cases hY : Y=0
  · simp [hY,markedPrimitive,eval_prod]
  have hint := marked_integral_identity z i (z i-Y) hs
  rw [show z i-Y-z i = -Y by ring] at hint
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hY) hs)
  rw [hint,derivative_eval_mark,rootPoly, eval_prod]
  simp only [eval_sub, eval_X,eval_C]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [show z i-Y-z i= -Y by ring, mul_assoc]
  congr 1
  simp only [markedPrimitive,eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hn := mark_difference_ne z i hs hj
  field_simp
  ring

/-- A successful boundary comparison in the register removes every unmarked
ordinary root from the entire closed disk. The function in the error test is
the exact integral of the normalized derivative in `markedPrimitive_integral`. -/
theorem ordinary_separation_of_boundary {n : ℕ} (hn : 7 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hs : (rootPoly z).derivative.eval (z i) ≠ 0) (μ : ℂ) {R : ℝ} (hR : 0 < R)
    (hr : R*‖μ‖ < 6/(n:ℝ))
    (he : ∀ Y : ℂ, ‖Y‖=R →
      ‖(markedPrimitive z i).eval Y - (equalMeanPrimitive n μ).eval Y‖ <
        ‖(equalMeanPrimitive n μ).eval Y‖) :
    ∀ j : Fin n, j ≠ i → R < dist (z i) (z j) := by
  have h := disk_zero_exclusion (a := 0) hR
    (markedPrimitive z i).differentiable.differentiableOn
    (equalMeanPrimitive n μ).differentiable.differentiableOn
    (fun Y hY => equalMeanPrimitive_nonzero hn μ hr (by simpa using hY))
    (fun Y hY => he Y (by simpa using hY))
  intro j hj
  by_contra! hc
  have hj' := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  apply h (z i-z j) (by simpa [dist_eq_norm] using hc)
  simp only [markedPrimitive,eval_prod,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  apply Finset.prod_eq_zero hj'
  rw [inv_mul_cancel₀ (mark_difference_ne z i hs hj'),sub_self]

end Borcea
