import Borcea.StrictPowerMean
import Borcea.Analytic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin

namespace Borcea
open Polynomial

/-- Centered configurations on two perpendicular axes can approach the common
circle while their marked reciprocal first trace remains strictly below the
threshold in every direction. Their pair separation is greater than one. -/
theorem radial_first_trace_obstruction {p a : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (ha : 9/10 ≤ a) (ha' : a < 1) :
    ∃ z : Fin 8 → ℂ, z 0 = (a:ℂ) ∧ (∑ j, z j) = 0 ∧
      (∑ j, ‖z j‖^2) = 8 ∧ (∑ j, ‖z j‖^p) < 8 ∧
      (∀ j, a ≤ ‖z j‖ ∧ ‖z j‖^2 ≤ (4-a^2)/3) ∧
      (∀ j, j ≠ 0 → 1 < dist (z 0) (z j)) ∧ ‖(rootPoly z).eval 0‖ < 1 ∧
      ‖(rootPoly z).derivative.derivative.eval (z 0)/(rootPoly z).derivative.eval (z 0)‖ < 7 ∧
      (rootPoly z).derivative.eval 0 = 0 := by
  let b := Real.sqrt ((4-a^2)/3)
  have ha0 : 0 < a := by linarith
  have ha2 : a^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr ha') (by linarith : 0 < 1+a)]
  have hb2 : b^2 = (4-a^2)/3 := Real.sq_sqrt (by linarith)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : 1 < b := by nlinarith [sq_nonneg (b-1)]
  let A := (a:ℂ)
  let B := (b:ℂ)*Complex.I
  let z : Fin 8 → ℂ := ![A,-A,B,-B,B,-B,B,-B]
  have hA : ‖A‖ = a := by simp [A,Real.norm_of_nonneg ha0.le]
  have hB : ‖B‖ = b := by simp [B,Real.norm_of_nonneg hb0]
  have hc : (∑ j, z j) = 0 := by simp [z,Fin.sum_univ_succ]
  have hU : (∑ j, ‖z j‖^2) = 8 := by simp [z,Fin.sum_univ_succ,hA,hB]; linarith only [hb2]
  have hcost := centered_cost_lt_quadratic z 0 hp hp2 (i:=0) (j:=2) (by
    simpa [z,hA,hB] using (show a ≠ b by linarith))
  simp only [sub_zero,hU,Nat.cast_ofNat,div_self (by norm_num : (8:ℝ) ≠ 0), Real.one_rpow] at hcost
  let Cb := C ((b:ℂ)^2)
  have hB2 : B^2 = -((b:ℂ)^2) := by simp [B,mul_pow]
  have hpair : (X-C B)*(X-C (-B)) = X^2+Cb := by
    calc
      _ = X^2-(C B)^2 := by rw [map_neg]; ring
      _ = _ := by rw [← map_pow,hB2,map_neg]; dsimp [Cb]; ring
  have hP : rootPoly z = (X^2-C (A^2))*(X^2+Cb)^3 := by
    simp only [rootPoly,z,Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.prod_univ_zero,Fin.isValue,mul_one]
    calc
      _ = ((X-C A)*(X-C (-A)))*((X-C B)*(X-C (-B)))^3 := by ring
      _ = _ := by rw [hpair,map_neg,map_pow]; ring
  let L := A^2+(b:ℂ)^2
  have hL : L ≠ 0 := by
    have h : a^2+b^2 ≠ 0 := by positivity
    dsimp [L,A]; exact_mod_cast h
  have hA0 : A ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hfirst : (rootPoly z).derivative.eval A = 2*A*L^3 := by
    rw [hP]; simp [L,Cb,derivative_mul,derivative_pow]
  have hsecond : (rootPoly z).derivative.derivative.eval A = 2*L^3+24*A^2*L^2 := by
    rw [hP]; simp [L,Cb,derivative_mul,derivative_pow]; ring
  have htrace : (rootPoly z).derivative.derivative.eval A / (rootPoly z).derivative.eval A =
      ((1/a+12*a/(a^2+b^2):ℝ):ℂ) := by
    rw [hfirst,hsecond]; push_cast; change _ = 1/A+12*A/L; field_simp; ring
  have htrace_lt : 1/a+12*a/(a^2+b^2) < 7 := by
    have hp' : (a-1)*(7*a^2-12*a+2) > 0 := mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
    rw [add_div' _ _ _ (by positivity : a^2+b^2 ≠ 0),div_lt_iff₀ (by positivity)]
    field_simp [ha0.ne']; nlinarith only [hp',hb2,congrArg (a*·) hb2]
  have hrad : a ≤ b := by linarith
  refine ⟨z,rfl,hc,hU,by linarith,?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> simp [z,hA,hB,hb2,hrad] <;> linarith
  · have hpm (s : ℂ) (hs : s = B ∨ s = -B) : 1 < dist A s := by
      have hsq : ‖A-s‖^2 = a^2+b^2 := by
        rcases hs with rfl|rfl <;> simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,A,B] <;> ring
      rw [dist_eq_norm]; nlinarith [norm_nonneg (A-s),sq_nonneg (‖A-s‖-1)]
    intro j hj; fin_cases j <;> try contradiction
    all_goals try first | exact hpm _ (Or.inl rfl) | exact hpm _ (Or.inr rfl)
    change 1 < dist A (-A); rw [dist_eq_norm,sub_neg_eq_add,← two_mul,norm_mul,hA]; norm_num; linarith
  · have he : ‖(rootPoly z).eval 0‖ = a^2*b^6 := by
      rw [hP]; simp [Cb,norm_pow,hA, Real.norm_of_nonneg hb0]; ring_nf; simp
    rw [he, show b^6=(b^2)^3 by ring,hb2]
    have hpos : 0 < (1-a^2)^2*(18+8*(1-a^2)+(1-a^2)^2) := by positivity
    nlinarith only [hpos]
  · change ‖(rootPoly z).derivative.derivative.eval A/(rootPoly z).derivative.eval A‖ < 7
    rw [htrace,Complex.norm_real,Real.norm_of_nonneg (by positivity)]; exact htrace_lt
  · rw [hP]; simp [derivative_mul,derivative_pow,Cb]

end Borcea
