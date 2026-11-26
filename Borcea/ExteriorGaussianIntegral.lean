import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace Borcea

open Real Set MeasureTheory

private lemma exp_neg_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1-x+x^2/2 := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have hp : 0 ≤ 1-x+x^2/2 := by nlinarith only [sq_nonneg (x-1)]
  nlinarith only [mul_le_mul_of_nonneg_left h hp, sq_nonneg (x^2)]

private lemma gaussian_moment (k : ℕ) {b : ℝ} (hb : 0<b) :
    (∫ x in Ioi (0:ℝ), x^k*exp (-b*x^2)) =
      b^(-((k:ℝ)+1)/2)*(1/2)*Gamma (((k:ℝ)+1)/2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two] using
    (integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(k:ℝ)) (by norm_num)
      (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hb)

/-- The real Gaussian integral used for normalized positive reciprocal
drift in the radius-six estimate. The quadratic alternating exponential
bound suffices with this threshold. -/
theorem exterior_gaussian_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ t : ℝ in 0..T, t*exp (-(89/500)*t-(213/500)*t^2)) ≤ 47/50 := by
  let A : ℝ := 89/500
  let b : ℝ := 213/500
  let f (k : ℕ) (x : ℝ) := x^k*exp (-b*x^2)
  let P (x : ℝ) := f 1 x-A*f 2 x+(A^2/2)*f 3 x
  have hb : 0<b := by norm_num [b]
  have hA : 0<A := by norm_num [A]
  have hI (k : ℕ) : IntegrableOn (f k) (Ioi 0) := by
    simpa only [f,Real.rpow_natCast,Real.rpow_two] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=(k:ℝ))
        (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (by norm_num) hb)
  have hP : IntegrableOn P (Ioi 0) := ((hI 1).sub ((hI 2).const_mul A)).add ((hI 3).const_mul _)
  have he (x : ℝ) : P x = (x*exp (-b*x^2))*(1-A*x+(A*x)^2/2) := by dsimp [P,f]; ring
  have hpos (x : ℝ) (hx : 0 ≤ x) : 0 ≤ P x := by
    rw [he]
    exact mul_nonneg (mul_nonneg hx (exp_pos _).le) (by nlinarith only [sq_nonneg (A*x-1)])
  have hcP : Continuous P := by dsimp [P,f]; fun_prop
  have hcF : Continuous (fun t : ℝ => t*exp (-A*t-b*t^2)) := by fun_prop
  change (∫ t : ℝ in 0..T, t*exp (-A*t-b*t^2)) ≤ _
  apply (intervalIntegral.integral_mono_on hT (hcF.intervalIntegrable _ _) (hcP.intervalIntegrable _ _) (fun t ht => by
    rw [he,show -A*t-b*t^2 = -b*t^2 + -(A*t) by ring, Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_neg_quadratic (mul_nonneg hA.le ht.1))
      (mul_nonneg ht.1 (exp_pos _).le))).trans
  rw [intervalIntegral.integral_of_le hT]
  apply (setIntegral_mono_set hP (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hpos t ht.le))
    (Filter.Eventually.of_forall (fun _ hx => hx.1))).trans
  have hm (k : ℕ) := gaussian_moment k hb
  change ∀ k : ℕ, (∫ x in Ioi (0:ℝ), f k x) = _ at hm
  have h1 : (∫ x in Ioi 0, f 1 x) = b⁻¹/2 := by
    rw [hm]; norm_num [Real.rpow_neg_one]
  have h3 : (∫ x in Ioi 0, f 3 x) = (b^2)⁻¹/2 := by
    rw [hm]; norm_num [Real.rpow_neg hb.le]
  have h2 : (∫ x in Ioi 0, f 2 x) = √π/(4*b*√b) := by
    rw [hm]
    rw [neg_div, show (((2:ℕ):ℝ)+1)/2 = 1/2+1 by norm_num, Real.Gamma_add_one (by norm_num : (1/2:ℝ)≠0),
      Real.Gamma_one_half_eq, Real.rpow_neg hb.le,Real.rpow_add hb,Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp; ring
  change (∫ x in Ioi 0, (f 1 x-A*f 2 x)+(A^2/2)*f 3 x) ≤ _
  have hI2 : IntegrableOn (fun x => A*f 2 x) (Ioi 0) := (hI 2).const_mul _
  have hI12 : IntegrableOn (fun x => f 1 x-A*f 2 x) (Ioi 0) := (hI 1).sub hI2
  have hI3 : IntegrableOn (fun x => (A^2/2)*f 3 x) (Ioi 0) := (hI 3).const_mul _
  rw [integral_add hI12 hI3, integral_sub (hI 1) hI2, integral_const_mul, integral_const_mul,h1,h2,h3]
  have hs : √b ≤ 131/200 := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num [b]⟩
  have hpi : 44/25 ≤ √π := by nlinarith [Real.pi_gt_d2,Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg π]
  have hfloor : 157/100 ≤ √π/(4*b*√b) := by
    rw [le_div_iff₀ (by positivity)]
    dsimp [b] at *
    linarith
  dsimp [A,b] at *
  norm_num at *
  linarith

end Borcea
