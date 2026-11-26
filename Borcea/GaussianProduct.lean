import Borcea.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The local complex Gaussian approximation to the radial critical product
in the small-drift and positive-drift calculations. -/

namespace Borcea

private lemma gaussian_factor (q : ℂ) {u H : ℝ} (hu : 0 ≤ u) (huH : u ≤ H) (hH : H < 1)
    (hq : ‖q‖ ≤ 1) :
    ∃ e : ℂ, 1-(u:ℂ)*q = Complex.exp (-(u:ℂ)*q-(u:ℂ)^2/2*q^2+e) ∧
      ‖e‖ ≤ u^3/(3*(1-H))*‖q‖^2 := by
  let v := (u:ℂ)*q
  have hv : ‖v‖ = u*‖q‖ := by simp [v,abs_of_nonneg hu]
  have hvu : ‖v‖ ≤ H := hv ▸ (mul_le_of_le_one_right hu hq).trans huH
  have h1 : 1-v ≠ 0 := sub_ne_zero.mpr (by
    intro e; rw [← e,norm_one] at hvu; linarith)
  let A := -(u:ℂ)*q-(u:ℂ)^2/2*q^2
  refine ⟨Complex.log (1-v)-A, ?_, ?_⟩
  · change 1-v = Complex.exp (A+(_-A))
    rw [add_sub_cancel]; exact (Complex.exp_log h1).symm
  · have ht := Complex.norm_log_sub_logTaylor_le 2 (z := -v)
      (by rw [norm_neg]; exact hvu.trans_lt hH)
    have ht2 : Complex.logTaylor (2+1) (-v) = A := by
      dsimp [A,v]
      norm_num [Complex.logTaylor, Finset.sum_range_succ]; ring
    rw [← sub_eq_add_neg,ht2,norm_neg] at ht
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at ht
    apply ht.trans
    have hq3 : ‖q‖^3 ≤ ‖q‖^2 := by
      simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hq (sq_nonneg ‖q‖)
    have hInv : (1-‖v‖)⁻¹ ≤ (1-H)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    have he : ‖v‖^3 ≤ u^3*‖q‖^2 := by
      rw [hv,mul_pow]; exact mul_le_mul_of_nonneg_left hq3 (by positivity)
    have hh := mul_le_mul he hInv (inv_nonneg.mpr (by linarith)) (mul_nonneg (by positivity) (sq_nonneg _))
    calc
      _ ≤ (u^3*‖q‖^2)*(1-H)⁻¹/3 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by field_simp

/-- A quadratic exponent for the full complex product, with a certified
cubic error. The same theorem applies to a singly omitted multiset. -/
theorem gaussian_product_exponent (s : Multiset ℂ) {u H : ℝ} (hu : 0 ≤ u)
    (huH : u ≤ H) (hH : H < 1) (hs : ∀ q ∈ s, ‖q‖ ≤ 1) :
    let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*(s.map (fun q => q^2)).sum
    let D := u^3/(3*(1-H))*(s.map (fun q => ‖q‖^2)).sum
    ∃ e : ℂ, (s.map (fun q => 1-(u:ℂ)*q)).prod = Complex.exp (A+e) ∧ ‖e‖ ≤ D := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | cons w s ih =>
    obtain ⟨e1,h1,he1⟩ := gaussian_factor w hu huH hH (hs w (by simp))
    obtain ⟨e2,h2,he2⟩ := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    refine ⟨e1+e2, ?_, ?_⟩
    · simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,h1,h2,← Complex.exp_add]
      congr 1; ring
    · simp only [Multiset.map_cons,Multiset.sum_cons]
      exact (norm_add_le _ _).trans (by linarith only [he1,he2])

/-- The actual complex displacement from the corresponding Gaussian. -/
theorem gaussian_product_error (s : Multiset ℂ) {u H : ℝ} (hu : 0 ≤ u)
    (huH : u ≤ H) (hH : H < 1) (hs : ∀ q ∈ s, ‖q‖ ≤ 1) :
    let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*(s.map (fun q => q^2)).sum
    let D := u^3/(3*(1-H))*(s.map (fun q => ‖q‖^2)).sum
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod - Complex.exp A‖ ≤ D * Real.exp (A.re+D) := by
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*(s.map (fun q => q^2)).sum
  let D := u^3/(3*(1-H))*(s.map (fun q => ‖q‖^2)).sum
  obtain ⟨e, he, hD⟩ := gaussian_product_exponent s hu huH hH hs
  change _ = Complex.exp (A+e) at he
  change ‖e‖ ≤ D at hD
  change _ ≤ D * Real.exp (A.re + D)
  rw [he,Complex.exp_add,← mul_sub_one,norm_mul,Complex.norm_exp]
  have hterm : ‖Complex.exp e-1‖ ≤ ‖e‖*Real.exp ‖e‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp e 1
  have h' := mul_le_mul hD (Real.exp_le_exp.mpr hD) (Real.exp_pos _).le ((norm_nonneg _).trans hD)
  rw [Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left (hterm.trans h') (Real.exp_pos A.re).le]

/-- The complex Gaussian comparison for a specified marked polynomial root,
with multiplicities inherited from its derivative. -/
theorem critical_gaussian_product_error {n : ℕ} (z : Fin n → ℂ) (i : Fin n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (z i) w)
    {u H : ℝ} (hu : 0 ≤ u) (huH : u ≤ H) (hH : H < 1) :
    let s := (rootPoly z).derivative.roots.map (fun w => (z i-w)⁻¹)
    let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*(s.map (fun q => q^2)).sum
    let D := u^3/(3*(1-H))*(s.map (fun q => ‖q‖^2)).sum
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod - Complex.exp A‖ ≤ D * Real.exp (A.re+D) := by
  apply gaussian_product_error _ hu huH hH
  intro q hq
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hq
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw)

end Borcea
