import Borcea.EndpointFiniteGaussianWindow
namespace Borcea
open MeasureTheory Set

/-- Exact radial majorant for the error in the exponential map. -/
theorem complex_exp_remainder_ball (z : ℂ) : ‖Complex.exp z-1‖≤Real.exp ‖z‖-1 := by
  let f (u : ℝ) := Complex.exp ((u:ℂ)*z)
  let g (u : ℝ) := Real.exp (u*‖z‖)
  have df (u : ℝ) : HasDerivAt f (z*f u) u := by
    simpa [f,mul_comm] using (((hasDerivAt_id u).ofReal_comp).mul_const z).cexp
  have dg (u : ℝ) : HasDerivAt g (‖z‖*g u) u := by
    simpa [g,mul_comm] using (((hasDerivAt_id u).mul_const ‖z‖).exp)
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) (by norm_num : (0:ℝ)≤1)
    (Filter.Eventually.of_forall (fun u (hu : u∈Ioc (0:ℝ) 1) => show ‖z*f u‖≤‖z‖*g u by
      dsimp [f,g]; rw [norm_mul,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hu.1.le))
    ((by dsimp [g]; fun_prop : Continuous (fun u : ℝ=>‖z‖*g u)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>df u)
      ((by dsimp [f]; fun_prop : Continuous (fun u : ℝ=>z*f u)).intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>dg u)
      ((by dsimp [g]; fun_prop : Continuous (fun u : ℝ=>‖z‖*g u)).intervalIntegrable _ _)] at h
  simpa [f,g] using h

/-- The cubic Taylor error in the finite product can be integrated using the
difference of exponentials even when that error approaches one. -/
theorem finite_gaussian_product_exponential_difference (s : Multiset ℂ)
    (hs : ∀q∈s,‖q‖≤1) {u : ℝ} (hu : 0≤u) (hu1 : u<1) :
    let W := (s.map (fun q => ‖q‖^2)).sum
    let Q := (s.map (fun q => q^2)).sum
    let S := W*u^3/(3*(1-u))
    let A := -(u:ℂ)*s.sum-((u^2/2:ℝ):ℂ)*Q
    ‖(s.map (fun q=>1-(u:ℂ)*q)).prod-Complex.exp A‖≤Real.exp A.re*(Real.exp S-1) := by
  intro W Q S A
  obtain ⟨r,h,he⟩ := gaussian_product_exponent s hu le_rfl hu1 hs
  have p : (s.map (fun q=>1-(u:ℂ)*q)).prod=Complex.exp (A+r) := by
    dsimp only [A,Q]; push_cast; exact h
  have e : ‖r‖≤S := by
    dsimp only [S,W]; convert he using 1 <;> ring
  rw [p,Complex.exp_add,←mul_sub_one,norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left ((complex_exp_remainder_ball r).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr e) 1)) (Real.exp_nonneg _)

end Borcea
