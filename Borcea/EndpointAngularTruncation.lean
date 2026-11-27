import Borcea.EndpointShiftedPrimitive
import Borcea.EndpointUnmarkedProbe
import Borcea.EndpointSmallAngularProduct

namespace Borcea
open BorceaVariance Polynomial MeasureTheory

private theorem angular_omission {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1)
    {a t R : ℝ} (ha : 0≤a) (ha1 : a≤R) (hR : R≤1/10) (ht : 0≤t) (ht1 : t≤1) :
    directMajorant q a t ≤ (m:ℝ)/(1-R)*‖originProduct q a t‖ := by
  let F (j : Fin m) := (1:ℂ)-(a:ℂ)*(t:ℂ)*q j
  have hh j : (1-R:ℝ) ≤ ‖F j‖ := by
    apply le_trans _ (retained_factor_lower q hq ha ha1 ht ht1 j)
    simp only [mul_one]; exact le_max_right _ _
  have prod j : (∏ k ∈ Finset.univ.erase j, ‖F k‖) ≤ ‖originProduct q a t‖/(1-R) := by
    rw [le_div_iff₀ (by linarith : 0<1-R),originProduct,QuadraticTangZhang.originProduct,norm_prod]
    change _ ≤ ∏ k, ‖F k‖
    rw [←Finset.mul_prod_erase Finset.univ (fun k => ‖F k‖) (Finset.mem_univ j)]
    nlinarith only [mul_le_mul_of_nonneg_left (hh j) (Finset.prod_nonneg (s:=Finset.univ.erase j)
      (fun k _ => norm_nonneg (F k)))]
  calc
    _ ≤ ∑ _j : Fin m, ‖originProduct q a t‖/(1-R) := by
      apply Finset.sum_le_sum
      intro j _
      have hq2 : ‖q j‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
      apply (mul_le_of_le_one_left (Finset.prod_nonneg (s:=Finset.univ.erase j)
        (fun k _ => norm_nonneg (F k))) hq2).trans (prod j)
    _ = _ := by simp; ring

/-- The primitive test cut off at a fraction of the marked radius, with the
actual reciprocal drift and full product retained in all three terms. -/
theorem EndpointViolation.angular_fraction_test_cap {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    {R : ℝ} (ha : a ≤ R) (hR : R≤1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {H : ℝ} (hH0 : 0≤H) (hH1 : H≤1) :
    let q := reciprocalFamily a ζ
    let X := (m:ℝ)*a^2
    1 ≤ ‖originProduct q a H‖
      + ‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))
      + X/(1-R)*(∫ t in (0:ℝ)..H, t*‖originProduct q a t‖) := by
  let q := reciprocalFamily a ζ
  let f (t : ℝ) := ‖originProduct q a t‖
  let h := a*H
  let ε := a*(1-H)
  have ha0 := v.radius_pos.le
  have h0 : 0 ≤ h := mul_nonneg ha0 hH0
  have he0 : 0 ≤ ε := mul_nonneg ha0 (sub_nonneg.mpr hH1)
  have hea : ε ≤ a := mul_le_of_le_one_right ha0 (by linarith)
  have heq : a-h=ε := by dsimp [h,ε]; ring
  have hq j : ‖q j‖ ≤ 1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hd := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hd.le)
  have hN : ‖(ε:ℂ)‖=ε := by simp [Real.norm_of_nonneg he0]
  have hQ := v.unmarked_gaussian hm (by linarith) (ε:ℂ) (by rw [hN]; linarith)
  rw [hN] at hQ
  have hM : ‖(rootPoly z).eval ((a-h:ℝ):ℂ)‖ ≤ a*Real.exp (1+(m:ℝ)*ε^2/2) := by
    rw [heq,rootPoly,←Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)]
    change ‖((X-C (z i))*unmarkedPolynomial z i).eval (ε:ℂ)‖ ≤ _
    rw [eval_mul,eval_sub,eval_X,eval_C,v.mark_eq,←Complex.ofReal_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonpos (by linarith : ε-a≤0)]
    exact mul_le_mul (by linarith) (hQ.trans (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _) ha0
  have hraw := v.shifted_primitive_weighted (by omega : 0<m) ζ hζ h0 hM
  have hF (t : ℝ) : originProduct q h t = originProduct q a (H*t) := by
    simp only [originProduct,QuadraticTangZhang.originProduct,h,Complex.ofReal_mul,mul_assoc]
  have hD (t : ℝ) : directMajorant q h t = directMajorant q a (H*t) := by
    simp only [directMajorant,h,Complex.ofReal_mul,mul_assoc]
  have hf : Continuous f := by dsimp [f,originProduct,QuadraticTangZhang.originProduct]; fun_prop
  have hc : Continuous (fun t : ℝ => t*directMajorant q h t) := by dsimp [directMajorant]; fun_prop
  have hd : Continuous (fun t : ℝ => ((m:ℝ)/(1-R))*(t*f (H*t))) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1)
    (by norm_num) (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _) (fun t ht => by
      rw [hD]
      have hu := angular_omission q hq ha0 ha hR (mul_nonneg hH0 ht.1)
        (mul_le_one₀ hH1 ht.1 ht.2)
      change _ ≤ _* (t*‖originProduct q a (H*t)‖)
      nlinarith only [mul_le_mul_of_nonneg_left hu ht.1])
  rw [intervalIntegral.integral_const_mul] at hi
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) (fun t : ℝ => t*f t) H
  simp only [smul_eq_mul,mul_one,mul_zero,mul_assoc,intervalIntegral.integral_const_mul] at hs
  have rem := mul_le_mul_of_nonneg_left hi (sq_nonneg h)
  have hrem : h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) ≤
      (m:ℝ)*a^2/(1-R)*(∫ t in (0:ℝ)..H,t*f t) := by
    apply rem.trans_eq
    rw [← hs]; dsimp only [h]; ring
  change 1 ≤ ‖originProduct q h 1‖+‖mean q‖*(a*Real.exp (1+(m:ℝ)*ε^2/2))+
    h^2*(∫ t in (0:ℝ)..1,t*directMajorant q h t) at hraw
  rw [hF,mul_one] at hraw
  exact hraw.trans (add_le_add le_rfl hrem)

theorem EndpointViolation.angular_fraction_test {m : ℕ} (hm : 148 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/1000) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {H : ℝ} (hH0 : 0≤H) (hH1 : H≤1) :
    let q := reciprocalFamily a ζ
    let X := (m:ℝ)*a^2
    1 ≤ ‖originProduct q a H‖
      + ‖mean q‖*(a*Real.exp (1+(m:ℝ)*(a*(1-H))^2/2))
      + X/(999/1000)*(∫ t in (0:ℝ)..H, t*‖originProduct q a t‖) := by
  simpa only [show (1:ℝ)-1/1000=999/1000 by norm_num] using v.angular_fraction_test_cap hm ha (by norm_num) ζ hζ hH0 hH1

end Borcea
