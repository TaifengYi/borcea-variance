import Borcea.EndpointReduction
import Borcea.CriticalMoments
import BorceaVariance.Integral.Majorants

namespace Borcea
open BorceaVariance

/-- A multiplicative quadratic penalty valid even at a vanishing factor. -/
theorem endpoint_moderate_factor {x : ℝ} (hx : 0 ≤ x) (h7 : x ≤ 7) :
    x ≤ Real.exp (x-1-(x-1)^2/16) := by
  let y := Real.sqrt x
  have h0 : 0 ≤ y := Real.sqrt_nonneg _
  have h3 : y ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h2 : y^2=x := Real.sq_sqrt hx
  have hy : y ≤ Real.exp (y-1) := by linarith [Real.add_one_le_exp (y-1)]
  have hsq := pow_le_pow_left₀ h0 hy 2
  rw [← Real.exp_nat_mul,h2] at hsq
  apply hsq.trans (Real.exp_le_exp.mpr ?_)
  have hscale : (y+1)^2 ≤ 16 := by nlinarith [mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ y+5 by linarith)]
  have hp := mul_le_mul_of_nonneg_left hscale (sq_nonneg (y-1))
  rw [← h2]
  norm_num
  nlinarith only [hp]

/-- The logarithmic penalty controls a whole product along the median segment.
Here X is the sum of real reciprocal parts and W the sum of their squared norms.
Unlike taking logarithms of the product, this handles an exact zero factor. -/
theorem middle_segment_decay {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (hu6 : u ≤ 6)
    (hmean : ∑ j, ‖1-(u:ℂ)*q j‖ ≤ m) :
    ‖∏ j, (1-(u:ℂ)*q j)‖ ≤
      Real.exp (-(u^2*(∑ j,‖q j‖^2)-2*u*∑ j,(q j).re)/16) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  have hmax j : f j ≤ 7 := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    linarith [mul_le_of_le_one_right hu (hq j)]
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have diff (j : Fin m) : f j - 1 - (f j-1)^2/16 =
      (9/8)*(f j-1) - (u^2*‖q j‖^2-2*u*(q j).re)/16 := by linarith only [sq j]
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg (1-(u:ℂ)*q j))
    (fun j _ => endpoint_moderate_factor (norm_nonneg _) (hmax j))
  rw [norm_prod]
  change (∏ j,f j) ≤ _
  apply h.trans
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  change (∑ j,(f j-1-(f j-1)^2/16)) ≤ _
  simp only [diff,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change ∑ j,f j ≤ (m:ℝ) at hmean
  linarith only [hmean]

/-- First-moment majorization of the critical points controls every point
between the mark and the normalized geometric median. -/
theorem EndpointViolation.segment_factor_budget {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {u : ℝ} (hu : 0≤u) (hua : u≤a) :
    ∑ j, ‖1-(u:ℂ)*reciprocalFamily a ζ j‖ ≤ m := by
  let q := reciprocalFamily a ζ
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hra := v.radius_pos
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hnorm := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),← hζ] at hnorm
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def] at hnorm
  have hqn j : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1; rw [norm_inv]
    exact inv_le_one_of_one_le₀ (hfar j).le
  have hfact j : 1-(a:ℂ)*q j = -(ζ j*q j) := by
    have hj := reciprocal_product_identity a ζ (fun k => norm_pos_iff.mp (zero_lt_one.trans (hfar k))) j
    dsimp only [q]; linear_combination hj
  have hendpoint : factorMean q a 1 ≤ 1 := by
    simp only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,hfact,norm_neg,norm_mul]
    exact (Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (norm_nonneg _) (hqn j))).trans
      ((div_le_one hmp).mp hnorm)
  have h := factorMean_linear_majorant hm q a hendpoint (div_nonneg hu hra.le) ((div_le_one hra).mpr hua)
  have id : (a:ℂ)*((u/a:ℝ):ℂ)=(u:ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hra.ne']
  simp only [factorMean,id,sub_self,zero_mul,sub_zero,div_le_one hmp] at h
  exact h

/-- The actual derivative product decays exponentially in its squared reciprocal
mass on the entire part of the median segment past radius 9/50, for low drift. -/
theorem EndpointViolation.middle_low_drift_tail {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (∑ j,(reciprocalFamily a ζ j).re) ≤ (9/200)*(∑ j, ‖reciprocalFamily a ζ j‖^2))
    {u : ℝ} (hu : 9/50 ≤ u) (hua : u ≤ a) :
    ‖∏ j, (1-(u:ℂ)*reciprocalFamily a ζ j)‖ ≤
      Real.exp (-(∑ j, ‖reciprocalFamily a ζ j‖^2)/1000) := by
  let q := reciprocalFamily a ζ
  have hqn j : ‖q j‖ ≤ 1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    have hfar := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hfar.le)
  have h0 : 0 ≤ u := by linarith
  apply (middle_segment_decay q hqn h0 (hua.trans ha)
    (v.segment_factor_budget hm ζ hζ h0 hua)).trans
  apply Real.exp_le_exp.mpr
  let W := ∑ j, ‖q j‖^2
  let X := ∑ j, (q j).re
  change X ≤ 9/200*W at hd
  change -(u^2*W-2*u*X)/16 ≤ -W/1000
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : 16/1000 ≤ u*(u-9/100) := by
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu) (show 0≤u+9/100 by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hd h0,mul_le_mul_of_nonneg_right hs hW]

end Borcea
