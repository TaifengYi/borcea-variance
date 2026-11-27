import Borcea.CentroidFactorGap
import Borcea.SignedCentroid
import Borcea.LargeAngularClosure
import Borcea.DirectPrimitive
import Borcea.CentroidUniformPrimitive
import Borcea.ExteriorIntegral

namespace Borcea

open BorceaVariance

/-- In median coordinates the first-degree term in the factor gap is the
real ordinary centroid. No centered moment of order greater than one is needed. -/
theorem EndpointViolation.factor_gap_centroid {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    a^2 * secondMoment q ≤ 2*a*((∑ j, z j).re / ((m:ℝ)+1)) +
      (4*a+2)*(1-factorMean q a 1) := by
  let q := reciprocalFamily a ζ
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have ha := v.radius_pos
  have hfar (j : Fin m) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hcent := congrArg Complex.re (critical_centroid_sum hm z ζ hζ)
  simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.natCast_re,
    Complex.natCast_im,Complex.one_re,Complex.one_im,zero_add,mul_zero,sub_zero] at hcent
  have hc : ∑ j, (ζ j).re = (m:ℝ)*((∑ j, z j).re / ((m:ℝ)+1)) := by
    rw [← Complex.re_sum,mul_div_assoc',eq_div_iff (by positivity)]
    linarith only [hcent]
  have normBudget := critical_convex_average (by omega : 2 ≤ m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),← hζ] at normBudget
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def] at normBudget
  have h₁ := (div_le_one hmR).mp normBudget
  have hpoint (j : Fin m) := centroid_factor_point a ha.le (ζ j) (hfar j)
  change ∀ j, a^2*‖q j‖^2 ≤ 2*a*(ζ j).re + 4*a*‖ζ j‖ + 2 - (4*a+2)*(‖ζ j‖*‖q j‖) at hpoint
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpoint j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_sq_eq_card_mul_secondMoment hm,hc] at h
  have hne j : (a:ℂ)-ζ j ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hfar j)).ne'
  have he j : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
    linear_combination reciprocal_product_identity a ζ hne j
  have hfac : (m:ℝ)*factorMean q a 1 = ∑ j, ‖ζ j‖*‖q j‖ := by
    simp only [factorMean,Complex.ofReal_one,mul_one,he,norm_neg,norm_mul,mul_div_cancel₀ _ hmR.ne']
  change a^2*secondMoment q ≤ _
  apply (mul_le_mul_iff_right₀ hmR).mp
  rw [← hfac] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*a by positivity)]

/-- If the ordinary radii have small mean absolute deviation from one,
the factor gap controls the reciprocal second moment in median coordinates. -/
theorem EndpointViolation.factor_gap_of_small_deviation {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hdev : (∑ j, |‖z j‖-1|)/((m:ℝ)+1) ≤ a*secondMoment (reciprocalFamily a ζ)/4) :
    a^2*secondMoment (reciprocalFamily a ζ) ≤
      (8*a+4)*(1-factorMean (reciprocalFamily a ζ) a 1) := by
  have hC := (Complex.re_le_norm (∑ j,z j)).trans (norm_sum_le_radial_deviation z v.median)
  have h := (div_le_div_of_nonneg_right hC (by positivity : 0 ≤ (m:ℝ)+1)).trans hdev
  have hg := v.factor_gap_centroid hm ζ hζ
  nlinarith only [hg,mul_le_mul_of_nonneg_left h v.radius_pos.le]

/-- The unit primitive at the median gives a necessary inequality in the
reciprocal mass whenever a factor gap has already been obtained. -/
theorem EndpointViolation.joint_mass_cap_of_factor_gap {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {C M : ℝ} (hC : 0 < C) (hM : ∏ j, ‖z j‖ ≤ M)
    (hgap : let q := reciprocalFamily a ζ
      a^2*secondMoment q ≤ C*(1-factorMean q a 1)) :
    let s := secondMoment (reciprocalFamily a ζ)
    (1-M*‖mean (reciprocalFamily a ζ)‖)*((m:ℝ)*(a^2*s))*s ≤ C*s+C^2 := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let K := factorMean q a 1
  let g := 1-K
  let Y := (m:ℝ)*(a^2*s)
  have ha := v.radius_pos
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hf (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs : s ≤ 1 := (secondMoment_reciprocal_lt_one hm a ζ hf).le
  have hfloor : 1/(1+a)^2 ≤ s := by
    have h := v.floor
    rw [← hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,← inv_pow] using h
  have hsp : 0 < s := (by positivity : 0 < 1/(1+a)^2).trans_le hfloor
  change a^2*s ≤ C*g at hgap
  have hg : 0 < g := pos_of_mul_pos_right ((by positivity : 0 < a^2*s).trans_le hgap) hC.le
  have hK : 0 ≤ K := factorMean_nonneg q a 1
  have hK1 : K < 1 := sub_pos.mp hg
  have hY : 0 < Y := by dsimp only [Y]; positivity
  have hM0 : 0 ≤ M := (Finset.prod_nonneg (fun _ _ => norm_nonneg _)).trans hM
  have test := FiniteExclusions.uniform_unit_product hm (le_refl m) z i v.mark_eq v.simple ζ hζ
    (fun j => (hf j).le) hK hK1 (le_refl K) hM hs
  have hmid : M*‖mean q‖*s^(m/2) ≤ M*‖mean q‖ :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ hsp.le hs)
  change 1 ≤ K^m+M*‖mean q‖*s^(m/2)+a^2/(((m:ℝ)+1)*g^2) at test
  have hpow : K^m*((m:ℝ)*g) ≤ 1 := by
    have he : K ≤ Real.exp (-g) := by dsimp only [g]; linarith [Real.add_one_le_exp (-(1-K))]
    have hh := pow_le_pow_left₀ hK he m
    rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hh
    have hl : (m:ℝ)*g ≤ Real.exp ((m:ℝ)*g) := by linarith [Real.add_one_le_exp ((m:ℝ)*g)]
    exact (mul_le_mul hh hl (by positivity) (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq
      (inv_mul_cancel₀ (Real.exp_pos _).ne')
  have hfirst : K^m*Y ≤ C := by
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap hmR.le) (pow_nonneg hK m)
    dsimp only [Y]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hpow hC.le]
  have hrem : a^2/(((m:ℝ)+1)*g^2)*(Y*s) ≤ C^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgap 2) hmR.le,
      sq_nonneg (C*g)]
  have ht : 1 ≤ K^m+M*‖mean q‖+a^2/(((m:ℝ)+1)*g^2) := by linarith only [test,hmid]
  change (1-M*‖mean q‖)*Y*s ≤ C*s+C^2
  nlinarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hY.le hsp.le),
    mul_le_mul_of_nonneg_right hfirst hsp.le,hrem]

/-- The unit primitive at the median gives a necessary inequality in the
reciprocal mass whenever a factor gap has already been obtained. -/
theorem EndpointViolation.mass_cap_of_factor_gap {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {C M : ℝ} (hC : 0 < C) (hM : ∏ j, ‖z j‖ ≤ M)
    (hgap : let q := reciprocalFamily a ζ
      a^2*secondMoment q ≤ C*(1-factorMean q a 1)) :
    let s := secondMoment (reciprocalFamily a ζ)
    (1-M)*((m:ℝ)*(a^2*s))*s ≤ C*s+C^2 := by
  let q := reciprocalFamily a ζ
  have hf (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hr := QuadraticTangZhang.norm_meanComplex_le_one hm q
    (secondMoment_reciprocal_lt_one hm a ζ hf).le
  have hM0 : 0 ≤ M := (Finset.prod_nonneg fun _ _ => norm_nonneg _).trans hM
  have h := v.joint_mass_cap_of_factor_gap hm ζ hζ hC hM hgap
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (mul_le_of_le_one_right hM0 hr) 1) (by positivity)) hs

end Borcea
