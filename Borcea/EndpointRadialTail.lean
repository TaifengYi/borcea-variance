import Borcea.EndpointUniformCompact

namespace Borcea
open BorceaVariance

/-- The positive part of the radius excess is convex. Its critical average
is bounded by one half of the ordinary mean absolute radial deviation. -/
theorem EndpointViolation.factor_le_root_mass_radial {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ Real.sqrt (secondMoment q) +
      ((∑ j, |‖z j‖-1|)/((m:ℝ)+1))/2 := by
  let q := reciprocalFamily a ζ
  let F (w : ℂ) := max (‖w‖-1) 0
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hF : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy u v hu hv huv
    have hnorm := (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ))).2 hx hy hu hv huv
    change ‖u • x+v • y‖ ≤ u*‖x‖ + v*‖y‖ at hnorm
    change max (‖u • x+v • y‖-1) 0 ≤ u*F x+v*F y
    apply max_le
    · nlinarith only [hnorm,huv,mul_le_mul_of_nonneg_left (show ‖x‖-1 ≤ F x from le_max_left _ _) hu,
        mul_le_mul_of_nonneg_left (show ‖y‖-1 ≤ F y from le_max_left _ _) hv]
    · exact add_nonneg (mul_nonneg hu (le_max_right _ _)) (mul_nonneg hv (le_max_right _ _))
  have hcrit := critical_convex_average (by omega : 2 ≤ m+1) z hF (fun _ => Set.mem_univ _)
    (Set.mem_univ _) (by norm_num [F])
  rw [← hζ] at hcrit
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hcrit
  have hsumF : 2*(∑ j,F (z j)) = ∑ j,|‖z j‖-1| := by
    have hpt (j : Fin (m+1)) : 2*F (z j) = |‖z j‖-1| + (‖z j‖-1) := by
      dsimp [F]
      rcases le_total (‖z j‖-1) 0 with h | h
      · rw [max_eq_right h,abs_of_nonpos h]; ring
      · rw [max_eq_left h,abs_of_nonneg h]; ring
    rw [Finset.mul_sum]
    simp_rw [hpt]
    simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,v.total]
  have hfar (j : Fin m) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hqu (j : Fin m) : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv,inv_le_one₀ (by linarith [hfar j])]
    exact hfar j
  have hne j : (a:ℂ)-ζ j ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hfar j)).ne'
  have he j : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
    linear_combination reciprocal_product_identity a ζ hne j
  have hfac : (m:ℝ)*factorMean q a 1 = ∑ j, ‖ζ j‖*‖q j‖ := by
    simp only [factorMean,Complex.ofReal_one,mul_one,he,norm_neg,norm_mul,mul_div_cancel₀ _ hmR.ne']
  have hterm j : ‖ζ j‖*‖q j‖ ≤ ‖q j‖+F (ζ j) := by
    have hf : 0 ≤ F (ζ j) := le_max_right _ _
    have hu : ‖ζ j‖-1 ≤ F (ζ j) := le_max_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg (q j)),mul_le_of_le_one_right hf (hqu j)]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) fun j _ => hterm j
  rw [Finset.sum_add_distrib,←hfac] at htotal
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ)) (fun j => ‖q j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,sum_sq_eq_card_mul_secondMoment hm] at hcs
  have hs0 := QuadraticTangZhang.secondMoment_nonneg q
  have hmean : ∑ j, ‖q j‖ ≤ (m:ℝ)*Real.sqrt (secondMoment q) := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hs0]
    nlinarith only [hcs]
  have heF : (∑ j,F (z j))/((m:ℝ)+1) = ((∑ j,|‖z j‖-1|)/((m:ℝ)+1))/2 := by
    rw [← hsumF]; ring
  rw [heF,div_le_iff₀ hmR] at hcrit
  change factorMean q a 1 ≤ _
  apply (mul_le_mul_iff_right₀ hmR).mp
  nlinarith only [hmean,htotal,hcrit]

open scoped ComplexConjugate

/-- The reciprocal mean follows a times the reciprocal mass when both the
ordinary radial deviation and the endpoint factor deficit are small. -/
theorem EndpointViolation.reciprocal_mean_mass_error {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ‖((a*secondMoment q:ℝ):ℂ)-mean q‖ ≤
      (∑ j,|‖z j‖-1|)/((m:ℝ)+1)+2*(1-factorMean q a 1) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let b := (∑ j,z j)/((m:ℂ)+1)
  let c (j : Fin m) := ((‖q j‖^2:ℝ):ℂ)
  let W := ∑ j, ζ j*(1-c j)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hfar j : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hqu j : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ (hfar j))
  have hq j : conj (q j) = ((a:ℂ)-ζ j)*c j := by
    dsimp [q,reciprocalFamily,c]
    rw [norm_inv]
    conv_lhs => rw [Complex.inv_def,map_mul]
    simp [Complex.normSq_eq_norm_sq,inv_pow]
  have hc : ∑ j, c j = (m:ℂ)*(s:ℂ) := by
    dsimp [c,s]
    exact_mod_cast sum_sq_eq_card_mul_secondMoment hm q
  have hsumq : ∑ j,conj (q j) = (m:ℂ)*conj (mean q) := by
    simpa using congrArg (starRingEnd ℂ) (sum_eq_card_mul_mean hm q)
  have hcent : ∑ j,ζ j = (m:ℂ)*b := by
    dsimp [b]; field_simp
    linear_combination critical_centroid_sum hm z ζ hζ
  have hW : (m:ℂ)*(((a*s:ℝ):ℂ)-conj (mean q)) = (m:ℂ)*b-W := by
    simp_rw [hq,sub_mul] at hsumq
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hc] at hsumq
    dsimp [W]
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,hcent]
    push_cast
    linear_combination hsumq
  have hK (j) : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
    have hne k : (a:ℂ)-ζ k ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hfar k)).ne'
    linear_combination reciprocal_product_identity a ζ hne j
  have hfac : (m:ℝ)*factorMean q a 1 = ∑ j, ‖ζ j‖*‖q j‖ := by
    simp only [factorMean,Complex.ofReal_one,mul_one,hK,norm_neg,norm_mul,mul_div_cancel₀ _ hmR.ne']
  have htr := critical_convex_average (by omega : 2≤m+1) z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [v.total,div_self (by positivity),←hζ] at htr
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
    List.map_ofFn,List.sum_ofFn,Function.comp_def] at htr
  have htrace := (div_le_one hmR).mp htr
  have hterm (j) : ‖ζ j*(1-c j)‖ ≤ 2*‖ζ j‖-2*(‖ζ j‖*‖q j‖) := by
    have hh := pow_le_pow_left₀ (norm_nonneg (q j)) (hqu j) 2
    rw [norm_mul,show 1-c j=((1-‖q j‖^2:ℝ):ℂ) by simp [c],Complex.norm_real,
      Real.norm_of_nonneg (by simpa using sub_nonneg.mpr hh)]
    nlinarith only [mul_nonneg (norm_nonneg (ζ j)) (sq_nonneg (1-‖q j‖))]
  have hWb := (norm_sum_le _ _).trans (Finset.sum_le_sum (s:=Finset.univ) fun j _ => hterm j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←hfac] at hWb
  have hh := norm_sub_le ((m:ℂ)*b) W
  rw [←hW,norm_mul,norm_mul,Complex.norm_natCast] at hh
  have hcn : ‖((a*s:ℝ):ℂ)-conj (mean q)‖ = ‖((a*s:ℝ):ℂ)-mean q‖ := by
    simpa only [map_sub,Complex.conj_ofReal] using Complex.norm_conj (((a*s:ℝ):ℂ)-mean q)
  rw [hcn] at hh
  have hb : ‖b‖ ≤ (∑ j,|‖z j‖-1|)/((m:ℝ)+1) := by
    rw [show b=_ from rfl,norm_div,show ‖(m:ℂ)+1‖ = (m:ℝ)+1 by
      simpa using Complex.norm_natCast (m+1)]
    exact div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) (by positivity)
  change ‖((a*s:ℝ):ℂ)-mean q‖ ≤ _
  apply (mul_le_mul_iff_right₀ hmR).mp
  change ‖W‖ ≤ _ at hWb
  nlinarith only [hWb,htrace,hh,mul_le_mul_of_nonneg_left hb hmR.le]

end Borcea
