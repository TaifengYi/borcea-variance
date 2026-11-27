import Borcea.EndpointBridgeMedian
import Borcea.CentroidCoefficientClosure
import Mathlib.Analysis.Convex.Mul

namespace Borcea
open BorceaVariance

private theorem radius_le_of_quadratic {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (v : EndpointViolation z i a)
    {R P : ℝ} (hR : 1 ≤ R) (hP : 0 ≤ P) (hM : P ≤ ∏ j, ‖z j‖)
    (hs : ∀ x : ℝ, R < x → x < P*(1+(x-1)+(x-1)^2/2)) (j : Fin n) : ‖z j‖ ≤ R := by
  classical
  have h := unmarked_product_exterior hn z j 0 (by simpa using v.total)
  simp only [dist_zero_right] at h
  have hprod := Finset.mul_prod_erase Finset.univ (fun k => ‖z k‖) (Finset.mem_univ j)
  have hraw := (hprod ▸ mul_le_mul_of_nonneg_left h (norm_nonneg (z j)))
  have heq : 1-‖z j‖ = -(‖z j‖-1) := by ring
  rw [heq,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hraw
  by_contra! hbig
  have hex := Real.quadratic_le_exp_of_nonneg (show 0 ≤ ‖z j‖-1 by linarith)
  linarith only [hraw,mul_le_mul_of_nonneg_right hM (Real.exp_pos (‖z j‖-1)).le,
    mul_le_mul_of_nonneg_left hex hP,hs _ hbig]

/-- A lower bound for the ordinary product bounds the radius of every root. -/
theorem EndpointViolation.radius_le_eight_of_product {n : ℕ} (hn : 2 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (v : EndpointViolation z i a)
    (hM : 1/2 ≤ ∏ j, ‖z j‖) (j : Fin n) : ‖z j‖ ≤ 8 := by
  apply radius_le_of_quadratic hn v (by norm_num) (by norm_num) hM _ j
  intro x hx
  nlinarith only [hx,sq_nonneg (x-8)]

private theorem centered_gap_sq {m : ℕ} (hm : 0 < m)
    (a : ℝ) (ζ : Fin m → ℂ) (hne : ∀ j, (a:ℂ)-ζ j ≠ 0)
    (b : ℂ) (hcent : (∑ j, ζ j) = (m:ℂ)*b) :
    let q := reciprocalFamily a ζ
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤
      2*secondMoment ζ*centeredVariance q + 2*‖b‖^2*‖mean q‖^2 := by
  let q := reciprocalFamily a ζ
  let U := ∑ j, ζ j*(q j-mean q)
  let V := (m:ℂ)*b*mean q
  have he : U+V = (m:ℂ)*((a:ℂ)*mean q-1) := by
    dsimp only [U,V,q]
    simp_rw [mul_sub,reciprocal_product_identity a ζ hne]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hcent, sum_eq_card_mul_mean hm]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  have hcs := complex_cauchy Finset.univ ζ (fun j => q j-mean q)
  rw [sum_sq_eq_card_mul_secondMoment hm, centered_variance_sum hm] at hcs
  change ‖U‖^2 ≤ _ at hcs
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
  have hV : ‖V‖ = (m:ℝ)*‖b‖*‖mean q‖ := by simp [V]
  have hcross := sq_nonneg (‖U‖-‖V‖)
  rw [he,norm_mul,Complex.norm_natCast,norm_sub_rev] at hh
  rw [hV] at hh hcross
  change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m))).mp
  nlinarith only [hh,hcross,hcs]

private theorem joint_gap_of_bounds {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hradius : ∀ j, ‖z j‖ ≤ R)
    (homega : ((∑ j,|‖z j‖-1|)/((m+1:ℕ):ℝ))^2 ≤ C*(1-∏ j,‖z j‖)) :
    let q := reciprocalFamily a ζ
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ (4*R+2*C)*(1-(∏ j, ‖z j‖)*‖mean q‖) := by
  let M := ∏ j, ‖z j‖
  let q := reciprocalFamily a ζ
  let b := (∑ j,z j)/((m:ℂ)+1)
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs := secondMoment_reciprocal_lt_one hm a ζ hfar
  have hr : ‖mean q‖ ≤ 1 := QuadraticTangZhang.norm_meanComplex_le_one hm q hs.le
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hM1 : M ≤ 1 := by
    have h := prod_le_mean_pow Finset.univ (fun j => ‖z j‖) (by simp) (fun j _ => norm_nonneg _)
    simpa [M,v.total,show (m:ℝ)+1 ≠ 0 by positivity] using h
  have hcent : (∑ j, ζ j) = (m:ℂ)*b := by
    dsimp [b]; field_simp
    linear_combination critical_centroid_sum hm z ζ hζ
  have hcov := centered_gap_sq hm a ζ (fun j => norm_pos_iff.mp (zero_lt_one.trans (hfar j))) b hcent
  change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ 2*secondMoment ζ*centeredVariance q+2*‖b‖^2*‖mean q‖^2 at hcov
  have hcz := critical_convex_average (by omega : 2 ≤ m+1) z
    ((convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ))).pow (fun _ _ => norm_nonneg _) 2)
    (fun _ => Set.mem_univ _) (Set.mem_univ _) (by simp)
  have hordinary := Finset.sum_le_sum (s:=Finset.univ) (fun (j : Fin (m+1)) _ =>
    mul_le_mul_of_nonneg_right (hradius j) (norm_nonneg (z j)))
  simp only [←sq,← Finset.mul_sum,v.total] at hordinary
  rw [← hζ] at hcz
  simp only [Pi.pow_apply,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hcz
  have hcrit : secondMoment ζ ≤ R := by
    change (∑ j, Complex.normSq (ζ j))/(m:ℝ) ≤ _
    simp only [Complex.normSq_eq_norm_sq]
    apply hcz.trans
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using hordinary)
  have hb : ‖b‖^2 ≤ C*(1-M) := by
    have hbmean : ‖b‖ ≤ (∑ j, |‖z j‖-1|)/((m+1:ℕ):ℝ) := by
      have hmn : ‖(m:ℂ)+1‖ = ((m+1:ℕ):ℝ) := by simpa using Complex.norm_natCast (m+1)
      rw [show b=_ from rfl,norm_div,hmn]
      exact div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hbmean 2).trans homega
  have hv : centeredVariance q ≤ 2*(1-‖mean q‖) := by
    change secondMoment q-‖mean q‖^2 ≤ _
    change secondMoment q < 1 at hs
    nlinarith only [hs,sq_nonneg (1-‖mean q‖)]
  have hmM : M*‖mean q‖ ≤ M := mul_le_of_le_one_right hM0 hr
  have hmr : M*‖mean q‖ ≤ ‖mean q‖ := mul_le_of_le_one_left (norm_nonneg _) hM1
  have hr2 : ‖mean q‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) hr 2
  change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ (4*R+2*C)*(1-M*‖mean q‖)
  nlinarith only [hcov,mul_le_mul_of_nonneg_right hcrit (centeredVariance_nonneg hm q),
    mul_le_of_le_one_right (sq_nonneg ‖b‖) hr2,hb,
    mul_le_mul_of_nonneg_left hv hR,mul_le_mul_of_nonneg_left hmM hC,
    mul_le_mul_of_nonneg_left hmr hR]

/-- The centered reciprocal gap is linear in the loss of the joint product,
even when the median and the centroid differ. -/
theorem EndpointViolation.joint_deficit_gap {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hM : 1/2 ≤ ∏ j, ‖z j‖) :
    let q := reciprocalFamily a ζ
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ 64*(1-(∏ j, ‖z j‖)*‖mean q‖) := by
  convert joint_gap_of_bounds hm v ζ hζ (by norm_num : (0:ℝ)≤8) (by norm_num : (0:ℝ)≤16)
    (v.radius_le_eight_of_product (by omega) hM)
    (radial_dispersion_le_product_deficit (by omega) (fun j => ‖z j‖) (fun j => norm_nonneg _) v.total) using 1 <;> norm_num

/-- Near the maximum ordinary product, the mean square radial deviation is
bounded by the product loss divided by the degree. -/
theorem EndpointViolation.joint_gap_near_one {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hM : 99/100 ≤ ∏ j,‖z j‖) :
    let q := reciprocalFamily a ζ
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ (25/4)*(1-(∏ j,‖z j‖)*‖mean q‖) := by
  let M := ∏ j,‖z j‖
  let ω := (∑ j,|‖z j‖-1|)/((m+1:ℕ):ℝ)
  have hr : ∀ j, ‖z j‖ ≤ 3/2 := by
    apply radius_le_of_quadratic (by omega) v (by norm_num) (by norm_num) hM
    intro x hx
    nlinarith only [hx,sq_nonneg (x-3/2)]
  have hw : ω^2 ≤ (1/8)*(1-M) := by
    have h := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖)
      (fun j => norm_nonneg _) v.total
    change M^2 ≤ Real.exp (-((m+1:ℕ):ℝ)*ω^2/2) at h
    rw [show -((m+1:ℕ):ℝ)*ω^2/2 = -(((m+1:ℕ):ℝ)*ω^2/2) by ring,Real.exp_neg,
      ←one_div,le_div_iff₀ (Real.exp_pos _)] at h
    have he := Real.add_one_le_exp (((m+1:ℕ):ℝ)*ω^2/2)
    have hmR : 300 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 300≤m+1 by omega)
    have hM2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) hM 2
    change (99/100:ℝ)^2 ≤ M^2 at hM2
    have hprod := mul_le_mul hM2 hmR (by norm_num) (sq_nonneg _)
    nlinarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg M),
      mul_le_mul_of_nonneg_right hprod (sq_nonneg ω),sq_nonneg (M-1),sq_nonneg ω]
  convert joint_gap_of_bounds (by omega : 0<m) v ζ hζ (by norm_num : (0:ℝ)≤3/2)
    (by norm_num : (0:ℝ)≤1/8) hr hw using 1 <;> norm_num

end Borcea
