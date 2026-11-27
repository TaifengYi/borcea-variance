import Borcea.EndpointUniformNearEquality

namespace Borcea
open BorceaVariance

private theorem centered_gap_weighted {m : ℕ} (hm : 0 < m)
    (a : ℝ) (ζ : Fin m → ℂ) (hne : ∀ j, (a:ℂ)-ζ j ≠ 0)
    (b : ℂ) (hcent : (∑ j, ζ j) = (m:ℂ)*b) :
    let q := reciprocalFamily a ζ
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤
      (11/10)*secondMoment ζ*centeredVariance q + 11*‖b‖^2*‖mean q‖^2 := by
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
  have hcross := sq_nonneg (‖U‖-10*‖V‖)
  rw [he,norm_mul,Complex.norm_natCast,norm_sub_rev] at hh
  rw [hV] at hh hcross
  change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (Nat.cast_pos.mpr hm : (0:ℝ)<m))).mp
  nlinarith only [hh,hcross,hcs]

private theorem joint_gap_twentieth {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hM : 19/20 ≤ ∏ j,‖z j‖) (hm299 : 299≤m) :
    let q := reciprocalFamily a ζ
    ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ (5/2)*(1-(∏ j, ‖z j‖)*‖mean q‖) := by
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
  have hcov := centered_gap_weighted hm a ζ (fun j => norm_pos_iff.mp (zero_lt_one.trans (hfar j))) b hcent
  change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ (11/10)*secondMoment ζ*centeredVariance q+11*‖b‖^2*‖mean q‖^2 at hcov
  have hcz := critical_convex_average (by omega : 2 ≤ m+1) z
    ((convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ))).pow (fun _ _ => norm_nonneg _) 2)
    (fun _ => Set.mem_univ _) (Set.mem_univ _) (by simp)
  let ω := (∑ j,|‖z j‖-1|)/((m+1:ℕ):ℝ)
  have homega : ω^2 ≤ (1/64)*(1-M) := by
    have h := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖)
      (fun j => norm_nonneg _) v.total
    change M^2 ≤ Real.exp (-((m+1:ℕ):ℝ)*ω^2/2) at h
    rw [show -((m+1:ℕ):ℝ)*ω^2/2 = -(((m+1:ℕ):ℝ)*ω^2/2) by ring,Real.exp_neg,
      ←one_div,le_div_iff₀ (Real.exp_pos _)] at h
    have he := Real.add_one_le_exp (((m+1:ℕ):ℝ)*ω^2/2)
    have hnR : 300 ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast (show 300≤m+1 by omega)
    have hM2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤19/20) hM 2
    change (19/20:ℝ)^2 ≤ M^2 at hM2
    have hprod := mul_le_mul hM2 hnR (by norm_num) (sq_nonneg _)
    nlinarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg M),
      mul_le_mul_of_nonneg_right hprod (sq_nonneg ω),sq_nonneg (M-1),sq_nonneg ω]
  have hradius (j : Fin (m+1)) : ‖z j‖ ≤ 2 := by
    have h := unmarked_product_exterior (by omega : 2≤m+1) z j 0 (by simpa using v.total)
    simp only [dist_zero_right] at h
    have hprod := Finset.mul_prod_erase Finset.univ (fun k => ‖z k‖) (Finset.mem_univ j)
    have hraw := (hprod ▸ mul_le_mul_of_nonneg_left h (norm_nonneg (z j)))
    rw [show 1-‖z j‖ = -(‖z j‖-1) by ring,Real.exp_neg,←div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)] at hraw
    by_contra! hbig
    have he := Real.quadratic_le_exp_of_nonneg (show 0≤‖z j‖-1 by linarith)
    nlinarith only [he,hraw,mul_le_mul_of_nonneg_right hM (Real.exp_pos (‖z j‖-1)).le,
      hbig,sq_nonneg (‖z j‖-2)]
  have home : ω ≤ 1/32 := by
    change 19/20 ≤ M at hM
    nlinarith only [homega,hM,sq_nonneg (ω-1/32)]
  have hp (j : Fin (m+1)) : ‖z j‖^2 ≤ 2*‖z j‖-1 + |‖z j‖-1| := by
    rcases le_total (‖z j‖-1) 0 with h | h
    · rw [abs_of_nonpos h]
      nlinarith only [mul_nonneg (norm_nonneg (z j)) (neg_nonneg.mpr h)]
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg h (sub_nonneg.mpr (hradius j))]
  have hordinary := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hp j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,v.total,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hordinary
  have home' := (div_le_iff₀ (show (0:ℝ)<((m+1:ℕ):ℝ) by positivity)).mp home
  rw [← hζ] at hcz
  simp only [Pi.pow_apply,Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hcz
  have hcrit : secondMoment ζ ≤ 33/32 := by
    change (∑ j, Complex.normSq (ζ j))/(m:ℝ) ≤ _
    simp only [Complex.normSq_eq_norm_sq]
    apply hcz.trans
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast at home' hordinary ⊢
    linarith only [home',hordinary]
  have hb : ‖b‖^2 ≤ (1/64)*(1-M) := by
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
  change ‖(1:ℂ)-(a:ℂ)*mean q‖^2 ≤ (5/2)*(1-M*‖mean q‖)
  nlinarith only [hcov,mul_le_mul_of_nonneg_right hcrit (centeredVariance_nonneg hm q),
    mul_le_of_le_one_right (sq_nonneg ‖b‖) hr2,hb,
    hv,hmM,hmr,show 0 ≤ 1-M*‖mean q‖ by linarith only [hmM,hM1]]

theorem EndpointViolation.joint_deficit_gt_twentieth {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    (1/20:ℝ) < 1-(∏ j, ‖z j‖)*‖mean (reciprocalFamily a ζ)‖ := by
  let M := ∏ j, ‖z j‖
  let q := reciprocalFamily a ζ
  let r := ‖mean q‖
  let vq := centeredVariance q
  let δ := 1-M*r
  let D := ‖(1:ℂ)-(a:ℂ)*mean q‖
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs : secondMoment q < 1 := secondMoment_reciprocal_lt_one hm0 a ζ hfar
  have hr : r < 1 := by
    have hh : r^2 ≤ secondMoment q := sub_nonneg.mp (centeredVariance_nonneg hm0 q)
    nlinarith only [hh,hs,sq_nonneg (r-1)]
  have hr0 : 0 ≤ r := norm_nonneg _
  have hv0 : 0 ≤ vq := centeredVariance_nonneg hm0 q
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun j _ => norm_nonneg _
  have hM1 : M ≤ 1 := by
    have h := prod_le_mean_pow Finset.univ (fun j => ‖z j‖) (by simp) (fun j _ => norm_nonneg _)
    simpa [M,v.total,show (m:ℝ)+1 ≠ 0 by positivity] using h
  have hMr := mul_le_of_le_one_left hr0 hM1
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hv : vq ≤ 2*δ := by
    change secondMoment q-r^2 ≤ 2*(1-M*r)
    nlinarith only [hs,sq_nonneg (1-r),hMr]
  change 1/20 < δ
  by_contra! hδ
  have hM : 19/20 ≤ M := by dsimp [δ] at hδ; linarith [mul_le_of_le_one_right hM0 hr.le]
  have hDsq : D^2 ≤ (5/2)*δ := joint_gap_twentieth hm0 v ζ hζ hM hm
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD : D ≤ 9/25 := by nlinarith only [hDsq,hδ,sq_nonneg (D-9/25)]
  have hden1 : 0 < 1-D := by linarith
  have hratio : (23/50)/(1-D) ≤ 23/32 := (div_le_iff₀ hden1).mpr (by linarith)
  have ha0 := v.radius_pos.le
  have har : a*r ≤ 34/25 := by
    have hh := norm_sub_norm_le ((a:ℂ)*mean q) (1:ℂ)
    rw [norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha0,norm_one] at hh
    change a*r-1 ≤ D at hh
    linarith
  have ha15 : a ≤ 36/25 := by
    have hrlo : 19/20 ≤ r := by dsimp [δ] at hδ; linarith
    linarith only [har,mul_le_mul_of_nonneg_left hrlo ha0]
  have hbv : a^2*vq ≤ (23/50:ℝ)^2 := by
    have hA := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 ha15 2) hv0
    nlinarith only [hA,hv,hδ]
  have hsumb := FiniteExclusions.centered_coefficient_sum_bound hm2 ha0 hv0 (by norm_num : (0:ℝ) ≤ 23/50)
    hbv hD0 (by linarith : D<1) (by linarith : (23/50)/(1-D)<1)
  have hC := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl M)
  have hcore : ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ M*r := by
    apply hC.trans
    exact mul_le_of_le_one_right (mul_nonneg hM0 hr0)
      (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs.le))
  have htest := coefficient_integral_test hm0 q ha0 _
    (physical_origin_identity z i v.mark_eq v.simple ζ hζ) hcore (le_refl D)
  let den := ((m:ℝ)-1)*(1-D)^3*(1-(23/50)/(1-D))^2
  have hden : 6 ≤ den := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤16/25) (by linarith : 16/25 ≤ 1-D) 3
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/32) (by linarith : 9/32 ≤ 1-(23/50)/(1-D)) 2
    have hh := mul_le_mul h1 h2 (by norm_num) (pow_nonneg hden1.le 3)
    have hm' : (298:ℝ)≤(m:ℝ)-1 := by linarith
    have h3 := mul_le_mul hm' hh (by norm_num) (by linarith)
    dsimp only [den]; nlinarith only [h3]
  have hdenpos : 0 < den := by linarith
  have hp : D^(m+1) ≤ δ/25 := by
    rw [show m+1 = 2+(m-1) by omega,pow_add]
    have hp1 := (pow_le_pow_left₀ hD0 hD (m-1)).trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/25) (by norm_num) (show 5 ≤ m-1 by omega))
    nlinarith only [hδ0,mul_le_mul hDsq hp1 (pow_nonneg hD0 _) (by positivity : 0 ≤ (5/2)*δ)]
  have herr : a*r*(a^2*vq/den) ≤ (19/20)*δ := by
    rw [←mul_div_assoc,div_le_iff₀ hdenpos]
    have haa := pow_le_pow_left₀ ha0 ha15 2
    have he := mul_le_mul har (mul_le_mul haa hv hv0 (by norm_num)) (mul_nonneg (sq_nonneg a) hv0) (by norm_num)
    have hbig := hden
    linarith only [he,mul_le_mul_of_nonneg_right hbig hδ0.le,hδ0]
  have he := (mul_le_mul_of_nonneg_left hsumb (mul_nonneg ha0 hr0)).trans herr
  change 1 ≤ M*r + D^(m+1) + _ at htest
  dsimp only [δ] at hp he hδ0
  linarith only [htest,hp,he,hδ0]


end Borcea
