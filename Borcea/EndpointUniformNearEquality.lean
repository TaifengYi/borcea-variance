import Borcea.EndpointUniformMedian

namespace Borcea
open BorceaVariance

/-- In a strict endpoint violation the loss in the ordinary product times
the mean reciprocal modulus has an absolute positive lower bound. -/
theorem EndpointViolation.joint_deficit_gt_hundredth {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    (1/100:ℝ) < 1-(∏ j, ‖z j‖)*‖mean (reciprocalFamily a ζ)‖ := by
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
  change 1/100 < δ
  by_contra! hδ
  have hM : 99/100 ≤ M := by dsimp [δ] at hδ; linarith [mul_le_of_le_one_right hM0 hr.le]
  have hDsq : D^2 ≤ (25/4)*δ := v.joint_gap_near_one hm ζ hζ hM
  have hD0 : 0 ≤ D := norm_nonneg _
  have hD : D ≤ 1/4 := by nlinarith only [hDsq,hδ,sq_nonneg (D-1/4)]
  have hden1 : 0 < 1-D := by linarith
  have hratio : (1/4)/(1-D) ≤ 1/2 := (div_le_iff₀ hden1).mpr (by linarith)
  have ha0 := v.radius_pos.le
  have har : a*r ≤ 5/4 := by
    have hh := norm_sub_norm_le ((a:ℂ)*mean q) (1:ℂ)
    rw [norm_sub_rev,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha0,norm_one] at hh
    change a*r-1 ≤ D at hh
    linarith
  have ha15 : a ≤ 3/2 := by
    have hrlo : 15/16 ≤ r := by dsimp [δ] at hδ; linarith
    linarith only [har,mul_le_mul_of_nonneg_left hrlo ha0]
  have hbv : a^2*vq ≤ (1/4:ℝ)^2 := by
    have hA := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 ha15 2) hv0
    nlinarith only [hA,hv,hδ]
  have hsumb := FiniteExclusions.centered_coefficient_sum_bound hm2 ha0 hv0 (by norm_num : (0:ℝ) ≤ 1/4)
    hbv hD0 (by linarith : D<1) (by linarith : (1/4)/(1-D)<1)
  have hC := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl M)
  have hcore : ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ M*r := by
    apply hC.trans
    exact mul_le_of_le_one_right (mul_nonneg hM0 hr0)
      (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs.le))
  have htest := coefficient_integral_test hm0 q ha0 _
    (physical_origin_identity z i v.mark_eq v.simple ζ hζ) hcore (le_refl D)
  let den := ((m:ℝ)-1)*(1-D)^3*(1-(1/4)/(1-D))^2
  have hden : (m:ℝ)-1 ≤ 16*den := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) (by linarith : 3/4 ≤ 1-D) 3
    have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith : 1/2 ≤ 1-(1/4)/(1-D)) 2
    have h3 := mul_le_mul h1 h2 (by norm_num) (pow_nonneg hden1.le 3)
    have hh := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (m:ℝ)-1 by linarith)
    dsimp [den]; nlinarith only [hh,hmR]
  have hdenpos : 0 < den := by linarith
  have hp : D^(m+1) ≤ δ/4 := by
    rw [show m+1 = 2+(m-1) by omega,pow_add]
    have hp1 := (pow_le_pow_left₀ hD0 hD (m-1)).trans
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (show 4 ≤ m-1 by omega))
    nlinarith only [hδ0,mul_le_mul hDsq hp1 (pow_nonneg hD0 _) (by positivity : 0 ≤ (25/4)*δ)]
  have herr : a*r*(a^2*vq/den) ≤ δ/2 := by
    rw [←mul_div_assoc,div_le_iff₀ hdenpos]
    have haa := pow_le_pow_left₀ ha0 ha15 2
    have he := mul_le_mul har (mul_le_mul haa hv hv0 (by norm_num)) (mul_nonneg (sq_nonneg a) hv0) (by norm_num)
    have hbig : 12 ≤ den := by linarith only [hmR,hden]
    linarith only [he,mul_le_mul_of_nonneg_right hbig hδ0.le,hδ0]
  have he := (mul_le_mul_of_nonneg_left hsumb (mul_nonneg ha0 hr0)).trans herr
  change 1 ≤ M*r + D^(m+1) + _ at htest
  dsimp only [δ] at hp he hδ0
  linarith only [htest,hp,he,hδ0]

theorem EndpointViolation.joint_deficit_gt {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    (1/4096:ℝ) < 1-(∏ j, ‖z j‖)*‖mean (reciprocalFamily a ζ)‖ := by
  exact (by norm_num : (1:ℝ)/4096 ≤ 1/100).trans_lt (v.joint_deficit_gt_hundredth hm ζ hζ)

end Borcea
