import Borcea.EndpointMiddleDeviation300

namespace Borcea
open BorceaVariance

/-- For n at least 50000 every mark in the radius-six disk has large radial deviation. -/
theorem EndpointViolation.six_deviation_gt_from_fifty_thousand {m : ℕ} (hm : 50000 ≤ m+1)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    a*secondMoment (reciprocalFamily a ζ)/4 < (∑ j, |‖z j‖-1|)/((m:ℝ)+1) := by
  by_cases ht : a ≤ 1/10
  · exact v.tenth_deviation_gt_from300 (by omega) ht ζ hζ
  by_cases hmid : 1/5 ≤ a ∧ a ≤ 17/20
  · exact v.fifth_to_seventeen_twentieths_deviation_from300 (by omega) hmid.1 hmid.2 ζ hζ
  by_cases houter : 33/20 ≤ a
  · exact v.outer_deviation_gt_from300 (by omega) houter hA ζ hζ
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := ‖mean q‖
  let M := ∏ j,‖z j‖
  let δ := 1-M*r
  let C := 8*a+4
  have hm0 : 0 < m := by omega
  have hmR : 49999 ≤ (m:ℝ) := by exact_mod_cast (show 49999 ≤ m by omega)
  have hap := v.radius_pos
  have hfar (j : Fin m) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hfloor : 1/(1+a)^2 ≤ s := by
    have h := v.floor
    rw [← hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,← inv_pow] using h
  have hfloor' := (div_le_iff₀ (by positivity : 0 < (1+a)^2)).mp hfloor
  have hsp : 0 < s := (by positivity : 0<1/(1+a)^2).trans_le hfloor
  have hC0 : 4 ≤ C := by dsimp [C]; linarith
  have hδ := v.joint_deficit_gt_hundredth (by omega) ζ hζ
  change 1/100 < δ at hδ
  by_contra! hdev
  have hcap := v.joint_mass_cap_of_factor_gap hm0 ζ hζ (show 0 < C by linarith) (le_refl M)
    (v.factor_gap_of_small_deviation hm0 ζ hζ hdev)
  change δ*((m:ℝ)*(a^2*s))*s ≤ C*s+C^2 at hcap
  have bound {T : ℝ} (hb : C ≤ T*(a*s)) : δ*(m:ℝ) ≤ (5/4)*T^2 := by
    have ht := pow_le_pow_left₀ (by linarith : 0 ≤ C) hb 2
    have hc := mul_le_of_le_one_right (by linarith : 0 ≤ C) hs
    have hc2 := mul_le_mul_of_nonneg_right hC0 (by linarith : 0 ≤ C)
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (mul_pos hap hsp))).mp
    nlinarith only [hcap,ht,hc,hc2]
  by_cases hinner : a ≤ 1/5
  · have hM : M ≤ 3/5 := by
      have h := unmarked_product_exterior (by omega : 2 ≤ m+1) z i 0 (by simpa using v.total)
      simp only [dist_zero_right] at h
      have hh := Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
      have he := (hh ▸ mul_le_mul_of_nonneg_left h (norm_nonneg (z i)))
      rw [v.mark_eq,Complex.norm_real,Real.norm_of_nonneg hap.le] at he
      have hex := (Real.exp_le_exp.mpr (show 1-a ≤ 1 by linarith)).trans Real.exp_one_lt_three.le
      exact he.trans ((mul_le_mul hinner hex (Real.exp_pos _).le (by norm_num)).trans (by norm_num))
    have hδlow : 2/5 ≤ δ := by
      have hr : r ≤ 1 := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs
      have h := mul_le_of_le_one_right (show 0≤M from Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hr
      dsimp [δ]; linarith only [h,hM]
    have hsL : 2/3 ≤ s := by
      apply le_trans _ hfloor
      rw [le_div_iff₀ (by positivity)]
      have hh := pow_le_pow_left₀ (by positivity : 0≤1+a) (by linarith : 1+a≤6/5) 2
      linarith
    have hT : C ≤ 84*(a*s) := by
      dsimp only [C]
      nlinarith only [hinner,le_of_not_ge ht,mul_le_mul_of_nonneg_left hsL hap.le]
    have hb := bound hT
    nlinarith only [hb,mul_le_mul hδlow hmR (by norm_num) (by linarith : 0≤δ)]
  have ha : 17/20 ≤ a := by by_contra! h; exact hmid ⟨le_of_not_ge hinner,h.le⟩
  by_cases hlow : 1/5 ≤ δ
  · have hB : C*(1+a)^2 ≤ 76*a := by
      dsimp only [C]
      have h2 := pow_le_pow_left₀ hap.le (le_of_not_ge houter) 2
      nlinarith only [mul_le_mul_of_nonneg_right h2 hap.le,
        mul_le_mul_of_nonneg_right (le_of_not_ge houter) hap.le,ha]
    have hT : C ≤ 76*(a*s) := by
      nlinarith only [mul_le_mul_of_nonneg_left hfloor' (by linarith : 0 ≤ C),
        mul_le_mul_of_nonneg_right hB hsp.le]
    have hb := bound hT
    nlinarith only [hb,mul_le_mul hlow hmR (by norm_num) (by linarith : 0≤δ)]
  · have hM1 : M ≤ 1 := by
      have h := prod_le_mean_pow Finset.univ (fun j => ‖z j‖) (by simp) (fun j _ => norm_nonneg _)
      simpa [M,v.total,show (m:ℝ)+1≠0 by positivity] using h
    have hr : 4/5 ≤ r := by
      have h := mul_le_of_le_one_left (show 0 ≤ r by exact norm_nonneg _) hM1
      dsimp only [δ] at hlow
      linarith
    have hv : r^2 ≤ s := sub_nonneg.mp (centeredVariance_nonneg hm0 q)
    have hsL : 16/25 ≤ s := by
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) hr 2,hv]
    have hT : C ≤ (199/10)*(a*s) := by
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_left hsL hap.le,ha]
    have hb := bound hT
    nlinarith only [hb,mul_le_mul hδ.le hmR (by norm_num) (by linarith : 0≤δ)]

end Borcea
