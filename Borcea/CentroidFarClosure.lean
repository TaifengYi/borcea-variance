import Borcea.FiniteOuterPrimitive
import Borcea.CostComparison

namespace Borcea.FiniteExclusions

open BorceaVariance

/-- Separation and the triangle inequality control the reciprocal square
mean by the physical factor mean at the end of the primitive segment. -/
theorem scaled_secondMoment_le_one_add_factor {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a)
    (ζ : Fin m → ℂ) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    {κ : ℝ} (hκ : factorMean (reciprocalFamily a ζ) a 1 ≤ κ) :
    a*secondMoment (reciprocalFamily a ζ) ≤ 1+κ := by
  let q := reciprocalFamily a ζ
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    simpa [q,reciprocalFamily] using inv_le_one_of_one_le₀ (hf j)
  have hpt (j) : a*‖q j‖^2 ≤ 1+‖1-(a:ℂ)*q j‖ := by
    have ht := norm_sub_le (1:ℂ) (1-(a:ℂ)*q j)
    rw [sub_sub_cancel,norm_mul,norm_one,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at ht
    have hsq : ‖q j‖^2 ≤ ‖q j‖ := by
      nlinarith only [mul_nonneg (norm_nonneg (q j)) (sub_nonneg.mpr (hq j))]
    exact (mul_le_mul_of_nonneg_left hsq (by linarith)).trans ht
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpt j)
  rw [← Finset.mul_sum,sum_sq_eq_card_mul_secondMoment hm q,Finset.sum_add_distrib] at h
  have hsum : (∑ j, ‖1-(a:ℂ)*q j‖) ≤ κ*m := by
    simpa [factorMean,div_le_iff₀ hmR,q] using hκ
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  apply (mul_le_mul_iff_right₀ hmR).mp
  change (m:ℝ)*(a*secondMoment q) ≤ _
  nlinarith only [h,hsum]

private theorem linear_cap {n : ℕ} (hn : 180 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    (hc : U^33 ≤ (n:ℝ)^7) : U ≤ n/58 := by
  have hnR : (180:ℝ) ≤ n := by exact_mod_cast hn
  have h58 : (58:ℝ)^33 ≤ (n:ℝ)^26 :=
    (by norm_num : (58:ℝ)^33 ≤ 180^26).trans (pow_le_pow_left₀ (by norm_num) hnR _)
  apply (pow_le_pow_iff_left₀ hU (by positivity) (by decide : (33:ℕ)≠0)).mp
  rw [div_pow,le_div_iff₀ (by norm_num)]
  exact (mul_le_mul hc h58 (by positivity) (by positivity)).trans_eq (by rw [← pow_add])

/-- In every degree from 180 onward the full centroid-normalized exterior
at radius four is excluded by the direct primitive, for all angular data. -/
theorem outer_mark_lt_four {m : ℕ} (hm : 179 ≤ m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j = 0)
    (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) : a < 4 := by
  by_contra! ha
  let V := ((m:ℝ)+1)/58
  have hn : 2 ≤ m+1 := by omega
  have hmR : (179:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have hnR : 1 ≤ V := by dsimp [V]; linarith
  have hp : variance (33/20) z < 1 := by
    apply lt_of_le_of_lt (ciInf_le (f := fun d : ℂ => ((∑ j, dist (z j) d^(33/20:ℝ)) /
      ((m+1:ℕ):ℝ))^((33/20:ℝ)⁻¹)) ⟨0, by rintro _ ⟨d,rfl⟩; positivity⟩ c)
    exact Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hcost) (by norm_num)
  have hU := linear_cap (show 180 ≤ m+1 by omega) (by positivity)
    (variance_power_cap (by omega) z hc hp)
  have hratio : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1) ≤ 1 := by
    push_cast
    apply (div_le_one (by linarith)).2
    linarith
  obtain ⟨ζ,hζ,hfeas⟩ := physical_feasibility_of_cap hn z i a (by linarith) hi hc V V
    (by simpa [V] using hU) (mul_le_of_le_one_left (by linarith) hratio) hf
  have hζfar (j) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hw : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hw)
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let r := ‖mean q‖
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg _
  have hrs : r^2 ≤ s := hfeas.mean_square
  have hs1 : s ≤ 1 := hfeas.second_le_one
  have hcost' : (∑ j, ‖z j-c‖^(33/20:ℝ)) < (m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have hfactor := factor_mean_le_reciprocal_power hn z c hc hcost'.le a ζ hζ hζfar
  have hsa := scaled_secondMoment_le_one_add_factor hm0 a (by linarith) ζ hζfar
    (hfactor.trans (Real.rpow_le_one hs0 hs1 (by norm_num)))
  change a*s ≤ 1+1 at hsa
  have hs : s ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_right ha hs0]
  have hk₁ : factorMean q a 1 ≤ 81/100 := by
    apply hfactor.trans
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0 _) (by norm_num) (by decide : (19:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast hs0]
    norm_num
    exact (pow_le_pow_left₀ hs0 hs 6).trans (by norm_num)
  have hsa' := scaled_secondMoment_le_one_add_factor hm0 a (by linarith) ζ hζfar hk₁
  change a*s ≤ 1+81/100 at hsa'
  have hs' : s ≤ 181/400 := by linarith [mul_le_mul_of_nonneg_right ha hs0]
  have hk : factorMean q a 1 ≤ 39/50 := by
    apply hfactor.trans
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0 _) (by norm_num) (by decide : (19:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast hs0]
    norm_num
    exact (pow_le_pow_left₀ hs0 hs' 6).trans (by norm_num)
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := fun h => by
    have h' := hf (z i) h
    rw [dist_self] at h'
    linarith
  have hg : 43/200 ≤ 1-39/50-(39/50)/((m:ℝ)-1) := by
    have hx : (39/50)/((m:ℝ)-1) ≤ 1/200 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hM : (∏ j, ‖z j‖) ≤ 1 := by
    simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hc hcost').le
  have test := direct_linear_physical_test (by omega) z i hi hd ζ hζ hk (by linarith) hM
  change 1 ≤ (39/50:ℝ)^m+((m:ℝ)/((m:ℝ)+1))*(1*r*(Real.sqrt s)^m)+
    a^2*s/((1-39/50-(39/50)/((m:ℝ)-1))^2*((m:ℝ)+1)) at test
  have henergy : a^2*s ≤ 2*V+2 := by
    have he : (a-r)^2 ≤ (a^2+V-1)*(1-s) := hfeas.displacement
    nlinarith only [he,sq_nonneg (a*r-2),mul_le_mul_of_nonneg_left hrs (sq_nonneg a),
      mul_nonneg (sub_nonneg.mpr hnR) hs0,sq_nonneg r]
  have hrem : a^2*s/((1-39/50-(39/50)/((m:ℝ)-1))^2*((m:ℝ)+1)) ≤ 99/100 := by
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) (by positivity))]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hg 2)
      (show 0 ≤ (m:ℝ)+1 by positivity)
    dsimp [V] at henergy
    linarith
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 39/50) (by norm_num) (show 30 ≤ m by omega)
  have hroot : Real.sqrt s ≤ 3/4 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have hR := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot m).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 30 ≤ m by omega))
  have hr1 : r ≤ 1 := by nlinarith only [hrs,hs,sq_nonneg (r-1)]
  have hfrac : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hmid : (m:ℝ)/((m:ℝ)+1)*(1*r*(Real.sqrt s)^m) ≤ (3/4:ℝ)^30 := by
    rw [one_mul,← mul_assoc]
    exact (mul_le_of_le_one_left (pow_nonneg (Real.sqrt_nonneg _) _)
      ((mul_le_of_le_one_right (by positivity) hr1).trans hfrac)).trans hR
  norm_num at hpow hmid
  linarith

/-- The exclusion supplies an actual critical point for every exponent from
33/20 upward when the centroid is zero and the trial cost is strictly below one. -/
theorem critical_in_disk_of_far_centroid {n : ℕ} (hn : 180 ≤ n) {p : ℝ}
    (hp : 33/20 ≤ p) (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 4 ≤ a)
    (hi : z i=(a:ℂ)) (c : ℂ) (hc : ∑ j, z j=0)
    (hcost : ∑ j, dist (z j) c^p < n) :
    ∃ w, (rootPoly z).derivative.eval w=0 ∧ dist (z i) w < 1 := by
  cases n with
  | zero => omega
  | succ m =>
    by_contra! hf
    have hcost' := trial_cost_mono_unit (by omega : 0 < m+1) (by norm_num : (0:ℝ)<33/20)
      hp (fun j => dist (z j) c) (fun _ => dist_nonneg) hcost
    exact ha.not_gt (outer_mark_lt_four (by omega) z i a hi c hc hcost' hf)

end Borcea.FiniteExclusions
