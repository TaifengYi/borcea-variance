import Borcea.CentroidCoefficientClosure
import Borcea.CentroidFactorGap
import Borcea.FiniteOuterPrimitive

namespace Borcea.FiniteExclusions

open BorceaVariance

private theorem power_with_loss (k : ℕ) {x t : ℝ} (hx : 0 ≤ x)
    (ht : 0 ≤ t) (hl : x ≤ 1-t) : x^k*(1+(k:ℝ)*t) ≤ 1 := by
  have he : x ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hp := pow_le_pow_left₀ hx he k
  rw [← Real.exp_nat_mul,mul_neg,Real.exp_neg] at hp
  have hlin : 1+(k:ℝ)*t ≤ Real.exp ((k:ℝ)*t) := by linarith [Real.add_one_le_exp ((k:ℝ)*t)]
  exact (mul_le_mul hp hlin (by positivity) (by positivity)).trans_eq
    (inv_mul_cancel₀ (Real.exp_pos _).ne')

private theorem middle_moment_cap {n : ℕ} (hn : 10^20 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    (hc : U^33 ≤ (n:ℝ)^7) : U ≤ n/1000000000 := by
  have hnR : (10^20:ℝ) ≤ n := by exact_mod_cast hn
  have he : (1000000000:ℝ)^33 ≤ (n:ℝ)^26 :=
    (by norm_num : (1000000000:ℝ)^33 ≤ (10^20)^26).trans (pow_le_pow_left₀ (by norm_num) hnR _)
  apply (pow_le_pow_iff_left₀ hU (by positivity) (by decide : (33:ℕ)≠0)).mp
  rw [div_pow,le_div_iff₀ (by norm_num)]
  exact (mul_le_mul hc he (by positivity) (by positivity)).trans_eq (by rw [← pow_add])

/-- The direct primitive forces almost zero variance in the reciprocal family
throughout the middle annulus. The centered coefficient estimate excludes
that remaining possibility uniformly in the degree. -/
theorem centroid_middle_exclusion {m : ℕ} (hm : 10^20 ≤ m+1)
    (z : Fin (m+1) → ℂ) (i : Fin (m+1)) (a : ℝ) (ha : 1/8 ≤ a) (ha4 : a ≤ 4)
    (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j=0)
    (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w=0 → 1 < dist (z i) w) : False := by
  have hm0 : 0 < m := by norm_num at hm; omega
  have hm2 : 2 ≤ m := by norm_num at hm; omega
  have hmR : (10^20:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hm
  have hn : 2 ≤ m+1 := by omega
  have hp : variance (33/20) z < 1 := by
    apply lt_of_le_of_lt (ciInf_le (f := fun d : ℂ => ((∑ j, dist (z j) d^(33/20:ℝ)) /
      ((m+1:ℕ):ℝ))^((33/20:ℝ)⁻¹)) ⟨0, by rintro _ ⟨d,rfl⟩; positivity⟩ c)
    exact Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hcost) (by norm_num)
  let V := ((m:ℝ)+1)/1000000000
  have hU := middle_moment_cap hm (by positivity) (variance_power_cap (by omega) z hc hp)
  have hcost' : ∑ j, ‖z j-c‖^(33/20:ℝ) < (m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have hreg : (rootPoly z).derivative.eval (z i) ≠ 0 := by
    intro h; have e := hf _ h; rw [dist_self] at e; linarith
  have hM : (∏ j, ‖z j‖) ≤ 1 := by
    simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hc hcost').le
  have hcard : (rootPoly z).derivative.roots.card=m := by
    rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]; simp [rootPoly]
  have ex := multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hcard] at ex
  obtain ⟨ζ,hζ⟩ := ex
  have hζfar (j) : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hw : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hw)
  let q := reciprocalFamily a ζ
  let κ := factorMean q a 1
  let s := secondMoment q
  let r := ‖mean q‖
  let v := centeredVariance q
  have hs : s < 1 := secondMoment_reciprocal_lt_one hm0 a ζ hζfar
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hv0 : 0 ≤ v := centeredVariance_nonneg hm0 q
  have hrs : r^2 ≤ s := sub_nonneg.mp hv0
  have hr : r < 1 := by nlinarith only [hs,hrs,sq_nonneg (r-1)]
  have hr0 : 0 ≤ r := norm_nonneg _
  have hk0 : 0 ≤ κ := factorMean_nonneg q a 1
  have hκ : κ ≤ 319/320 := by
    by_cases hlo : s ≤ 1/2
    · have h := factor_mean_le_reciprocal_power hn z c hc hcost'.le a ζ hζ (fun j => (hζfar j).le)
      have ht := rpow_one_add_le_one_add_mul_self (s:=s-1) (by linarith)
        (by norm_num : (0:ℝ)≤6/19) (by norm_num)
      rw [add_sub_cancel] at ht
      change κ ≤ s^(6/19:ℝ) at h
      linarith
    · have hg := physical_centroid_factor_gap hm0 z c hc hcost'.le a (by linarith) ζ hζ (fun j => (hζfar j).le)
      change a^2*s ≤ (4*a+2)*(1-κ) at hg
      have hnum : 4*a+2 ≤ 160*a^2 := by nlinarith only [ha,sq_nonneg (a-1/8)]
      by_contra! bad
      nlinarith only [hnum,hg,mul_le_mul_of_nonneg_left (le_of_not_ge hlo) (sq_nonneg a),
        mul_lt_mul_of_pos_left bad (show 0 < 4*a+2 by linarith)]
  let γ := 1-κ-κ/((m:ℝ)-1)
  have hγ : 1/400 ≤ γ := by
    have ht : κ/((m:ℝ)-1) ≤ 1/1600 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    dsimp only [γ]; linarith
  have hγp : 0 < γ := by linarith
  have direct := direct_linear_physical_test hm2 z i hi hreg ζ hζ (le_refl κ) hγp hM
  change 1 ≤ κ^m + ((m:ℝ)/((m:ℝ)+1))*(1*r*(Real.sqrt s)^m)+a^2*s/(γ^2*((m:ℝ)+1)) at direct
  have hpower := power_with_loss m hk0 (by norm_num : (0:ℝ) ≤ 1/320) (by linarith : κ ≤ 1-1/320)
  have hpfirst : κ^m ≤ 320/((m:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hpower,pow_nonneg hk0 m]
  have hmid : (m:ℝ)/((m:ℝ)+1)*(1*r*(Real.sqrt s)^m) ≤ r := by
    rw [one_mul]
    apply (mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))).trans
    exact mul_le_of_le_one_right hr0 (pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hs.le))
  have hrem : a^2*s/(γ^2*((m:ℝ)+1)) ≤ 2560000/((m:ℝ)+1) := by
    rw [← div_div,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ (sq_pos_of_pos hγp)]
    have hn16 := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ a) ha4 2) hs.le hs0 (by norm_num)
    linarith only [hn16,pow_le_pow_left₀ (by norm_num) hγ 2]
  let w := 6000000/((m:ℝ)+1)
  have hv : v ≤ w := by
    have hfirst : 1-r ≤ (2560320:ℝ)/((m:ℝ)+1) := by
      rw [show (2560320:ℝ)=320+2560000 by norm_num,add_div]
      linarith only [direct,hpfirst,hmid,hrem]
    change s-r^2 ≤ 6000000/((m:ℝ)+1)
    rw [le_div_iff₀ (by positivity)] at hfirst ⊢
    nlinarith only [hfirst,mul_le_mul_of_nonneg_right (show s-r^2 ≤ 2*(1-r) by
      nlinarith only [hs.le,sq_nonneg (1-r)]) (show 0 ≤ (m:ℝ)+1 by positivity)]
  have hw0 : V*w ≤ (1/4:ℝ)^2 := by
    dsimp [V,w]
    field_simp
    linarith
  have hw1 : 4^2*w ≤ (1/4:ℝ)^2 := by
    dsimp [w]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hex := power_with_loss (m-1) (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at hex
  have hnum : 2*V*(1/4)^(m-1)+2*(4:ℝ)^3/(((m:ℝ)-1)*(1-1/4)^3*(1-(1/4)/(1-1/4))^2)<1 := by
    have hfirst : 2*V*(1/4)^(m-1) ≤ 4/1000000000 := by dsimp [V]; linarith only [hex]
    have hsecond : 2*(4:ℝ)^3/(((m:ℝ)-1)*(1-1/4)^3*(1-(1/4)/(1-1/4))^2) ≤ 1/2 := by
      apply (div_le_iff₀ (mul_pos (mul_pos (by linarith) (by norm_num)) (by norm_num))).mpr
      norm_num
      linarith
    linarith only [hfirst,hsecond]
  have hcent := critical_center_and_l1_33_20 hm0 z c hc hcost'.le ζ hζ
  have hcentOrd : (rootPoly z).roots.sum=0 := by
    rw [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn,hc]
  have hV := critical_quadratic_gap hn z hcentOrd
  rw [rootPoly_roots_eq,← hζ] at hV
  simp only [Multiset.map_coe, Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hV
  have hV' : secondMoment ζ ≤ V := by
    have hv' := hV.trans ((sub_le_self _ (by positivity)).trans (by simpa [V] using hU))
    simpa [secondMoment,QuadraticTangZhang.secondMoment,Complex.normSq_eq_norm_sq] using hv'
  have hδ := reciprocal_moment_B hm0 a ζ hcent.1 (fun j => norm_pos_iff.mp (by linarith [hζfar j])) hV'
  exact centered_coefficient_exclusion hm2 z i (by linarith) hi hreg ζ hζ hM ha4 (by dsimp [V]; positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw0 hw1 hnum hs.le hr hv hδ

end Borcea.FiniteExclusions
