import Borcea.DirectPrimitive
import Borcea.FiniteExclusions
import Borcea.QuadraticClearance
import Borcea.SharpCritical

/-! A uniform exact replay of the exterior direct-primitive branch of the
33/20 checker. All three terms in the primitive estimate have rational
majorants on this degree range. -/

namespace Borcea.FiniteExclusions
open BorceaVariance

private theorem scaled_reciprocal_energy {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a)
    (ζ : Fin m → ℂ) (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) (hV : secondMoment ζ ≤ 3) :
    a^2*secondMoment (reciprocalFamily a ζ) ≤ 8 := by
  let q := reciprocalFamily a ζ
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hf j))
  have hpoint (j : Fin m) : a^2*‖q j‖^2 ≤ 2*(1+‖ζ j‖^2) := by
    have hq : ‖q j‖ ≤ 1 := by
      rw [show q j = ((a:ℂ)-ζ j)⁻¹ from rfl,norm_inv]; exact inv_le_one_of_one_le₀ (hf j)
    have he : (a:ℂ)*q j = 1+ζ j*q j := by
      have h := reciprocal_product_identity a ζ hne j
      dsimp only [q] at *
      linear_combination -h
    have hleft := norm_add_le (1:ℂ) (ζ j*q j)
    rw [← he,norm_mul,norm_mul,norm_one,Complex.norm_real,Real.norm_of_nonneg ha] at hleft
    have hsq := pow_le_pow_left₀ (mul_nonneg ha (norm_nonneg (q j)))
      (hleft.trans (add_le_add_right (mul_le_of_le_one_right (norm_nonneg _) hq) 1)) 2
    nlinarith [sq_nonneg (1-‖ζ j‖)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_sq_eq_card_mul_secondMoment hm q,sum_sq_eq_card_mul_secondMoment hm ζ] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (mul_le_mul_iff_right₀ hmR).mp
  nlinarith [mul_le_mul_of_nonneg_left hV hmR.le]

private theorem scalar_exterior {m : ℕ} (hm : 99 ≤ m) {s r a : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ 8/25) (hr : r ≤ 1) (has : a^2*s ≤ 8) :
    (7/10:ℝ)^m + ((m:ℝ)/((m:ℝ)+1))*(1*r*(Real.sqrt s)^m) +
      a^2*s/((1-7/10-(7/10)/((m:ℝ)-1))^2*((m:ℝ)+1)) < 1 := by
  have hmR : 99 ≤ (m:ℝ) := by exact_mod_cast hm
  have hden : 0 < (m:ℝ)-1 := by linarith
  have hγ : (29/100:ℝ) ≤ 1-7/10-(7/10)/((m:ℝ)-1) := by
    have hx : (7/10)/((m:ℝ)-1) ≤ 1/100 := (div_le_iff₀ hden).mpr (by linarith)
    linarith
  have hl := mul_le_mul (pow_le_pow_left₀ (by norm_num) hγ 2)
    (show 100 ≤ (m:ℝ)+1 by linarith) (by norm_num) (sq_nonneg _)
  have hrem : a^2*s/((1-7/10-(7/10)/((m:ℝ)-1))^2*((m:ℝ)+1)) ≤
      8/((29/100)^2*100) := div_le_div₀ (by norm_num) has (by norm_num) hl
  have hs6 : Real.sqrt s ≤ 3/5 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have left := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num)
    (show 15 ≤ m by omega)
  have right := (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs6 m).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 15 ≤ m by omega))
  have hcore : ((m:ℝ)/((m:ℝ)+1))*(1*r*(Real.sqrt s)^m) ≤ (3/5:ℝ)^15 := by
    rw [one_mul, ← mul_assoc]
    have hmf : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hr1 : ((m:ℝ)/((m:ℝ)+1))*r ≤ 1 := by
      exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (m:ℝ)/((m:ℝ)+1))).trans (by simpa using hmf)
    exact (mul_le_of_le_one_left (pow_nonneg (Real.sqrt_nonneg _) _) hr1).trans right
  norm_num at left hrem hcore
  linarith

/-- The exterior exclusion only needs a mean-square cap of three. -/
theorem outer_mark_lt_five_of_cap {m : ℕ} (hm : 99 ≤ m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j = 0)
    (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (m+1:ℕ))
    (hU : (∑ j, ‖z j‖^2)/((m+1:ℕ):ℝ) ≤ 3)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) : a < 5 := by
  by_contra! ha
  have hn : 2 ≤ m+1 := by omega
  have hm0 : 0 < m := by omega
  have hratio : (((m+1:ℕ):ℝ)-2)/(((m+1:ℕ):ℝ)-1) ≤ 1 := by
    have hmR : (99:ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    apply (div_le_one (by linarith)).2
    linarith
  obtain ⟨ζ,hζ,hfeas⟩ := physical_feasibility_of_cap hn z i a (by linarith) hi hc 3 3 hU
    (by linarith only [hratio]) hf
  have hζfar (j) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
    have hw : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa [hi,dist_eq_norm] using hf _ (Polynomial.isRoot_of_mem_roots hw)
  have hcent : (rootPoly z).roots.sum = 0 := by
    simpa only [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn] using hc
  have hV := critical_quadratic_gap hn z hcent
  rw [rootPoly_roots_eq,← hζ] at hV
  simp only [Multiset.map_coe, Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hV
  have hu' : (∑ j, ‖z j‖^2) / ((m:ℝ)+1) ≤ 3 := by simpa only [Nat.cast_add,Nat.cast_one] using hU
  have hzV : secondMoment ζ ≤ 3 := by
    have hv' := hV.trans ((sub_le_self _ (by positivity)).trans hu')
    simp only [secondMoment,QuadraticTangZhang.secondMoment,Complex.normSq_eq_norm_sq]
    rw [show (↑(m+1-1):ℝ) = (m:ℝ) by rw [Nat.add_sub_cancel]]
    exact hv'
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg _
  have has : a^2*s ≤ 8 := scaled_reciprocal_energy hm0 a (by linarith) ζ hζfar hzV
  have hs : s ≤ 8/25 := by
    have h25 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) ha 2) hs0
    nlinarith
  have hpows : s^(6/19:ℝ) ≤ 7/10 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hs0 _) (by norm_num) (by decide : (19:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast hs0]
    norm_num
    exact (pow_le_pow_left₀ hs0 hs 6).trans (by norm_num)
  have hcost' : (∑ j, ‖z j-c‖^(33/20:ℝ)) < (m+1:ℕ) := by simpa only [dist_eq_norm] using hcost
  have hκ := (factor_mean_le_reciprocal_power hn z c hc hcost'.le a ζ hζ hζfar).trans hpows
  have hmR : (99:ℝ) ≤ m := by exact_mod_cast hm
  have hγ : 0 < 1-7/10-(7/10)/((m:ℝ)-1) := by
    have hx : (7/10)/((m:ℝ)-1) ≤ 1/100 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hcM : (∏ j, ‖z j‖) ≤ 1 := by
    simpa [rootPoly,Polynomial.eval_prod] using (strict_centroid_product_33_20 z c hc hcost').le
  have hd : (rootPoly z).derivative.eval (z i) ≠ 0 := fun h => by
    have h' := hf (z i) h
    rw [dist_self] at h'
    linarith
  have hh := direct_linear_physical_test (by omega) z i hi hd ζ hζ hκ hγ hcM
  have hr : ‖mean q‖ ≤ 1 := by
    have he : ‖mean q‖^2 ≤ s := hfeas.mean_square
    nlinarith [sq_nonneg (‖mean q‖-1)]
  exact (scalar_exterior hm hs0 hs hr has).not_ge hh

/-- Every normalized marked configuration of degree 100 through 159 in
the 33/20 register has marked radius strictly below five. -/
theorem outer_mark_lt_five {m : ℕ} (hm : 99 ≤ m) (hM : m ≤ 158) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ) (hc : ∑ j, z j = 0)
    (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (m+1:ℕ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) : a < 5 := by
  have hp : variance (33/20) z < 1 := by
    apply lt_of_le_of_lt (ciInf_le (f := fun d : ℂ => ((∑ j, dist (z j) d^(33/20:ℝ)) /
      ((m+1:ℕ):ℝ))^((33/20:ℝ)⁻¹)) ⟨0, by rintro _ ⟨d,rfl⟩; positivity⟩ c)
    exact Real.rpow_lt_one (by positivity) ((div_lt_one (by positivity)).mpr hcost) (by norm_num)
  exact outer_mark_lt_five_of_cap hm z i a hi c hc hcost (variance_cap_three (by omega) (by omega) z hc hp) hf

end Borcea.FiniteExclusions
