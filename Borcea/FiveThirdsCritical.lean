import Borcea.FiveThirds
import Borcea.SharpCritical

namespace Borcea

/-- An ordinary moment budget on a centered disk gives a critical moment
budget with a curvature correction proportional to the ordinary mean square. -/
theorem critical_power_deficit {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hz : ∑ i, z i = 0) {e R C : ℝ} (he : 1 < e) (he2 : e ≤ 2)
    (hR : 0 < R) (hbound : ∀ i, ‖z i‖ ≤ R) (hcost : ∑ i, ‖z i‖^e ≤ C*n) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^e)).sum) / (n-1:ℝ) ≤
      C - (e*(e-1)/2*R^(e-2))*U/(n-1:ℝ) := by
  have hnR : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hep : 0 < e := by linarith
  have h := critical_convex_average hn z (corrected_rpow_convex hR he he2)
    (fun i => by simpa using hbound i) (by simpa using hR.le)
    (by simp [Real.zero_rpow hep.ne'])
  have roots := rootPoly_roots_eq z
  have gap := critical_quadratic_gap hn z (by simp [roots,List.sum_ofFn,hz])
  simp [roots,List.map_ofFn,List.sum_ofFn,Function.comp_def] at gap
  let K := e*(e-1)/2*R^(e-2)
  have hK : 0 ≤ K := by
    exact mul_nonneg (div_nonneg (mul_nonneg hep.le (sub_nonneg.mpr he.le)) (by norm_num))
      (Real.rpow_nonneg hR.le _)
  have split (s : Multiset ℂ) :
      (s.map (fun w => ‖w‖^e - K*‖w‖^2)).sum =
      (s.map (fun w => ‖w‖^e)).sum - K*(s.map (fun w => ‖w‖^2)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  rw [split, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, sub_div] at h
  dsimp only
  change _ ≤ _ - K*_/_
  change _ ≤ _ - K*(∑ i, ‖z i‖^2)/(n:ℝ) at h
  simp only [mul_div_assoc] at h ⊢
  have hgap := mul_le_mul_of_nonneg_left gap hK
  rw [mul_sub] at hgap
  have ho := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).2 hcost
  linarith only [hgap,h,ho]

private theorem fiveThirds_radius {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(5/3:ℝ) ≤ n) (i : Fin n) :
    ‖z i‖ ≤ (n:ℝ)^(2/3:ℝ) := by
  have ordinary := MomentCertificate.fiveThirds_sharpBudget z c hz hc
  rw [show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num]
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (Nat.cast_nonneg n) (by norm_num)).2
  exact (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (z j)) (3/2:ℝ))
    (Finset.mem_univ i)).trans ordinary

/-- The critical 3/2-moment at the 5/3 endpoint. -/
theorem fiveThirds_criticalSharp {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(5/3:ℝ) ≤ n) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(3/2:ℝ))).sum)/(n-1:ℝ) ≤
      1 - (3/8*(n:ℝ)^(-(1/3):ℝ))*U/(n-1:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := critical_power_deficit hn z hz (e := 3/2) (C := 1) (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hp (2/3:ℝ)) (fiveThirds_radius z c hz hc)
    (by simpa only [one_mul] using MomentCertificate.fiveThirds_sharpBudget z c hz hc)
  rw [← Real.rpow_mul hp.le] at h
  norm_num at h ⊢
  exact h

/-- The critical 41/25-moment at the 5/3 endpoint. -/
theorem fiveThirds_criticalSecond {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(5/3:ℝ) ≤ n) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(41/25:ℝ))).sum)/(n-1:ℝ) ≤
      259/250 - (328/625*(n:ℝ)^(-(6/25):ℝ))*U/(n-1:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := critical_power_deficit hn z hz (e := 41/25) (by norm_num) (by norm_num)
    (Real.rpow_pos_of_pos hp (2/3:ℝ)) (fiveThirds_radius z c hz hc)
    (MomentCertificate.fiveThirds_secondBudget z c hz hc)
  rw [← Real.rpow_mul hp.le] at h
  norm_num at h ⊢
  exact h

open BorceaVariance

/-- For a reciprocal critical tuple in the unit disk, Hölder bounds the
factor mean by an ordinary moment of the critical points and the reciprocal
second moment. -/
theorem factor_mean_holder_power {m : ℕ} (hm : 0 < m) (a : ℝ) (ζ : Fin m → ℂ)
    {e f : ℝ} (hef : e.HolderConjugate f) (hf : 2 ≤ f)
    (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ ((∑ j, ‖ζ j‖^e)/(m:ℝ))^(1/e)*(secondMoment q)^(1/f) := by
  let q := reciprocalFamily a ζ
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp' : 0 ≤ 1/f := div_nonneg zero_le_one (by linarith)
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hfar j))
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j)
  have he (j : Fin m) : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
    change (1:ℂ)-(a:ℂ)*reciprocalFamily a ζ j = -(ζ j*reciprocalFamily a ζ j)
    linear_combination reciprocal_product_identity a ζ hne j
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hef
    (fun (j : Fin m) _ => norm_nonneg (ζ j)) (fun (j : Fin m) _ => norm_nonneg (q j))
  have hsq (j : Fin m) : ‖q j‖^f ≤ ‖q j‖^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hq j) (by norm_num) (by exact_mod_cast hf)
  have hqsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsq j)
  rw [sum_sq_eq_card_mul_secondMoment hm q] at hqsum
  have hqscale := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
    hqsum hp'
  have hs := h.trans (mul_le_mul_of_nonneg_left hqscale (by positivity))
  change factorMean q a 1 ≤ _
  unfold factorMean
  simp only [Complex.ofReal_one,mul_one,he,norm_neg,norm_mul]
  rw [div_le_iff₀ hp,Real.div_rpow (by positivity) hp.le]
  rw [Real.mul_rpow hp.le (QuadraticTangZhang.secondMoment_nonneg q)] at hs
  have hmfac : (m:ℝ)^(1/e)*(m:ℝ)^(1/f) = m := by
    rw [← Real.rpow_add hp,one_div,one_div,(Real.holderConjugate_iff.mp hef).2,Real.rpow_one]
  convert hs using 1
  have hden := (Real.rpow_pos_of_pos hp (1/e)).ne'
  field_simp [hden]
  linear_combination (∑ j, ‖ζ j‖^e)^(1/e)*(secondMoment q)^(1/f)* -hmfac

/-- Linearized sharp factor mean for the 5/3 finite-degree certificate. -/
theorem fiveThirds_factorMean {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(5/3:ℝ) ≤ n)
    (a : ℝ) (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (hf : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let U := (∑ i, ‖z i‖^2)/(n:ℝ)
    let q := reciprocalFamily a ζ
    factorMean q a 1 ≤ (1-(1/4*(n:ℝ)^(-(1/3):ℝ))*U/((n:ℝ)-1)) *
      (1-(1/3)*(1-secondMoment q)) := by
  let q := reciprocalFamily a ζ
  let U := (∑ i, ‖z i‖^2)/(n:ℝ)
  let d := (3/8*(n:ℝ)^(-(1/3):ℝ))*U/((n:ℝ)-1)
  have h := fiveThirds_criticalSharp hn z c hz hc
  rw [← hζ] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
  have hcst : 0 ≤ (∑ j, ‖ζ j‖^(3/2:ℝ))/((n:ℝ)-1) :=
    div_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (by
      have : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      linarith)
  change _ ≤ 1-d at h
  have ht := Real.rpow_le_rpow hcst h (by norm_num : (0:ℝ) ≤ 2/3)
  have hb := rpow_one_add_le_one_add_mul_self (s := -d) (by linarith)
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  rw [← sub_eq_add_neg] at hb
  have hs := QuadraticTangZhang.secondMoment_nonneg q
  have hs' := rpow_one_add_le_one_add_mul_self (s := secondMoment q-1) (by linarith)
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num)
  rw [add_sub_cancel] at hs'
  have base := factor_mean_holder_power (by omega : 0 < n-1) a ζ
    (by constructor <;> norm_num : (3/2:ℝ).HolderConjugate 3) (by norm_num) hf
  dsimp only at base ⊢
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,show 1/(3/2:ℝ)=2/3 by norm_num] at base
  have hh := mul_le_mul (ht.trans hb) hs' (Real.rpow_nonneg hs (1/3:ℝ))
    ((Real.rpow_nonneg hcst (2/3:ℝ)).trans (ht.trans hb))
  refine base.trans (hh.trans_eq ?_)
  dsimp [d,U,q]; ring

end Borcea
