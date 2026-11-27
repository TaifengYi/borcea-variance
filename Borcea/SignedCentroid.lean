import Borcea.MedianCoercivity
import Borcea.CriticalBudget
import BorceaVariance.ReciprocalAlgebra

/-! The signed reciprocal–centroid identity used in the small-radius
certificates. The product D counts derivative roots with multiplicity. -/

namespace Borcea

open Polynomial BorceaVariance
open scoped ComplexConjugate

theorem reciprocal_radius_defect {ι : Type*} (s : Finset ι) (b : ι → ℝ)
    (hb : ∀ j ∈ s, 1 ≤ b j) :
    ∑ j ∈ s, (b j-(b j)⁻¹) ≤ (∏ j ∈ s, b j)-(∏ j ∈ s, b j)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have ht := ih (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    let p := ∏ k ∈ s,b k
    have hp : 1 ≤ p := Finset.one_le_prod (fun k hk => hb k (Finset.mem_insert_of_mem hk))
    have hx := hb j (Finset.mem_insert_self ..)
    have hxpos : 0 < b j := zero_lt_one.trans_le hx
    have hppos : 0 < p := zero_lt_one.trans_le hp
    rw [Finset.prod_insert hj,Finset.sum_insert hj]
    change _ ≤ b j*p-(b j*p)⁻¹
    change _ ≤ p-p⁻¹ at ht
    have hid : b j*p-(b j*p)⁻¹-(b j-(b j)⁻¹)-(p-p⁻¹) =
        (b j-1)*(p-1)*(1-(b j*p)⁻¹) := by field_simp; ring
    have hp1 : 1 ≤ b j*p := one_le_mul_of_one_le_of_one_le hx hp
    have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hp))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1))
    linarith

theorem critical_centroid_sum {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (∑ j, ζ j)*((m:ℂ)+1) = (∑ j,z j)*(m:ℂ) := by
  let P := rootPoly z
  have hdeg : P.natDegree = m+1 := by simp [P,rootPoly]
  have hdd : P.derivative.natDegree=m := by rw [natDegree_derivative,hdeg]; omega
  have hmonic : P.Monic := monic_prod_X_sub_C z _
  have hld : P.derivative.leadingCoeff=(m:ℂ)+1 := by
    simp [leadingCoeff_derivative,hdeg,hmonic.leadingCoeff]
  have hc : P.derivative.nextCoeff = P.nextCoeff*(m:ℂ) := by
    rw [nextCoeff_of_natDegree_pos (by omega : 0 < P.derivative.natDegree),
      nextCoeff_of_natDegree_pos (by omega : 0 < P.natDegree),coeff_derivative,hdd,hdeg]
    rw [show m-1+1=m by omega]; simp [Nat.cast_sub (show 1≤m by omega)]
  rw [(IsAlgClosed.splits P.derivative).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,
    (IsAlgClosed.splits P).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,hld,hmonic.leadingCoeff] at hc
  change (List.ofFn ζ : Multiset ℂ) = P.derivative.roots at hζ
  rw [← hζ,show P.roots = (List.ofFn z : Multiset ℂ) from rootPoly_roots_eq z] at hc
  simp only [Multiset.sum_coe,List.sum_ofFn] at hc
  linear_combination -hc

theorem signed_centroid_sum_defect {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (a : ℝ) (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let c := (∑ j,z j)/((m:ℂ)+1)
    (m:ℝ)*‖(a:ℂ)-c-conj (mean (reciprocalFamily a ζ))‖ ≤
      ∑ j, (‖(a:ℂ)-ζ j‖-‖(a:ℂ)-ζ j‖⁻¹) := by
  let q := reciprocalFamily a ζ
  let c := (∑ j,z j)/((m:ℂ)+1)
  have hc : ∑ j,ζ j = (m:ℂ)*c := by
    dsimp [c]; field_simp
    linear_combination critical_centroid_sum hm z ζ hζ
  have hq := sum_eq_card_mul_mean hm q
  have hconj : ∑ j,conj (q j) = (m:ℂ)*conj (mean q) := by
    simpa using congrArg (starRingEnd ℂ) hq
  have he (j) : ‖((a:ℂ)-ζ j)-conj (q j)‖ = ‖(a:ℂ)-ζ j‖-‖(a:ℂ)-ζ j‖⁻¹ := by
    let w := (a:ℂ)-ζ j
    have hp : 0 < ‖w‖ := zero_lt_one.trans_le (hfar j)
    have hwn : w ≠ 0 := norm_ne_zero_iff.mp hp.ne'
    have hi : conj (q j) = w*((‖w‖⁻¹^2:ℝ):ℂ) := by
      change conj w⁻¹ = _
      rw [Complex.inv_def, map_mul]
      simp [Complex.normSq_eq_norm_sq,inv_pow]
    change ‖w-conj (q j)‖ = _
    rw [hi,show w-w*((‖w‖⁻¹^2:ℝ):ℂ) = w*((1-‖w‖⁻¹^2:ℝ):ℂ) by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg (by
        have hh := inv_le_one_of_one_le₀ (hfar j)
        have := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hh 2
        linarith)]
    change ‖w‖*(1-‖w‖⁻¹^2) = ‖w‖-‖w‖⁻¹
    field_simp
  have hid : (∑ j,((a:ℂ)-ζ j-conj (q j))) = (m:ℂ)*((a:ℂ)-c-conj (mean q)) := by
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hc,hconj]
    simp [nsmul_eq_mul]; ring
  have h := norm_sum_le Finset.univ (fun j => (a:ℂ)-ζ j-conj (q j))
  simp only [hid,he,norm_mul,Complex.norm_natCast] at h
  exact h

theorem signed_centroid_defect {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (a : ℝ) (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    let D := ∏ j, ‖(a:ℂ)-ζ j‖
    let c := (∑ j,z j)/((m:ℂ)+1)
    (m:ℝ)*‖(a:ℂ)-c-conj (mean (reciprocalFamily a ζ))‖ ≤ D-D⁻¹ :=
  (signed_centroid_sum_defect hm z ζ hζ a hfar).trans
    (reciprocal_radius_defect Finset.univ (fun j => ‖(a:ℂ)-ζ j‖) fun j _ => hfar j)

end Borcea
