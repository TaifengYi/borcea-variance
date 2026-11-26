import Borcea.CriticalFractionalDual
import Borcea.FiveThirdsCritical
import Borcea.SignedCentroid
import Borcea.SeventeenTenthsCritical

namespace Borcea.FiniteExclusions
open BorceaVariance

/-- The physical critical lower dual in the supplied degree 7–10 proof.
The same radial register applies while m≤252. The critical moment budget
also bounds each critical radius, so the finite ray endpoint 44 follows
from the input centered cost. -/
theorem fiveThirds_critical_ray {m : ℕ} (hm : 0<m) (hM : m≤252)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j, z j=0) (hcost : ∑ j, ‖z j-c‖^(5/3:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j, 1≤‖(a:ℂ)-ζ j‖)
    {A B c₁ c₂ L h K J : ℝ} (haA : A≤a) (haB : a≤B) (hL : 0≤L) (hh : 0≤h)
    (hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ) ≤ J)
    (hray : ∀ x ∈ Set.Icc 1 (44:ℝ), ∀ sg : ℝ, sg=1 ∨ sg= -1 →
      K ≤ criticalRay A B (3/2) c₁ c₂ L h sg x) :
    let U := (∑ j, ‖z j‖^2)/((m:ℝ)+1)
    let T := 1-(3/8*((m:ℝ)+1)^(-(1/3):ℝ))*U/(m:ℝ)
    K+c₁*a+c₂*secondMoment (reciprocalFamily a ζ)-L*T-h*J ≤ (mean (reciprocalFamily a ζ)).re := by
  have hn : 2≤m+1 := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hζc : ∑ j, ζ j=0 := by
    have hcent := critical_root_sum_zero (rootPoly z) (by simpa [rootPoly] using hn)
      (by rw [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn,hz])
    rw [← hζ] at hcent
    simpa only [Multiset.sum_coe,List.sum_ofFn] using hcent
  have hT := fiveThirds_criticalSharp hn z c hz hcost
  dsimp only at hT ⊢
  rw [← hζ] at hT
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hT
  apply critical_fractional_dual hm a ζ hζc haA haB (by norm_num) (by norm_num) hL hh hfar _ hT hJ hray
  intro j
  have ht : (∑ k, ‖ζ k‖^(3/2:ℝ)) ≤ (m:ℝ) := by
    apply (div_le_one hmR).mp
    exact hT.trans (by linarith [show 0 ≤ (3/8*((m:ℝ)+1)^(-(1/3):ℝ))*
      ((∑ j, ‖z j‖^2)/((m:ℝ)+1))/(m:ℝ) by positivity])
  have hp := (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg (ζ k)) (3/2:ℝ))
    (Finset.mem_univ j)).trans ht
  have h252 : (m:ℝ) ≤ 252 := by exact_mod_cast hM
  have h40 : (252:ℝ) ≤ (40:ℝ)^(3/2:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤40)]
    norm_num
  have hx : ‖ζ j‖≤40 := (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) (by norm_num : (0:ℝ)<3/2)).mp
    (hp.trans (h252.trans h40))
  apply (norm_sub_le (a:ℂ) (ζ j)).trans
  rw [Complex.norm_real,Real.norm_of_nonneg ha]; linarith

noncomputable def criticalExponent1710 (secondary : Bool) : ℝ :=
  if secondary then 41/25 else 11/7

noncomputable def criticalBudget1710 (secondary : Bool) (m U : ℝ) : ℝ :=
  if secondary then 101/100-(328/625*(m+1)^(-(63/275):ℝ))*U/m
  else 1-(22/49*(m+1)^(-(3/11):ℝ))*U/m

/-- The two actual critical moment tests of the 17/10 certificate on their
full finite degree range. Either radial row can use the same critical tuple. -/
theorem seventeenTenths_critical_ray {m : ℕ} (hm : 0<m) (hM : m≤299) (secondary : Bool)
    (a : ℝ) (ha : 0≤a) (ha₄ : a≤4) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j, z j=0) (hcost : ∑ j, ‖z j-c‖^(17/10:ℝ) ≤ (m+1:ℕ))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hfar : ∀ j, 1≤‖(a:ℂ)-ζ j‖)
    {A B c₁ c₂ L h K J : ℝ} (haA : A≤a) (haB : a≤B) (hL : 0≤L) (hh : 0≤h)
    (hJ : (∑ j,Real.log ‖(a:ℂ)-ζ j‖)/(m:ℝ) ≤ J)
    (hray : ∀ x ∈ Set.Icc 1 (44:ℝ), ∀ sg : ℝ, sg=1 ∨ sg= -1 →
      K ≤ criticalRay A B (criticalExponent1710 secondary) c₁ c₂ L h sg x) :
    let U := (∑ j, ‖z j‖^2)/((m:ℝ)+1)
    K+c₁*a+c₂*secondMoment (reciprocalFamily a ζ)-L*(criticalBudget1710 secondary m U)-h*J ≤
      (mean (reciprocalFamily a ζ)).re := by
  have hn : 2≤m+1 := by omega
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hζc : ∑ j, ζ j=0 := by
    have hcent := critical_root_sum_zero (rootPoly z) (by simpa [rootPoly] using hn)
      (by rw [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn,hz])
    rw [← hζ] at hcent
    simpa only [Multiset.sum_coe,List.sum_ofFn] using hcent
  have hP := seventeenTenths_criticalSharp hn z c hz hcost
  have hS := seventeenTenths_criticalSecond hn z c hz hcost
  dsimp only at hP hS ⊢
  rw [← hζ] at hP hS
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hP hS
  apply critical_fractional_dual hm a ζ hζc haA haB (by cases secondary <;> norm_num [criticalExponent1710])
    (by cases secondary <;> norm_num [criticalExponent1710]) hL hh hfar _ _ hJ hray
  · intro j
    have ht : (∑ k, ‖ζ k‖^(11/7:ℝ)) ≤ (m:ℝ) := by
      apply (div_le_one hmR).mp
      exact hP.trans (by linarith [show 0≤(22/49*((m:ℝ)+1)^(-(3/11):ℝ))*
        ((∑ j, ‖z j‖^2)/((m:ℝ)+1))/(m:ℝ) by positivity])
    have hp := (Finset.single_le_sum (fun k _ => Real.rpow_nonneg (norm_nonneg (ζ k)) (11/7:ℝ))
      (Finset.mem_univ j)).trans ht
    have hlen : (m:ℝ) ≤ 299 := by exact_mod_cast hM
    have h40 : (299:ℝ) ≤ (40:ℝ)^(11/7:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ)≠0) (by positivity)
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤40)]
      norm_num
    have hx : ‖ζ j‖≤40 := (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num)
      (by norm_num : (0:ℝ)<11/7)).mp (hp.trans (hlen.trans h40))
    apply (norm_sub_le (a:ℂ) (ζ j)).trans
    rw [Complex.norm_real,Real.norm_of_nonneg ha]; linarith
  · cases secondary
    · exact hP
    · exact hS

end Borcea.FiniteExclusions
