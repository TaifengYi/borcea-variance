import Borcea.OrdinaryHermiteProduct
import Borcea.LowDegreeStableGeometry
import Borcea.SharpMarkSeparation

namespace Borcea.FiniteExclusions

open BorceaVariance LowDegreeCover

/-- A strengthened arithmetic/geometric mean comparison for ordinary-root
displacements. The positive lower radius supplies the Hermite coefficient. -/
theorem normalized_norm_product_hermite {m : ℕ} (hm : 0<m) (d : Fin m → ℂ)
    (hne : ∀j,d j≠0) {B s δ : ℝ} (hB : 0<B) (henergy : ∑j,‖d j‖^2=(m:ℝ)*B)
    (hs : -1≤s) (hl : ∀j,(1+s)*B≤‖d j‖^2)
    (hδ : 1+δ≤B*secondMoment (fun j=>(d j)⁻¹)) :
    (∏j,‖d j‖^2)*(1+(m:ℝ)*hermiteCoeff s*δ)≤B^m := by
  let ξ (j : Fin m) := ‖d j‖^2/B
  have hp j : 0<ξ j := div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hne j))) hB
  have sum : (∑j,ξ j)=(m:ℝ) := by simp [ξ,← Finset.sum_div,henergy,hB.ne']
  have floor (j) : s≤ξ j-1 := by
    have h := (le_div_iff₀ hB).mpr (hl j)
    change 1+s≤ξ j at h
    linarith only [h]
  have invSum : (∑j,(ξ j)⁻¹)=(m:ℝ)*(B*secondMoment (fun j=>(d j)⁻¹)) := by
    have inv (j) : (ξ j)⁻¹=B*‖(d j)⁻¹‖^2 := by simp [ξ,norm_inv,inv_pow,div_eq_mul_inv]
    simp_rw [inv]
    rw [← Finset.mul_sum,sum_sq_eq_card_mul_secondMoment hm]
    ring
  have h := symmetric_inverse_product_hermite ξ hp sum hs floor (δ:=δ)
    (invSum ▸ mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg m))
  have eq : (∏j,ξ j)=(∏j,‖d j‖^2)/B^m := by simp [ξ,Finset.prod_div_distrib]
  rw [eq,div_mul_eq_mul_div,div_le_one (pow_pos hB m)] at h
  exact h

/-- Use a certified trace gap and an upper bound for centered ordinary energy
without losing the degenerate case in which that energy vanishes. -/
theorem ordinary_gamma_bound {m : ℕ} (hm : 0<m) (d : Fin m → ℂ) (hne : ∀j,d j≠0)
    {A B Y C s G : ℝ} (hA : mean d=(A:ℂ)) (hB : secondMoment d=B)
    (hp : 0<B) (hY : B≤Y) (hc : B-A^2≤C) (hC : 0<C) (hs : -1≤s)
    (hl : ∀j,(1+s)*Y≤‖d j‖^2) (hG0 : 0≤G)
    (hG : G≤‖(A:ℂ)-(B:ℂ)*mean (fun j=>(d j)⁻¹)‖) :
    (∏j,‖d j‖^2)*(1+(m:ℝ)*hermiteCoeff s*(G^2/C))≤Y^m := by
  have sum := sum_sq_eq_card_mul_secondMoment hm d
  rw [hB] at sum
  have hy := pow_le_pow_left₀ hp.le hY m
  by_cases hv : 0<B-A^2
  · apply le_trans _ hy
    apply normalized_norm_product_hermite hm d hne hp sum hs
      (fun j=>(mul_le_mul_of_nonneg_left hY (by linarith only [hs])).trans (hl j))
    have cov := inverse_root_covariance hm d hne hA hB hv
    apply le_trans _ cov
    exact add_le_add le_rfl (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hG0 hG 2) hv hc)
  · have var := centeredVariance_nonneg hm d
    simp only [centeredVariance,hA,hB,Complex.norm_real,Real.norm_eq_abs,sq_abs] at var
    have zero := inverse_root_covariance_zero hm d hne hA hB (le_antisymm (le_of_not_gt hv) var)
    rw [zero,norm_zero] at hG
    rw [le_antisymm hG hG0]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,mul_zero,add_zero,mul_one]
    have ag := prod_le_mean_pow (Finset.univ : Finset (Fin m)) (fun j=>‖d j‖^2)
      (by simpa using hm) (fun j _=>sq_nonneg _)
    simp only [Finset.card_univ,Fintype.card_fin,sum,mul_div_cancel_left₀ _ (by exact_mod_cast hm.ne' : (m:ℝ)≠0)] at ag
    exact ag.trans hy

end Borcea.FiniteExclusions
