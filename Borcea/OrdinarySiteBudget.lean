import Borcea.SeventeenTenths
import Mathlib.Analysis.MeanInequalities

namespace Borcea.FiniteExclusions

/-- After fixing two ordinary roots, the centroid determines the mean of the
remaining roots. Their convex power cost restricts the angle between the two
fixed roots in each ordinary support calculation. -/
theorem ordinary_site_budget {n : ℕ} (hn : 3≤n) (z : Fin n → ℂ) (i j : Fin n)
    (hji : j≠i) (hc : ∑k,z k=0) {t budget : ℝ} (ht : 1≤t)
    (hbudget : ∑k,‖z k‖^t≤budget) :
    let m : ℝ := (n-2:ℕ)
    ‖z i‖^t+‖z j‖^t+m*(‖z i+z j‖/m)^t ≤ budget := by
  classical
  intro m
  let S := (Finset.univ.erase i).erase j
  have hj : j∈(Finset.univ : Finset (Fin n)).erase i := Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩
  have hcard : S.card=n-2 := by simp [S,Finset.card_erase_of_mem,hj,Nat.sub_sub]
  have hm : 0<m := by dsimp [m]; exact_mod_cast (show 0<n-2 by omega)
  have sum_site {A : Type} [AddCommMonoid A] (f : Fin n → A) :
      (∑k∈S,f k)+f j+f i=∑k,f k := by
    rw [Finset.sum_erase_add (Finset.univ.erase i) f hj,Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hsum := (sum_site z).trans hc
  have sumZ : (∑k∈S,z k)= -(z i+z j) := by linear_combination hsum
  have hz : ‖z i+z j‖ ≤ ∑k∈S,‖z k‖ := by
    simpa only [sumZ,norm_neg] using norm_sum_le S z
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow S (fun _ : Fin n => m⁻¹)
    (fun k => ‖z k‖) (fun _ _ => inv_nonneg.mpr hm.le)
    (by simp [hcard,m,nsmul_eq_mul,hm.ne'] : ∑k∈S,m⁻¹=1)
    (fun _ _ => norm_nonneg _) ht
  simp only [← Finset.mul_sum,← div_eq_inv_mul] at hJ
  rw [← Finset.sum_div,← Finset.sum_div] at hJ
  have hlt := (Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hm.le)
    (div_le_div_of_nonneg_right hz hm.le) (zero_le_one.trans ht)).trans hJ
  have bound := (le_div_iff₀ hm).mp hlt
  have total := (sum_site (fun k => ‖z k‖^t)).le.trans hbudget
  linarith only [bound,total]

end Borcea.FiniteExclusions
