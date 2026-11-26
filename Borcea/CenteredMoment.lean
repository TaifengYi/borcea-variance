import Borcea.UpperRange
import Borcea.SharpMoment

/-! Ordinary-root moment and two-site support estimates at p = 33/20. -/

namespace Borcea.MomentCertificate

private theorem secondMoment_twoPoint : TwoPointControl (8/5) (1029/1000) (20/33*(8/5)) := by
  apply twoPointControl_of_coefficient (by norm_num) (by norm_num)
  intro x y hx hy hm
  have bound := (twoPointRatio_lt_unit hx (by linarith)).le
  rw [ratio, show 1-x=y by linarith] at bound
  norm_num [momentCoefficient]
  exact bound

/-- Two centered sites with masses x and y and separation L. The distances
A and B from the two sites to any trial center satisfy L ≤ A+B. -/
theorem twoPointMoment {x y L A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hmass : x+y=1)
    (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hsep : L ≤ A+B) :
    x * (y*L)^(8/5:ℝ) + y * (x*L)^(8/5:ℝ) ≤
      (1029/1000:ℝ) * (x*A^(33/20:ℝ) + y*B^(33/20:ℝ))^(32/33:ℝ) := by
  have h := secondMoment_twoPoint hx hy hmass hL hA hB hsep
  norm_num at h
  exact h

/-- Centered 8/5-moment budget at p = 33/20 for any finite complex tuple
whose p-cost is at most one at a trial center. Both sums use counting measure. -/
theorem centeredMoment_budget {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i - c‖ ^ (33/20:ℝ) ≤ n) :
    ∑ i, ‖z i‖ ^ (8/5:ℝ) ≤ (1029/1000:ℝ)*n :=
  centeredMoment_of_twoPoint (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    secondMoment_twoPoint z c hz hcost

/-- Lower bound for the full centered moment from two indexed sites. The other
`n-2` sites have prescribed sum by the centroid condition. -/
theorem ordinaryPair_le_moment {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ)
    (hz : ∑ i, z i = 0) {i j : Fin n} (hij : j ≠ i) {s : ℝ} (hs : 1 ≤ s) :
    ‖z i‖ ^ s + ‖z j‖ ^ s + ((n-2:ℕ):ℝ)^(1-s) * ‖z i+z j‖^s ≤
      ∑ k, ‖z k‖ ^ s := by
  classical
  let T := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  have split {M : Type} [AddCommMonoid M] (f : Fin n → M) :
      (∑ k, f k) = f i + f j + ∑ k ∈ T, f k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj, ← add_assoc]
  have hcard : T.card = n-2 := by
    simp [T,Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ i)]
    omega
  have hcardpos : 0 < ((n-2:ℕ):ℝ) := by exact_mod_cast (show 0 < n-2 by omega)
  have hsum : z i+z j = -(∑ k ∈ T, z k) :=
    eq_neg_of_add_eq_zero_left ((split z).symm.trans hz)
  have hp := Real.rpow_sum_le_const_mul_sum_rpow T (fun k => ‖z k‖) hs
  simp only [abs_of_nonneg (norm_nonneg _), hcard] at hp
  have h' := (Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le T z) (by linarith : 0 ≤ s)).trans hp
  have hcancel : ((n-2:ℕ):ℝ)^(1-s) * ((n-2:ℕ):ℝ)^(s-1) = 1 := by
    rw [← Real.rpow_add hcardpos, show 1-s+(s-1)=0 by ring, Real.rpow_zero]
  have hb := mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hcardpos.le (1-s))
  rw [← mul_assoc,hcancel,one_mul] at hb
  rw [split, hsum, norm_neg]
  linarith

/-- The ordinary support test used by the 33/20 checker, at the second
centered exponent S = 8/5. -/
theorem ordinaryPair_budget {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n)
    {i j : Fin n} (hij : j ≠ i) :
    ‖z i‖^(8/5:ℝ) + ‖z j‖^(8/5:ℝ) +
      ((n-2:ℕ):ℝ)^(-3/5:ℝ)*‖z i+z j‖^(8/5:ℝ) ≤ (1029/1000:ℝ)*n := by
  have hp := ordinaryPair_le_moment hn z hz hij (by norm_num : (1:ℝ) ≤ 8/5)
  norm_num at hp
  simpa only [neg_div] using hp.trans (centeredMoment_budget z c hz hcost)

/-- The ordinary support test at the first centered exponent t = 19/13. -/
theorem ordinaryPair_sharpBudget {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n)
    {i j : Fin n} (hij : j ≠ i) :
    ‖z i‖^(19/13:ℝ) + ‖z j‖^(19/13:ℝ) +
      ((n-2:ℕ):ℝ)^(-6/13:ℝ)*‖z i+z j‖^(19/13:ℝ) ≤ n := by
  have hp := ordinaryPair_le_moment hn z hz hij (by norm_num : (1:ℝ) ≤ 19/13)
  norm_num at hp
  simpa only [neg_div] using hp.trans (sharpCenteredMoment_budget z c hz hcost)

end Borcea.MomentCertificate
