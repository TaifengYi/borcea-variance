import Borcea.CentroidFactorGap
import Borcea.CentroidSmallClosure
import Borcea.CentroidMiddleClosure
import Borcea.CentroidFarClosure
import Borcea.StrictCounterexample
import Borcea.Monotonicity

namespace Borcea
open BorceaVariance

/-- The fixed-exponent theorem in every degree above an explicit uniform cutoff.
The three centroid-radius cases use the same strict counterexample normalization. -/
theorem degreeBound_large_centroid {n : ℕ} (hn : 10^20 ≤ n) {p : ℝ} (hp : 33/20 ≤ p) :
    DegreeBound n p := by
  apply DegreeBound.mono (p := 33/20) _ (by norm_num) hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  intro z i
  by_contra hbad
  obtain ⟨y,a,c,ha,hi,hz,hcost,hf⟩ :=
    normalize_strict_counterexample (by omega : 2 ≤ m+1) (by norm_num : (0:ℝ)<33/20) z i hbad
  have hw (w : ℂ) (h : (rootPoly y).derivative.eval w=0) := (hf w h).le
  have hfour := FiniteExclusions.outer_mark_lt_four (by omega) y i a hi c hz hcost hw
  by_cases hsmall : a ≤ 1/8
  · have hnR : (10^20:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hn
    have hlog : 40 ≤ Real.log ((m:ℝ)+1) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      calc
        Real.exp 40 = (Real.exp 1)^40 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3:ℝ)^40 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
        _ ≤ _ := le_trans (by norm_num : (3:ℝ)^40 ≤ 10^20) hnR
    have hcard : (rootPoly y).derivative.roots.card = m := by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_derivative]
      simp [rootPoly]
    have h := multiset_fin_enumeration (rootPoly y).derivative.roots
    rw [hcard] at h
    obtain ⟨ζ,hζ⟩ := h
    have hfar (j : Fin m) : 1 ≤ ‖(a:ℂ)-ζ j‖ := by
      have hmem : ζ j ∈ (rootPoly y).derivative.roots := by rw [← hζ]; simp
      simpa only [hi,dist_eq_norm] using hw _ (Polynomial.isRoot_of_mem_roots hmem)
    have hc' : (∑ j, ‖y j-c‖^(33/20:ℝ)) ≤ (m+1:ℕ) := by
      simpa only [dist_eq_norm] using hcost.le
    exact centroid_small_exclusion (by omega) hlog y i ha hsmall hi c hz hc' hw ζ hζ
      (physical_centroid_factor_gap (by omega) y c hz hc' a ha ζ hζ hfar)
  · exact FiniteExclusions.centroid_middle_exclusion hn y i a (le_of_not_ge hsmall) hfour.le
      hi c hz hcost hf

end Borcea
