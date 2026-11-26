import Borcea.CentroidMiddle300
import Borcea.CentroidSmall300
import Borcea.CentroidFarClosure
import Borcea.StrictCounterexample

namespace Borcea

/-- The fixed-exponent part of the manuscript in every degree from 300. -/
theorem degreeBound_seventeenTenths_from300 {n : ℕ} (hn : 300≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  apply DegreeBound.mono (p := 17/10) _ (by norm_num) hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  intro z i
  by_contra hbad
  obtain ⟨y,a,c,ha,hi,hz,hcost,hf⟩ :=
    normalize_strict_counterexample (by omega : 2≤m+1) (by norm_num : (0:ℝ)<17/10) z i hbad
  have hw (w : ℂ) (h : (rootPoly y).derivative.eval w=0) := (hf w h).le
  have h33 := trial_cost_mono_unit (by omega : 0<m+1) (by norm_num : (0:ℝ)<33/20)
    (by norm_num : (33/20:ℝ)≤17/10) (fun j => dist (y j) c) (fun _ => dist_nonneg) hcost
  have hfour := FiniteExclusions.outer_mark_lt_four (by omega) y i a hi c hz h33 hw
  by_cases hsmall : a ≤ 3/16
  · have hcard : (rootPoly y).derivative.roots.card=m := by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
      simp [rootPoly]
    have he := BorceaVariance.multiset_fin_enumeration (rootPoly y).derivative.roots
    rw [hcard] at he
    obtain ⟨ζ,hζ⟩ := he
    have hfar (j : Fin m) : 1≤‖(a:ℂ)-ζ j‖ := by
      have hmem : ζ j∈(rootPoly y).derivative.roots := by rw [← hζ]; simp
      simpa only [hi,dist_eq_norm] using hw _ (Polynomial.isRoot_of_mem_roots hmem)
    have hcost' : ∑j, ‖y j-c‖^(33/20:ℝ)≤(m+1:ℕ) := by simpa only [dist_eq_norm] using h33.le
    exact centroid_small_exclusion_300 (by omega) y i ha hsmall hi c hz hcost' hw ζ hζ
      (physical_centroid_factor_gap (by omega) y c hz hcost' a ha ζ hζ hfar)
  · exact FiniteExclusions.centroid_middle_300 (by omega) y i a (le_of_not_ge hsmall)
      hfour.le hi c hz hcost hf

end Borcea
