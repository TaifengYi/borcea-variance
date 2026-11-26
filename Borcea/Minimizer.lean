import Borcea.Variance

namespace Borcea

/-- The center minimizing the empirical p-cost exists even when sites
coincide. At exponent one this gives a geometric median. -/
theorem exists_variance_center {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℂ, (∀ d : ℂ, (∑ j, dist (z j) c^p) ≤ ∑ j, dist (z j) d^p) ∧
      variance p z = ((∑ j, dist (z j) c^p) / (n:ℝ))^p⁻¹ := by
  let i : Fin n := ⟨0, hn⟩
  let F := fun d : ℂ => ∑ j, dist (z j) d ^ p
  have hF (d : ℂ) : 0 ≤ F d := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _
  let R := (F (z i))^p⁻¹
  have hR : 0 ≤ R := Real.rpow_nonneg (hF _) _
  have cont : Continuous F := continuous_finsetSum _ fun j _ =>
    (Real.continuous_rpow_const hp.le).comp (continuous_const.dist continuous_id)
  have hbase : z i ∈ Metric.closedBall (z i) R := Metric.mem_closedBall_self hR
  obtain ⟨c, _, hc⟩ := (isCompact_closedBall (z i) R).exists_isMinOn ⟨_, hbase⟩ cont.continuousOn
  have low (d : ℂ) : F c ≤ F d := by
    by_cases hd : d ∈ Metric.closedBall (z i) R
    · exact hc hd
    · have hdist : R < dist (z i) d := by simpa [Metric.mem_closedBall, dist_comm] using hd
      have hcost : F (z i) < dist (z i) d^p := by
        by_contra! h
        exact hdist.not_ge ((Real.le_rpow_inv_iff_of_pos dist_nonneg (hF _) hp).mpr h)
      exact (hc hbase).trans (hcost.le.trans (Finset.single_le_sum
        (fun j _ => Real.rpow_nonneg (dist_nonneg (x:=z j) (y:=d)) p) (Finset.mem_univ i)))
  refine ⟨c, low, le_antisymm ?_ ?_⟩
  · apply ciInf_le _ c
    exact ⟨0, by rintro _ ⟨d, rfl⟩; positivity⟩
  · exact le_ciInf fun d => Real.rpow_le_rpow
      (div_nonneg (hF c) (Nat.cast_nonneg _)) (div_le_div_of_nonneg_right (low d) (Nat.cast_nonneg _))
      (inv_nonneg.mpr hp.le)

end Borcea
