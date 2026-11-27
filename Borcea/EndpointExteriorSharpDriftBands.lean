import Borcea.EndpointExteriorSharpDriftSound
import Borcea.EndpointExteriorSharpDriftChecks

namespace Borcea
open ExteriorSharpDrift

/-- The three signed-drift bounds used on the marked annulus from six to thirteen. -/
theorem EndpointViolation.exterior_drift_lt_sharp_bands {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha : 6≤a) :
    let K := ((n:ℝ)-1)/a
    let M := ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
    (23≤K → K≤35 → M<12) ∧ (35≤K → K≤40 → M<10) ∧ (40≤K → K≤150 → M<9) := by
  intro K M
  refine ⟨fun hl hr => ?_,fun hl hr => ?_,fun hl hr => ?_⟩
  · apply V.exterior_sharp_drift_box hn ha ⟨184,280,0,374,12⟩ _ low_passes (by decide)
    · exact Or.inl (by change 21≤K; linarith only [hl])
    · norm_num; exact hl
    · norm_num; exact hr
    · rfl
    · norm_num
  · apply V.exterior_sharp_drift_box hn ha ⟨280,320,0,427,10⟩ _ middle_passes (by decide)
    · exact Or.inl (by change 21≤K; linarith only [hl])
    · norm_num; exact hl
    · norm_num; exact hr
    · rfl
    · norm_num
  · apply V.exterior_sharp_drift_box hn ha ⟨320,1200,0,1600,9⟩ _ high_passes (by decide)
    · exact Or.inl (by change 21≤K; linarith only [hl])
    · norm_num; exact hl
    · norm_num; exact hr
    · rfl
    · norm_num

end Borcea
