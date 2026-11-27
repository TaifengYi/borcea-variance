import Borcea.EndpointExteriorDriftBoxSound
import Borcea.EndpointExteriorDriftBoxChecks
import Borcea.EndpointExteriorDriftBoxTwelve

namespace Borcea
open ExteriorDriftBoxes

/-- The exterior signed-drift bounds. The low-ratio interval uses a mark of
radius at least thirteen. All three higher intervals hold from radius six. -/
theorem EndpointViolation.exterior_drift_lt_certified_bands {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha : 6≤a)
    (hwin : 21≤((n:ℝ)-1)/a ∨ 13≤a ∧ 47/4≤((n:ℝ)-1)/a)
    (htop : ((n:ℝ)-1)/a≤350) :
    let K := ((n:ℝ)-1)/a
    let M := ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
    (K≤21 → M<13) ∧ (21≤K → K≤60 → M<15) ∧
      (60≤K → K≤150 → M<12) ∧ (150≤K → M<10) := by
  intro K M
  have hstart : (11:ℝ)≤K := hwin.elim (fun h => by change 21≤K at h; linarith only [h])
    (fun h => by have hh : 47/4≤K := h.2; linarith only [hh])
  refine ⟨fun hk => ?_,fun hk hkt => ?_,fun hk hkt => ?_,fun hk => ?_⟩
  · exact V.exterior_signed_drift_box hn ha ⟨11,21,0,28,13⟩ _ twelve_passes (by decide) hwin hstart hk rfl (by norm_num)
  · exact V.exterior_signed_drift_box hn ha ⟨21,60,0,80,15⟩ _ low_passes (by decide) hwin hk hkt rfl (by norm_num)
  · exact V.exterior_signed_drift_box hn ha ⟨60,150,0,200,12⟩ _ middle_passes (by decide) hwin hk hkt rfl (by norm_num)
  · exact V.exterior_signed_drift_box hn ha ⟨150,350,0,467,10⟩ _ high_passes (by decide) hwin hk htop rfl (by norm_num)

end Borcea
