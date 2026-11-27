import Borcea.EndpointInnerLowWindowBand300
import Borcea.EndpointInnerFifteenWindow300
import Borcea.EndpointInnerLowWindowLargerDegree
import Borcea.EndpointOuterWindowComplete
import Borcea.EndpointTenthFockComplete

namespace Borcea
open BorceaVariance

/-- Remaining inner radii in the complete real-drift strip μ ≤ 1/100.
The logarithmic-mass Fock interval and the finite Gaussian windows meet at
radius 0.15 from degree 2501. -/
theorem EndpointViolation.hundredth_inner_radius_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) :
    3/20<a ∧ (a<29/100 ∨ 124/100<a) ∧
    (600≤m → a<22/100 ∨ 14/10<a) ∧ (1000≤m → a<18/100 ∨ 15/10<a) ∧
    (2500≤m → 17/10<a) := by
  have ha := (v.tenth_radius_gt_from300 hm ζ hζ).le
  by_cases h6 : a≤6
  swap
  · exact ⟨by linarith,Or.inr (by linarith),fun _=>Or.inr (by linarith),
      fun _=>Or.inr (by linarith),fun _=>by linarith⟩
  have hμ : 1/300≤(mean (reciprocalFamily a ζ)).re := by
    by_contra! h
    exact v.compact_low_drift_from300 hm ha h6 ζ hζ h.le
  have h15 : 3/20<a := lt_of_not_ge fun hh=>v.fifteen_low_positive_window_300 hm ζ hζ ha hh hμ hhi
  refine ⟨h15,?_,?_,?_,?_⟩
  · by_contra! h
    exact v.inner_low_positive_window_300 hm ζ hζ h.1 h.2 hμ hhi
  · intro hd
    by_contra! h
    exact v.inner_low_positive_window_600 hd ζ hζ (by linarith only [h.1]) (by linarith only [h.2]) hμ hhi
  · intro hd
    by_contra! h
    exact v.inner_low_positive_window_1000 hd ζ hζ (by linarith only [h.1]) (by linarith only [h.2]) hμ hhi
  · intro hd
    by_contra! h
    exact v.inner_low_positive_window_2500 hd ζ hζ (by linarith only [h15]) (by linarith only [h]) hμ hhi

end Borcea

