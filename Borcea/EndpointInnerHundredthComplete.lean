import Borcea.EndpointInnerHundredthRadius
import Borcea.EndpointInnerGapOuter300
import Borcea.EndpointInnerGapDiagonal300

namespace Borcea
open BorceaVariance

/-- A normalized violation of degree at least 300 whose real reciprocal mean
is at most one hundredth has its marked root strictly beyond radius two. -/
theorem EndpointViolation.hundredth_radius_gt_two_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : 2<a := by
  by_contra! ha2
  obtain ⟨ha15,mid,_⟩ := v.hundredth_inner_radius_from300 hm ζ hζ hhi
  have hμ : 1/300≤(mean (reciprocalFamily a ζ)).re := by
    by_contra! h
    exact v.compact_low_drift_from300 hm (by linarith only [ha15]) (by linarith only [ha2]) ζ hζ h.le
  rcases mid with low|high
  · exact v.diagonal_low_positive_window_300 hm ζ hζ ha15.le low.le hμ hhi
  · exact v.outer_gap_low_positive_window_300 hm ζ hζ high.le ha2 hμ hhi

end Borcea

