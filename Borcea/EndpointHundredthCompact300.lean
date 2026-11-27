import Borcea.EndpointInnerHundredthComplete
import Borcea.EndpointOuterPositiveComplete

namespace Borcea
open BorceaVariance

/-- Across the disk of radius six, no normalized violation has a real
reciprocal mean at most one hundredth from degree 300 onward. -/
theorem EndpointViolation.hundredth_radius_gt_six_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hi : (mean (reciprocalFamily a ζ)).re≤1/100) : 6<a := by
  have h2 := v.hundredth_radius_gt_two_from300 hm ζ hζ hi
  by_contra! h6
  have ha : 1/10≤a := by linarith only [h2]

  rcases le_total (mean (reciprocalFamily a ζ)).re (1/300) with lo|lo
  · exact v.compact_low_drift_from300 hm ha h6 ζ hζ lo
  have hs := v.hundredth_mark_times_second_moment (by omega) ha h6 ζ hζ hi
  exact v.outer_low_positive_from300 hm ζ hζ h2.le h6 lo hi (by linarith only [hi,hs])

end Borcea
