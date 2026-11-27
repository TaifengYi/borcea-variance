import Borcea.EndpointBridgeMiddle6000
import Borcea.EndpointBridgeHigh6000
import Borcea.EndpointHundredthCompact300
import Borcea.EndpointArchiveFourThousand

namespace Borcea
open BorceaVariance

/-- At degree 4000 and above every normalized counterexample has positive
real reciprocal mean exceeding one hundredth. -/
theorem EndpointViolation.real_mean_gt_hundredth_from4000 {m : ℕ} (hm : 4000≤m+1)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    1/100<(mean (reciprocalFamily a ζ)).re := by
  by_contra! lo
  exact (not_lt_of_ge (v.radius_lt_six_4000 hm).le) (v.hundredth_radius_gt_six_from300 (by omega) ζ hζ lo)

/-- At degree 6001 and above a normalized counterexample must lie strictly
inside the one remaining interval for the real reciprocal mean. -/
theorem EndpointViolation.positive_window_from6001 {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    1/100<(mean q).re ∧ (mean q).re<a*secondMoment q/6 := by
  have hA := v.radius_lt_six_4000 (by omega)
  have ha := (v.tenth_radius_gt_from300 (by omega) ζ hζ).le
  have hdev := (v.six_deviation_gt_from300 (by omega) hA.le ζ hζ).le
  refine ⟨v.real_mean_gt_hundredth_from4000 (by omega) ζ hζ,?_⟩
  by_contra! hi
  rcases le_total (mean (reciprocalFamily a ζ)).re (7/20*a*secondMoment (reciprocalFamily a ζ)) with h | h
  · exact v.compact_ratio_middle_6000 hm ζ hζ ha hA.le hi h hdev
  · exact v.compact_ratio_high_6000 hm ζ hζ ha hA.le h hdev

end Borcea
