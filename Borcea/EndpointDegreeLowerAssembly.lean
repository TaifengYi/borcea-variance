import Borcea.EndpointDegreeInnerReduction401
import Borcea.EndpointFifthThrough1001
import Borcea.EndpointMediumTwoFifthsToHalf

namespace Borcea
open BorceaVariance

/-- In degrees 300 through 400 the three remaining interval exclusions imply the full polynomial bound. -/
theorem endpoint_degreeBound_of_three_windows {m : ℕ} (hm : 299≤m) (hU : m≤400)
    {p : ℝ} (hp : 1≤p)
    (inner : ∀ {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
      (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
      1/5≤a → a≤19/50 → a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re → False)
    (high : ∀ {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
      (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
      19/50≤a → a≤9/4 → 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re → False)
    (middle : ∀ {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
      (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
      1/2≤a → a≤9/4 → a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re →
      (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ) → False) :
    DegreeBound (m+1) p := by
  apply endpoint_degreeBound_of_interior hm hp
  intro z i a v ζ hζ _ hA _
  have pos := v.drift_gt_from300 hm ζ hζ
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by linarith only [pos]
  by_cases small : a≤19/50
  · have lower := v.radius_gt_fifth_up_to1001 hm (by omega) ζ hζ
    exact inner v ζ hζ (by linarith only [lower]) small lo
  have low := le_of_not_ge small
  rcases le_total ((mean (reciprocalFamily a ζ)).re) (7/20*a*secondMoment (reciprocalFamily a ζ)) with mid|hi
  · by_cases seam : a≤2/5
    · exact v.medium_ratio_two_fifths_bridge hm (by omega) ζ hζ low seam lo mid
    by_cases half : a≤1/2
    · exact v.medium_ratio_two_fifths_to_half hm (by omega) ζ hζ (le_of_not_ge seam) half lo mid
    exact middle v ζ hζ (le_of_not_ge half) hA lo mid
  · exact high v ζ hζ low hA hi
end Borcea
#print axioms Borcea.endpoint_degreeBound_of_three_windows
