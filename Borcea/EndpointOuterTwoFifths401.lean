import Borcea.EndpointOuterAnnulus300
import Borcea.EndpointBridgeHigh399
import Borcea.EndpointMediumRatio400
import Borcea.EndpointMidModerate300
import Borcea.EndpointInterior300Complete

namespace Borcea
open BorceaVariance

/-- Every normalized violation from degree 401 is confined to the open disk of radius 2/5. -/
theorem EndpointViolation.radius_lt_two_fifths_from401 {m : ℕ} (hm : 400 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a) : a < 2/5 := by
  by_contra! ha
  have hc : (rootPoly z).derivative.roots.card=m := by
    rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := BorceaVariance.multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hc] at enum
  obtain ⟨ζ,hζ⟩ := enum
  have cap := (v.radius_lt_nine_quarters_from300 (by omega)).le
  have hA : a≤6 := by linarith only [cap]
  by_cases mod : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)
  · rcases le_total a (3/2) with h|h
    · exact v.moderate_two_fifths_to_three_halves (by omega) ζ hζ ha h mod
    · have re : 1/100≤(mean (reciprocalFamily a ζ)).re := by
        by_contra! low
        exact (v.hundredth_radius_gt_six_from300 (by omega) ζ hζ low.le).not_ge hA
      exact v.middle_annulus_moderate_from300 (by omega) ζ hζ h cap re mod
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by
    linarith only [le_of_not_ge mod]
  rcases le_total ((mean (reciprocalFamily a ζ)).re) (7/20*a*secondMoment (reciprocalFamily a ζ)) with mid|hi
  · exact v.medium_ratio_from400 hm ζ hζ ha cap lo mid
  · exact v.compact_ratio_high_399 (by omega) ζ hζ (by linarith only [ha]) hA hi
      (v.six_deviation_gt_from300 (by omega) hA ζ hζ).le

end Borcea
#print axioms Borcea.EndpointViolation.radius_lt_two_fifths_from401