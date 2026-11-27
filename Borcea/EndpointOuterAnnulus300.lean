import Borcea.EndpointOuterRadiusSevenHalves300
import Borcea.EndpointOuterPadeSound
import Borcea.EndpointOuterPadeBank4
import Borcea.EndpointOuterPadeBank5
import Borcea.EndpointOuterPadeBank6
import Borcea.EndpointArchiveExterior300

namespace Borcea
open BorceaVariance

/-- All reciprocal drifts are excluded on the entire outer compact annulus,
including degree three hundred itself. -/
theorem EndpointViolation.outer_annulus_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (V : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 9/4≤a) (hA : a≤6) : False := by
  rcases le_total a (7/2) with small|large
  · exact V.outer_annulus_seven_halves_from300 hm ζ hζ ha small
  rcases le_total m 10000 with mhi|mh
  · rcases le_total (mean (reciprocalFamily a ζ)).re (1/100) with low|pos
    · exact (V.hundredth_radius_gt_six_from300 hm ζ hζ low).not_ge hA
    have use {L U : ℚ} (cov : OuterPade.Covers ⟨L,U,0,2,0,1⟩) (hl : (L:ℝ)≤a) (hu : a≤(U:ℝ)) :
        False := OuterPade.excludes hm mhi V ζ hζ large hA pos cov hl hu
    rcases le_total a 4 with four|four
    · exact use OuterPade.covered4 (by simpa using large) (by simpa using four)
    rcases le_total a 5 with five|five
    · exact use OuterPade.covered5 (by simpa using four) (by simpa using five)
    exact use OuterPade.covered6 (by simpa using five) (by simpa using hA)
  · exact V.outer_annulus_from600 (by omega) ζ hζ ha hA

/-- Every normalized endpoint violation in degree at least 300 would have its
marked zero strictly inside the disk of radius nine quarters. -/
theorem EndpointViolation.radius_lt_nine_quarters_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (V : EndpointViolation z i a) : a<9/4 := by
  by_contra! ha
  have hc : (rootPoly z).derivative.roots.card=m := by
    rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := BorceaVariance.multiset_fin_enumeration (rootPoly z).derivative.roots
  rw [hc] at enum
  obtain ⟨ζ,hζ⟩ := enum
  exact V.outer_annulus_from300 hm ζ hζ ha (V.radius_lt_six_archive_300 (by omega)).le

end Borcea

#print axioms Borcea.EndpointViolation.outer_annulus_from300
#print axioms Borcea.EndpointViolation.radius_lt_nine_quarters_from300
