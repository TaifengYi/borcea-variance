import Borcea.EndpointOuterAnnulus300
import Borcea.EndpointBridgeRadius105

namespace Borcea
open BorceaVariance

/-- It suffices to exclude normalized interior configurations satisfying
the strict median determinant and small-real-drift restrictions. -/
theorem endpoint_degreeBound_of_interior {m : ℕ} (hm : 299≤m)
    {p : ℝ} (hp : 1≤p)
    (interior : ∀ {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}, EndpointViolation z i a →
      ∀ (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
      21/200≤a → a≤9/4 → 1/100≤(mean (reciprocalFamily a ζ)).re → False) :
    DegreeBound (m+1) p := by
  intro z i
  by_contra bad
  obtain ⟨y,a,v⟩ := normalize_endpoint_violation (by omega : 149≤m+1) hp z i bad
  have hcard : (rootPoly y).derivative.roots.card=m := by
    rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have en := BorceaVariance.multiset_fin_enumeration (rootPoly y).derivative.roots
  rw [hcard] at en
  obtain ⟨ζ,hζ⟩ := en
  have hA := v.radius_lt_nine_quarters_from300 hm
  have hlo : 1/100≤(mean (reciprocalFamily a ζ)).re := by
    by_contra! low
    linarith only [v.hundredth_radius_gt_six_from300 hm ζ hζ low.le,hA]
  exact interior v ζ hζ (by linarith only [v.radius_gt_105_milli_from300 hm ζ hζ]) hA.le hlo

end Borcea
