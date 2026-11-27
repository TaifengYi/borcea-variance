import Borcea.EndpointHighDriftSound
import Borcea.EndpointBridgeHigh500
import Borcea.EndpointOuterAnnulus300
import Borcea.EndpointLowSignedCertificates

namespace Borcea.HighDrift
open MediumShape

/-- Every physical point above the indicated radius has a checked enclosing slab. -/
def RadiusCover (L : ℚ) (b : Slab) : Prop :=
  ∀ {a s ρ m j D : ℝ}, (L : ℝ) ≤ a → fits b a s ρ m j D →
    ∃ c, Check c ∧ fits c a s ρ m j D

theorem RadiusCover.checked {L : ℚ} {b : Slab} (h : Check b) : RadiusCover L b :=
  fun _ hb => ⟨b, h, hb⟩

theorem RadiusCover.below {L : ℚ} (b : Slab) (h : b.box.radius.hi < L) :
    RadiusCover L b := by
  intro a s ρ m j D hL hb
  exact ((Rat.cast_lt (K := ℝ)).mpr h).not_ge (hL.trans hb.1.radius.2) |>.elim

theorem RadiusCover.splitBox {L : ℚ} (b : Slab) (d : Axis) (t : ℚ)
    (hl : RadiusCover L ⟨left b.box d t,b.lo,b.hi⟩)
    (hr : RadiusCover L ⟨right b.box d t,b.lo,b.hi⟩) : RadiusCover L b := by
  intro a s ρ m j D hL hb
  rcases contains_split hb.1 d t with h|h
  · exact hl hL ⟨h,hb.2⟩
  · exact hr hL ⟨h,hb.2⟩

theorem RadiusCover.splitD {L : ℚ} (b : Slab) (t : ℚ)
    (hl : RadiusCover L {b with hi := t}) (hr : RadiusCover L {b with lo := t}) :
    RadiusCover L b := by
  intro a s ρ m j D hL hb
  rcases le_total D (t : ℝ) with h|h
  · exact hl hL ⟨hb.1,hb.2.1,Or.inr h⟩
  · exact hr hL ⟨hb.1,h,hb.2.2⟩

end Borcea.HighDrift

namespace Borcea
open BorceaVariance HighDrift

theorem EndpointViolation.high_ratio_of_radius_cover {L : ℚ} (hL : 19/50 ≤ L)
    (cover : RadiusCover L ⟨⟨⟨19/50,9/4⟩,⟨0,1⟩,⟨7/20,4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : (L : ℝ)≤a)
    (hμ : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re) : False := by
  have low : 38/100 ≤ a := by
    have e := (Rat.cast_le (K := ℝ)).mpr hL
    push_cast at e
    linarith only [e,ha]
  have upper := (v.radius_lt_nine_quarters_from300 hm).le
  have six : a ≤ 6 := by linarith only [upper]
  have dev := (v.six_deviation_gt_from300 hm six ζ hζ).le
  by_cases large : 500 ≤ m
  · exact v.compact_ratio_high_500 large ζ hζ low six hμ dev
  refine exclude_high_window_of_cover (by omega : 0<m) v ζ hζ low upper ⟨299,500⟩ ?_ hμ dev ?_
  · norm_num only [FiniteCells.Interval.Contains,Rat.cast_ofNat]
    constructor
    · exact_mod_cast hm
    · exact_mod_cast (by omega : m≤500)
  · intro s ρ j D hb
    exact cover ha hb

end Borcea
