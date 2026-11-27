import Borcea.EndpointMediumRatio400

namespace Borcea.MediumShape
open BorceaVariance

def WindowCover (L : ℚ) (M : ℕ) (b : Box) : Prop :=
  ∀ {a s ρ m j : ℝ}, (L:ℝ)≤a → m≤M → b.Contains a s ρ m j →
    ∃ c, Receipt c ∧ c.Contains a s ρ m j

theorem WindowCover.known {L : ℚ} {M : ℕ} {b : Box} (r : Receipt b) : WindowCover L M b :=
  fun _ _ hb => ⟨_,r,hb⟩

theorem WindowCover.below {L : ℚ} {M : ℕ} (b : Box) (e : b.radius.hi<L) : WindowCover L M b := by
  intro a s ρ m j ha hm hb
  exact ((Rat.cast_lt (K:=ℝ)).mpr e).not_ge (ha.trans hb.radius.2) |>.elim

theorem WindowCover.above {L : ℚ} {M : ℕ} (b : Box) (e : (M:ℚ)<b.degree.lo) : WindowCover L M b := by
  intro a s ρ m j ha hm hb
  have u : (M:ℝ)<b.degree.lo := by exact_mod_cast e
  exact u.not_ge (hb.degree.1.trans hm) |>.elim

theorem WindowCover.join {L : ℚ} {M : ℕ} (b : Box) (d : Axis) (t : ℚ) {x y : Box}
    (l : WindowCover L M x) (r : WindowCover L M y)
    (hx : x=left b d t) (hy : y=right b d t) : WindowCover L M b := by
  intro a s ρ m j ha hm hb
  subst x; subst y
  exact (contains_split hb d t).elim (l ha hm) (r ha hm)

theorem excludes_from299 {L : ℚ} (hL : 2/5≤L)
    (cover : WindowCover L 399 ⟨⟨2/5,9/4⟩,⟨0,1⟩,⟨1/6,7/20⟩,⟨299,500⟩,⟨0,1⟩⟩)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : (L:ℝ)≤a) (hA : a≤9/4)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  have low : (2/5:ℝ)≤a := by
    have t := (Rat.cast_le (K:=ℝ)).mpr hL
    push_cast at t
    exact t.trans ha
  by_cases big : 400≤m
  · exact v.medium_ratio_from400 big ζ hζ low hA hlo hhi
  have hm0 : 0<m := by omega
  obtain ⟨ρ,j,ray,hs,hs1,hj,hj1,cap,hρ,mean⟩ := physical_ray hm0 v ζ hζ hA
  have coeff := mul_pos v.radius_pos hs
  have rb : (1/6:ℝ)≤ρ ∧ ρ≤7/20 := by
    rw [hρ] at hlo hhi
    constructor
    · apply (mul_le_mul_iff_left₀ coeff).mp
      linarith only [hlo]
    · apply (mul_le_mul_iff_left₀ coeff).mp
      linarith only [hhi]
  have h399 : m≤399 := by omega
  obtain ⟨b,proof,hb⟩ := cover (s:=secondMoment (reciprocalFamily a ζ)) (ρ:=ρ) (j:=j)
    ha (by exact_mod_cast h399 : (m:ℝ)≤399) (by
    refine ⟨?_,?_,?_,?_,?_⟩
    · exact ⟨by simpa using low,by simpa using hA⟩
    · exact ⟨by simpa using hs.le,by simpa using hs1⟩
    · exact ⟨by simpa using rb.1,by simpa using rb.2⟩
    · constructor <;> simp only [Rat.cast_ofNat] <;> exact_mod_cast (by omega : _)
    · exact ⟨by simpa using hj,by simpa using hj1⟩)
  exact receipt_sound hm0 v ζ hζ rfl hρ cap hj mean ray proof hb

end Borcea.MediumShape
