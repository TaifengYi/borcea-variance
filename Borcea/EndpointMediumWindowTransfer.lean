import Borcea.EndpointMediumWindowCover

namespace Borcea.MediumShape
open BorceaVariance

theorem excludes_window_from299 {L U : ℚ} (hL : 2/5≤L) (hU : U≤9/4)
    (cover : WindowCover L 399 ⟨⟨2/5,U⟩,⟨0,1⟩,⟨1/6,7/20⟩,⟨299,500⟩,⟨0,1⟩⟩)
    {m : ℕ} (hm : 299≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ}
    (v : EndpointViolation z i a) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : (L:ℝ)≤a) (hA : a≤(U:ℝ))
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  have low : (2/5:ℝ)≤a := by
    have t := (Rat.cast_le (K:=ℝ)).mpr hL
    push_cast at t
    exact t.trans ha
  have high : a≤9/4 := hA.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr hU)
  by_cases big : 400≤m
  · exact v.medium_ratio_from400 big ζ hζ low high hlo hhi
  have hm0 : 0<m := by omega
  obtain ⟨ρ,j,ray,hs,hs1,hj,hj1,cap,hρ,mean⟩ := physical_ray hm0 v ζ hζ high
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
