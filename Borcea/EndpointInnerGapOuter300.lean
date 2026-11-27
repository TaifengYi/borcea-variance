import Borcea.EndpointInnerGapOuterStats

namespace Borcea
open BorceaVariance

/-- Each row specifies a marked-radius interval, two reciprocal-mass estimates,
two size estimates, angular curvature, and the finite integration window. -/
private def outerGapRow : Fin 4 → InnerLowWindowCell
  | 0 => ⟨1.24, 1.49, 7.5269, 1.6876, 177, 0.07517, 0.21433, 0.878, 0.236, 0.35015⟩
  | 1 => ⟨1.49, 1.74, 3.4105, 1.8645, 160, 0.07906, 0.21602, 0.8753, 0.244, 0.34372⟩
  | 2 => ⟨1.74, 1.931, 2.128, 2.0335, 147, 0.08248, 0.21802, 0.8719, 0.251, 0.33752⟩
  | 3 => ⟨1.931, 2, 1.6304, 2.0891, 143, 0.08363, 0.21261, 0.8731, 0.253, 0.33682⟩

private theorem outerGap_valid (j : Fin 4) : (outerGapRow j).OuterGapValid := by
  fin_cases j <;> decide +kernel

/-- From degree 300 the complete real-drift strip from 1/300 through 1/100
is excluded on the stated closed radius interval. -/
theorem EndpointViolation.outer_gap_low_positive_window_300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 124/100≤a) (hu : a≤2)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 4) (h₁ : ((outerGapRow j).l:ℝ)≤a) (h₂ : a≤((outerGapRow j).u:ℝ)) :=
    (outerGapRow j).excludesOuterGap (outerGap_valid j) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(1.49:ℝ)
  · apply cell 0 <;> norm_num [outerGapRow] <;> linarith
  by_cases h1 : a≤(1.74:ℝ)
  · apply cell 1 <;> norm_num [outerGapRow] <;> linarith
  by_cases h2 : a≤(1.931:ℝ)
  · apply cell 2 <;> norm_num [outerGapRow] <;> linarith
  apply cell 3 <;> norm_num [outerGapRow] <;> linarith

end Borcea

