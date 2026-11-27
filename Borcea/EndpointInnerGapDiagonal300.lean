import Borcea.EndpointInnerGapDiagonalStats

namespace Borcea
open BorceaVariance

/-- Each row specifies a marked-radius interval, two reciprocal-mass estimates,
two size estimates, angular curvature, and the finite integration window. -/
private def diagonalRow : Fin 8 → InnerLowWindowCell
  | 0 => ⟨0.15, 0.1661, 0.9979, 1.0043, 326, 0.05539, 0.17853, 0.692, 0.15, 0.30939⟩
  | 1 => ⟨0.1661, 0.192, 0.9975, 1.0051, 297, 0.05803, 0.20496, 0.7177, 0.166, 0.31258⟩
  | 2 => ⟨0.192, 0.2281, 0.9969, 1.0063, 297, 0.05803, 0.2419, 0.7501, 0.19, 0.3144⟩
  | 3 => ⟨0.2281, 0.2494, 0.9965, 1.0071, 296, 0.05813, 0.26376, 0.7831, 0.192, 0.3297⟩
  | 4 => ⟨0.2494, 0.2594, 0.9964, 1.0073, 296, 0.05813, 0.27398, 0.7981, 0.192, 0.3372⟩
  | 5 => ⟨0.2594, 0.2635, 0.9963, 1.0075, 296, 0.05813, 0.27821, 0.8043, 0.193, 0.3397⟩
  | 6 => ⟨0.2635, 0.273, 0.9961, 1.0079, 296, 0.05813, 0.27768, 0.8066, 0.193, 0.34085⟩
  | 7 => ⟨0.273, 0.29, 0.9958, 1.0085, 296, 0.05813, 0.27297, 0.8118, 0.193, 0.34345⟩

private theorem diagonal_valid (j : Fin 8) : (diagonalRow j).DiagonalValid := by
  fin_cases j <;> decide +kernel

/-- From degree 300 the complete real-drift strip from 1/300 through 1/100
is excluded on the stated closed radius interval. -/
theorem EndpointViolation.diagonal_low_positive_window_300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/20≤a) (hu : a≤29/100)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 8) (h₁ : ((diagonalRow j).l:ℝ)≤a) (h₂ : a≤((diagonalRow j).u:ℝ)) :=
    (diagonalRow j).excludesDiagonal (diagonal_valid j) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(0.1661:ℝ)
  · apply cell 0 <;> norm_num [diagonalRow] <;> linarith
  by_cases h1 : a≤(0.192:ℝ)
  · apply cell 1 <;> norm_num [diagonalRow] <;> linarith
  by_cases h2 : a≤(0.2281:ℝ)
  · apply cell 2 <;> norm_num [diagonalRow] <;> linarith
  by_cases h3 : a≤(0.2494:ℝ)
  · apply cell 3 <;> norm_num [diagonalRow] <;> linarith
  by_cases h4 : a≤(0.2594:ℝ)
  · apply cell 4 <;> norm_num [diagonalRow] <;> linarith
  by_cases h5 : a≤(0.2635:ℝ)
  · apply cell 5 <;> norm_num [diagonalRow] <;> linarith
  by_cases h6 : a≤(0.273:ℝ)
  · apply cell 6 <;> norm_num [diagonalRow] <;> linarith
  apply cell 7 <;> norm_num [diagonalRow] <;> linarith

end Borcea

