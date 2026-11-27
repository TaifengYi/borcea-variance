import Borcea.EndpointInnerLowWindow300

namespace Borcea
open BorceaVariance

/-- Each row specifies a marked-radius interval, two reciprocal-mass estimates,
two size estimates, angular curvature, and the finite integration window. -/
private def innerWindowRow : Fin 11 → InnerLowWindowCell
  | 0 => ⟨0.29, 0.31, 0.9954, 1.01, 296, 0.05813, 0.26524, 0.82, 0.193, 0.34755⟩
  | 1 => ⟨0.31, 0.35, 0.9945, 1.012, 295, 0.05823, 0.25705, 0.828, 0.194, 0.35095⟩
  | 2 => ⟨0.35, 0.45, 0.9917, 1.017, 294, 0.05833, 0.24311, 0.843, 0.195, 0.35784⟩
  | 3 => ⟨0.45, 0.6, 0.9852, 1.031, 290, 0.05873, 0.21736, 0.867, 0.197, 0.36864⟩
  | 4 => ⟨0.6, 0.8, 0.9648, 1.075, 278, 0.05998, 0.19627, 0.885, 0.2, 0.37583⟩
  | 5 => ⟨0.8, 1, 0.8999, 1.235, 242, 0.06429, 0.19528, 0.888, 0.211, 0.37065⟩
  | 6 => ⟨1, 1.1, 0.8445, 1.403, 213, 0.06852, 0.19842, 0.887, 0.222, 0.36339⟩
  | 7 => ⟨1.1, 1.17, 0.8036, 1.549, 193, 0.07199, 0.20887, 0.881, 0.229, 0.35605⟩
  | 8 => ⟨1.17, 1.2, 0.7863, 1.618, 184, 0.07373, 0.21155, 0.879, 0.233, 0.35254⟩
  | 9 => ⟨1.2, 1.23, 0.7695, 1.689, 177, 0.07517, 0.21805, 0.876, 0.236, 0.34915⟩
  | 10 => ⟨1.23, 1.24, 0.7639, 1.714, 174, 0.07581, 0.21857, 0.875, 0.237, 0.34802⟩

private theorem innerWindowRow_valid (j : Fin 11) : (innerWindowRow j).Valid := by
  fin_cases j <;> decide +kernel

/-- From degree 300 the complete real-drift strip from 1/300 through 1/100
is excluded on the stated closed radius interval. -/
theorem EndpointViolation.inner_low_positive_window_300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 29/100≤a) (hu : a≤124/100)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 11) (h₁ : ((innerWindowRow j).l:ℝ)≤a) (h₂ : a≤((innerWindowRow j).u:ℝ)) :=
    (innerWindowRow j).excludes (innerWindowRow_valid j) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(0.31:ℝ)
  · apply cell 0 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h1 : a≤(0.35:ℝ)
  · apply cell 1 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h2 : a≤(0.45:ℝ)
  · apply cell 2 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h3 : a≤(0.6:ℝ)
  · apply cell 3 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h4 : a≤(0.8:ℝ)
  · apply cell 4 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h5 : a≤(1:ℝ)
  · apply cell 5 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h6 : a≤(1.1:ℝ)
  · apply cell 6 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h7 : a≤(1.17:ℝ)
  · apply cell 7 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h8 : a≤(1.2:ℝ)
  · apply cell 8 <;> norm_num [innerWindowRow] <;> linarith
  by_cases h9 : a≤(1.23:ℝ)
  · apply cell 9 <;> norm_num [innerWindowRow] <;> linarith
  apply cell 10 <;> norm_num [innerWindowRow] <;> linarith

end Borcea

