import Borcea.EndpointInnerLowWindow300

namespace Borcea
open BorceaVariance

private def radiusWindow600 : Fin 5 → InnerLowWindowCell
  | 0 => ⟨0.22, 0.52, 0.9891, 1.023, 586, 0.04131, 0.30845, 0.773, 0.15, 0.34989⟩
  | 1 => ⟨0.52, 0.82, 0.9611, 1.083, 554, 0.04249, 0.2124, 0.873, 0.156, 0.39625⟩
  | 2 => ⟨0.82, 1.12, 0.8328, 1.442, 416, 0.04903, 0.22521, 0.871, 0.176, 0.38324⟩
  | 3 => ⟨1.12, 1.37, 0.6968, 2.06, 291, 0.05863, 0.27528, 0.844, 0.203, 0.35351⟩
  | 4 => ⟨1.37, 1.4, 0.6826, 2.147, 279, 0.05987, 0.25942, 0.851, 0.206, 0.35519⟩

private theorem radiusWindow600_valid (j : Fin 5) : (radiusWindow600 j).ValidAt 600 := by
  fin_cases j <;> decide +kernel

/-- Low positive real drift on the larger mass range from degree 601. -/
theorem EndpointViolation.inner_low_positive_window_600 {m : ℕ} (hm : 600≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 0.22≤a) (hu : a≤1.4)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 5) (h₁ : ((radiusWindow600 j).l:ℝ)≤a) (h₂ : a≤((radiusWindow600 j).u:ℝ)) :=
    (radiusWindow600 j).excludesAt (radiusWindow600_valid j) (by omega : 299≤m) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(0.52:ℝ)
  · apply cell 0 <;> norm_num [radiusWindow600] <;> linarith
  by_cases h1 : a≤(0.82:ℝ)
  · apply cell 1 <;> norm_num [radiusWindow600] <;> linarith
  by_cases h2 : a≤(1.12:ℝ)
  · apply cell 2 <;> norm_num [radiusWindow600] <;> linarith
  by_cases h3 : a≤(1.37:ℝ)
  · apply cell 3 <;> norm_num [radiusWindow600] <;> linarith
  apply cell 4 <;> norm_num [radiusWindow600] <;> linarith

private def radiusWindow1000 : Fin 5 → InnerLowWindowCell
  | 0 => ⟨0.18, 0.452, 0.9917, 1.017, 983, 0.0319, 0.339, 0.733, 0.122, 0.3475⟩
  | 1 => ⟨0.452, 0.752, 0.9719, 1.059, 944, 0.03255, 0.22277, 0.863, 0.126, 0.4099⟩
  | 2 => ⟨0.752, 1.052, 0.8721, 1.315, 760, 0.03628, 0.21446, 0.877, 0.14, 0.40804⟩
  | 3 => ⟨1.052, 1.352, 0.7055, 2.01, 497, 0.04486, 0.27715, 0.843, 0.169, 0.37343⟩
  | 4 => ⟨1.352, 1.5, 0.6388, 2.451, 407, 0.04957, 0.29811, 0.829, 0.184, 0.35745⟩

private theorem radiusWindow1000_valid (j : Fin 5) : (radiusWindow1000 j).ValidAt 1000 := by
  fin_cases j <;> decide +kernel

/-- Low positive real drift on the larger mass range from degree 1001. -/
theorem EndpointViolation.inner_low_positive_window_1000 {m : ℕ} (hm : 1000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 0.18≤a) (hu : a≤1.5)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 5) (h₁ : ((radiusWindow1000 j).l:ℝ)≤a) (h₂ : a≤((radiusWindow1000 j).u:ℝ)) :=
    (radiusWindow1000 j).excludesAt (radiusWindow1000_valid j) (by omega : 299≤m) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(0.452:ℝ)
  · apply cell 0 <;> norm_num [radiusWindow1000] <;> linarith
  by_cases h1 : a≤(0.752:ℝ)
  · apply cell 1 <;> norm_num [radiusWindow1000] <;> linarith
  by_cases h2 : a≤(1.052:ℝ)
  · apply cell 2 <;> norm_num [radiusWindow1000] <;> linarith
  by_cases h3 : a≤(1.352:ℝ)
  · apply cell 3 <;> norm_num [radiusWindow1000] <;> linarith
  apply cell 4 <;> norm_num [radiusWindow1000] <;> linarith

private def radiusWindow2500 : Fin 6 → InnerLowWindowCell
  | 0 => ⟨0.15, 0.45, 0.9917, 1.017, 2458, 0.02018, 0.37136, 0.688, 0.085, 0.35225⟩
  | 1 => ⟨0.45, 0.75, 0.9722, 1.059, 2360, 0.02059, 0.22326, 0.863, 0.088, 0.43721⟩
  | 2 => ⟨0.75, 1.05, 0.8732, 1.312, 1905, 0.02292, 0.21425, 0.877, 0.099, 0.43554⟩
  | 3 => ⟨1.05, 1.35, 0.7065, 2.004, 1247, 0.02832, 0.27658, 0.843, 0.123, 0.40184⟩
  | 4 => ⟨1.35, 1.643, 0.5844, 2.929, 853, 0.03424, 0.35651, 0.796, 0.149, 0.362⟩
  | 5 => ⟨1.643, 1.7, 0.5651, 3.132, 798, 0.0354, 0.34556, 0.798, 0.154, 0.35996⟩

private theorem radiusWindow2500_valid (j : Fin 6) : (radiusWindow2500 j).ValidAt 2500 := by
  fin_cases j <;> decide +kernel

/-- Low positive real drift on the larger mass range from degree 2501. -/
theorem EndpointViolation.inner_low_positive_window_2500 {m : ℕ} (hm : 2500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 0.15≤a) (hu : a≤1.7)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 6) (h₁ : ((radiusWindow2500 j).l:ℝ)≤a) (h₂ : a≤((radiusWindow2500 j).u:ℝ)) :=
    (radiusWindow2500 j).excludesAt (radiusWindow2500_valid j) (by omega : 299≤m) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(0.45:ℝ)
  · apply cell 0 <;> norm_num [radiusWindow2500] <;> linarith
  by_cases h1 : a≤(0.75:ℝ)
  · apply cell 1 <;> norm_num [radiusWindow2500] <;> linarith
  by_cases h2 : a≤(1.05:ℝ)
  · apply cell 2 <;> norm_num [radiusWindow2500] <;> linarith
  by_cases h3 : a≤(1.35:ℝ)
  · apply cell 3 <;> norm_num [radiusWindow2500] <;> linarith
  by_cases h4 : a≤(1.643:ℝ)
  · apply cell 4 <;> norm_num [radiusWindow2500] <;> linarith
  apply cell 5 <;> norm_num [radiusWindow2500] <;> linarith

end Borcea

