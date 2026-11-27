import Borcea.EndpointInnerLowWindow300

namespace Borcea
open BorceaVariance

private def fifteenWindowRow : Fin 10 → InnerLowWindowCell
  | 0 => ⟨0.1, 0.105, 0.998, 1.005, 816, 0.03501, 0.09659, 0.5578, 0.1, 0.27519⟩
  | 1 => ⟨0.105, 0.11, 0.998, 1.005, 743, 0.03669, 0.09965, 0.5769, 0.105, 0.28108⟩
  | 2 => ⟨0.11, 0.115, 0.998, 1.005, 680, 0.03835, 0.10273, 0.5943, 0.11, 0.28625⟩
  | 3 => ⟨0.115, 0.12, 0.998, 1.005, 624, 0.04004, 0.1058, 0.6102, 0.115, 0.29077⟩
  | 4 => ⟨0.12, 0.125, 0.998, 1.005, 575, 0.04171, 0.10888, 0.6248, 0.12, 0.29472⟩
  | 5 => ⟨0.125, 0.13, 0.998, 1.005, 532, 0.04336, 0.11196, 0.6382, 0.125, 0.29814⟩
  | 6 => ⟨0.13, 0.135, 0.998, 1.005, 493, 0.04504, 0.11505, 0.6505, 0.13, 0.30108⟩
  | 7 => ⟨0.135, 0.14, 0.998, 1.005, 459, 0.04668, 0.11813, 0.662, 0.135, 0.30366⟩
  | 8 => ⟨0.14, 0.145, 0.998, 1.005, 428, 0.04834, 0.12122, 0.6726, 0.14, 0.30584⟩
  | 9 => ⟨0.145, 0.15, 0.998, 1.005, 399, 0.05007, 0.12431, 0.6825, 0.145, 0.3077⟩

private theorem fifteenWindowRow_valid (j : Fin 10) : (fifteenWindowRow j).Valid := by
  fin_cases j <;> decide +kernel

/-- The inner Fock probe controls the complex Gaussian drift on [0.1, 0.15]. -/
theorem EndpointViolation.fifteen_low_positive_window_300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hu : a≤3/20)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  have cell (j : Fin 10) (h₁ : ((fifteenWindowRow j).l:ℝ)≤a) (h₂ : a≤((fifteenWindowRow j).u:ℝ)) :=
    (fifteenWindowRow j).excludes (fifteenWindowRow_valid j) hm v ζ hζ hlo hhi h₁ h₂
  by_cases h0 : a≤(0.105:ℝ)
  · apply cell 0 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h1 : a≤(0.11:ℝ)
  · apply cell 1 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h2 : a≤(0.115:ℝ)
  · apply cell 2 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h3 : a≤(0.12:ℝ)
  · apply cell 3 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h4 : a≤(0.125:ℝ)
  · apply cell 4 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h5 : a≤(0.13:ℝ)
  · apply cell 5 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h6 : a≤(0.135:ℝ)
  · apply cell 6 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h7 : a≤(0.14:ℝ)
  · apply cell 7 <;> norm_num [fifteenWindowRow] <;> linarith
  by_cases h8 : a≤(0.145:ℝ)
  · apply cell 8 <;> norm_num [fifteenWindowRow] <;> linarith
  apply cell 9 <;> norm_num [fifteenWindowRow] <;> linarith

end Borcea

