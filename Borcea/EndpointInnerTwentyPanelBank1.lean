import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(33/200),(17/100),(1272/125),(5907/500),(627/2000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(33/200),(17/100),(5907/500),(14373/1000),(291/1000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(33/200),(17/100),(14373/1000),(4393/250),(1319/5000)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(33/200),(17/100),(4393/250),(5393/250),(1193/5000)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(33/200),(17/100),(5393/250),(6393/250),(1077/5000)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(33/200),(17/100),(6393/250),(7393/250),(989/5000)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(33/200),(17/100),(7393/250),(8393/250),(1839/10000)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(33/200),(17/100),(8393/250),36,(863/5000)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.165, 0.170]. -/
theorem cover_1 {a x : ℝ} (hl : (33/200)≤a) (hu : a≤(17/100)) (hx : (1272/125)≤x) (hX : x≤36) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(5907/500)
  · refine ⟨⟨(33/200),(17/100),(1272/125),(5907/500),(627/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(14373/1000)
  · refine ⟨⟨(33/200),(17/100),(5907/500),(14373/1000),(291/1000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(4393/250)
  · refine ⟨⟨(33/200),(17/100),(14373/1000),(4393/250),(1319/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(5393/250)
  · refine ⟨⟨(33/200),(17/100),(4393/250),(5393/250),(1193/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(6393/250)
  · refine ⟨⟨(33/200),(17/100),(5393/250),(6393/250),(1077/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(7393/250)
  · refine ⟨⟨(33/200),(17/100),(6393/250),(7393/250),(989/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(8393/250)
  · refine ⟨⟨(33/200),(17/100),(7393/250),(8393/250),(1839/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  refine ⟨⟨(33/200),(17/100),(8393/250),36,(863/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [hX]

end Borcea.InnerTwentyPanels

