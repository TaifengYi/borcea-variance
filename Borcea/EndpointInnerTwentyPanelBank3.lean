import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(7/40),(9/50),(1272/125),(1403/125),(627/2000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(7/40),(9/50),(1403/125),(12533/1000),(597/2000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(7/40),(9/50),(12533/1000),(14581/1000),(113/400)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(7/40),(9/50),(14581/1000),(17141/1000),(2619/10000)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(7/40),(9/50),(17141/1000),(21141/1000),(151/625)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(7/40),(9/50),(21141/1000),(25141/1000),(87/400)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(7/40),(9/50),(25141/1000),(29141/1000),(399/2000)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(7/40),(9/50),(29141/1000),(33141/1000),(1853/10000)⟩<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(7/40),(9/50),(33141/1000),36,(869/5000)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.175, 0.180]. -/
theorem cover_3 {a x : ℝ} (hl : (7/40)≤a) (hu : a≤(9/50)) (hx : (1272/125)≤x) (hX : x≤36) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(1403/125)
  · refine ⟨⟨(7/40),(9/50),(1272/125),(1403/125),(627/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(12533/1000)
  · refine ⟨⟨(7/40),(9/50),(1403/125),(12533/1000),(597/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(14581/1000)
  · refine ⟨⟨(7/40),(9/50),(12533/1000),(14581/1000),(113/400)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(17141/1000)
  · refine ⟨⟨(7/40),(9/50),(14581/1000),(17141/1000),(2619/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(21141/1000)
  · refine ⟨⟨(7/40),(9/50),(17141/1000),(21141/1000),(151/625)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(25141/1000)
  · refine ⟨⟨(7/40),(9/50),(21141/1000),(25141/1000),(87/400)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(29141/1000)
  · refine ⟨⟨(7/40),(9/50),(25141/1000),(29141/1000),(399/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : x≤(33141/1000)
  · refine ⟨⟨(7/40),(9/50),(29141/1000),(33141/1000),(1853/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  refine ⟨⟨(7/40),(9/50),(33141/1000),36,(869/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h7)] | linarith only [hX]

end Borcea.InnerTwentyPanels

