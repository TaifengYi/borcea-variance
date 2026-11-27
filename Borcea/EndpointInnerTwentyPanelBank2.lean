import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(17/100),(7/40),(1272/125),(5743/500),(627/2000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(17/100),(7/40),(5743/500),(13123/1000),(2951/10000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(17/100),(7/40),(13123/1000),(7841/500),(2761/10000)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(17/100),(7/40),(7841/500),(9841/500),(1263/5000)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(17/100),(7/40),(9841/500),(11841/500),(451/2000)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(17/100),(7/40),(11841/500),(13841/500),(411/2000)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(17/100),(7/40),(13841/500),(15841/500),(1901/10000)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(17/100),(7/40),(15841/500),(17841/500),(1777/10000)⟩<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(17/100),(7/40),(17841/500),36,(67/400)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.170, 0.175]. -/
theorem cover_2 {a x : ℝ} (hl : (17/100)≤a) (hu : a≤(7/40)) (hx : (1272/125)≤x) (hX : x≤36) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(5743/500)
  · refine ⟨⟨(17/100),(7/40),(1272/125),(5743/500),(627/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(13123/1000)
  · refine ⟨⟨(17/100),(7/40),(5743/500),(13123/1000),(2951/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(7841/500)
  · refine ⟨⟨(17/100),(7/40),(13123/1000),(7841/500),(2761/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(9841/500)
  · refine ⟨⟨(17/100),(7/40),(7841/500),(9841/500),(1263/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(11841/500)
  · refine ⟨⟨(17/100),(7/40),(9841/500),(11841/500),(451/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(13841/500)
  · refine ⟨⟨(17/100),(7/40),(11841/500),(13841/500),(411/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(15841/500)
  · refine ⟨⟨(17/100),(7/40),(13841/500),(15841/500),(1901/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : x≤(17841/500)
  · refine ⟨⟨(17/100),(7/40),(15841/500),(17841/500),(1777/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  refine ⟨⟨(17/100),(7/40),(17841/500),36,(67/400)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h7)] | linarith only [hX]

end Borcea.InnerTwentyPanels

