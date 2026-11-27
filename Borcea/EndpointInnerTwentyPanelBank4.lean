import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(9/50),(37/200),(1242/125),(10471/1000),(3173/10000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(9/50),(37/200),(10471/1000),(2827/250),(3091/10000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(9/50),(37/200),(2827/250),(2471/200),(1487/5000)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(9/50),(37/200),(2471/200),(1749/125),(569/2000)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(9/50),(37/200),(1749/125),(401/25),(1337/5000)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(9/50),(37/200),(401/25),(481/25),(2497/10000)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(9/50),(37/200),(481/25),(581/25),(57/250)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(9/50),(37/200),(581/25),(681/25),(83/400)⟩<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(9/50),(37/200),(681/25),(781/25),(1917/10000)⟩<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(9/50),(37/200),(781/25),(35239/1000),(179/1000)⟩<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(9/50),(37/200),(35239/1000),(39239/1000),(337/2000)⟩<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(9/50),(37/200),(39239/1000),(43239/1000),(1597/10000)⟩<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(9/50),(37/200),(43239/1000),46,(1521/10000)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.180, 0.185]. -/
theorem cover_4 {a x : ℝ} (hl : (9/50)≤a) (hu : a≤(37/200)) (hx : (1242/125)≤x) (hX : x≤46) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(10471/1000)
  · refine ⟨⟨(9/50),(37/200),(1242/125),(10471/1000),(3173/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(2827/250)
  · refine ⟨⟨(9/50),(37/200),(10471/1000),(2827/250),(3091/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(2471/200)
  · refine ⟨⟨(9/50),(37/200),(2827/250),(2471/200),(1487/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(1749/125)
  · refine ⟨⟨(9/50),(37/200),(2471/200),(1749/125),(569/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(401/25)
  · refine ⟨⟨(9/50),(37/200),(1749/125),(401/25),(1337/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(481/25)
  · refine ⟨⟨(9/50),(37/200),(401/25),(481/25),(2497/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(581/25)
  · refine ⟨⟨(9/50),(37/200),(481/25),(581/25),(57/250)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : x≤(681/25)
  · refine ⟨⟨(9/50),(37/200),(581/25),(681/25),(83/400)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : x≤(781/25)
  · refine ⟨⟨(9/50),(37/200),(681/25),(781/25),(1917/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : x≤(35239/1000)
  · refine ⟨⟨(9/50),(37/200),(781/25),(35239/1000),(179/1000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_9⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : x≤(39239/1000)
  · refine ⟨⟨(9/50),(37/200),(35239/1000),(39239/1000),(337/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_10⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : x≤(43239/1000)
  · refine ⟨⟨(9/50),(37/200),(39239/1000),(43239/1000),(1597/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_11⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  refine ⟨⟨(9/50),(37/200),(43239/1000),46,(1521/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_12⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h11)] | linarith only [hX]

end Borcea.InnerTwentyPanels

