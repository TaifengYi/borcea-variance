import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(19/100),(39/200),(5181/500),(1317/125),(3107/10000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(19/100),(39/200),(1317/125),(5377/500),(3081/10000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(19/100),(39/200),(5377/500),(11027/1000),(61/200)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(19/100),(39/200),(11027/1000),(2291/200),(753/2500)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(19/100),(39/200),(2291/200),(11991/1000),(591/2000)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(19/100),(39/200),(11991/1000),(633/50),(361/1250)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(19/100),(39/200),(633/50),(13497/1000),(2811/10000)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(19/100),(39/200),(13497/1000),(7403/500),(1361/5000)⟩<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(19/100),(39/200),(7403/500),(16443/1000),(2599/10000)⟩<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(19/100),(39/200),(16443/1000),(18491/1000),(2467/10000)⟩<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(19/100),(39/200),(18491/1000),(21691/1000),(1163/5000)⟩<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(19/100),(39/200),(21691/1000),(25691/1000),(537/2500)⟩<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(19/100),(39/200),(25691/1000),(29691/1000),(1973/10000)⟩<85/100 := by decide +kernel
private theorem cell_13 : cost ⟨(19/100),(39/200),(29691/1000),(33691/1000),(459/2500)⟩<85/100 := by decide +kernel
private theorem cell_14 : cost ⟨(19/100),(39/200),(33691/1000),(37691/1000),(1723/10000)⟩<85/100 := by decide +kernel
private theorem cell_15 : cost ⟨(19/100),(39/200),(37691/1000),(41691/1000),(1629/10000)⟩<85/100 := by decide +kernel
private theorem cell_16 : cost ⟨(19/100),(39/200),(41691/1000),(45691/1000),(1549/10000)⟩<85/100 := by decide +kernel
private theorem cell_17 : cost ⟨(19/100),(39/200),(45691/1000),46,(37/250)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.190, 0.195]. -/
theorem cover_6 {a x : ℝ} (hl : (19/100)≤a) (hu : a≤(39/200)) (hx : (5181/500)≤x) (hX : x≤46) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(1317/125)
  · refine ⟨⟨(19/100),(39/200),(5181/500),(1317/125),(3107/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(5377/500)
  · refine ⟨⟨(19/100),(39/200),(1317/125),(5377/500),(3081/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(11027/1000)
  · refine ⟨⟨(19/100),(39/200),(5377/500),(11027/1000),(61/200)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(2291/200)
  · refine ⟨⟨(19/100),(39/200),(11027/1000),(2291/200),(753/2500)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(11991/1000)
  · refine ⟨⟨(19/100),(39/200),(2291/200),(11991/1000),(591/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(633/50)
  · refine ⟨⟨(19/100),(39/200),(11991/1000),(633/50),(361/1250)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(13497/1000)
  · refine ⟨⟨(19/100),(39/200),(633/50),(13497/1000),(2811/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : x≤(7403/500)
  · refine ⟨⟨(19/100),(39/200),(13497/1000),(7403/500),(1361/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : x≤(16443/1000)
  · refine ⟨⟨(19/100),(39/200),(7403/500),(16443/1000),(2599/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : x≤(18491/1000)
  · refine ⟨⟨(19/100),(39/200),(16443/1000),(18491/1000),(2467/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_9⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : x≤(21691/1000)
  · refine ⟨⟨(19/100),(39/200),(18491/1000),(21691/1000),(1163/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_10⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : x≤(25691/1000)
  · refine ⟨⟨(19/100),(39/200),(21691/1000),(25691/1000),(537/2500)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_11⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  by_cases h12 : x≤(29691/1000)
  · refine ⟨⟨(19/100),(39/200),(25691/1000),(29691/1000),(1973/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_12⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h11)] | linarith only [h12]
  by_cases h13 : x≤(33691/1000)
  · refine ⟨⟨(19/100),(39/200),(29691/1000),(33691/1000),(459/2500)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_13⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h12)] | linarith only [h13]
  by_cases h14 : x≤(37691/1000)
  · refine ⟨⟨(19/100),(39/200),(33691/1000),(37691/1000),(1723/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_14⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h13)] | linarith only [h14]
  by_cases h15 : x≤(41691/1000)
  · refine ⟨⟨(19/100),(39/200),(37691/1000),(41691/1000),(1629/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_15⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h14)] | linarith only [h15]
  by_cases h16 : x≤(45691/1000)
  · refine ⟨⟨(19/100),(39/200),(41691/1000),(45691/1000),(1549/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_16⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h15)] | linarith only [h16]
  refine ⟨⟨(19/100),(39/200),(45691/1000),46,(37/250)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_17⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h16)] | linarith only [hX]

end Borcea.InnerTwentyPanels

