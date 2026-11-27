import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(37/200),(19/100),(1242/125),(10209/1000),(3173/10000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(37/200),(19/100),(10209/1000),(10637/1000),(313/1000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(37/200),(19/100),(10637/1000),(2793/250),(3067/10000)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(37/200),(19/100),(2793/250),(11841/1000),(187/625)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(37/200),(19/100),(11841/1000),(12889/1000),(2907/10000)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(37/200),(19/100),(12889/1000),(7099/500),(1393/5000)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(37/200),(19/100),(7099/500),(3167/200),(1327/5000)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(37/200),(19/100),(3167/200),(3679/200),(2513/10000)⟩<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(37/200),(19/100),(3679/200),(4319/200),(583/2500)⟩<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(37/200),(19/100),(4319/200),(5119/200),(269/1250)⟩<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(37/200),(19/100),(5119/200),(5919/200),(1977/10000)⟩<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(37/200),(19/100),(5919/200),(6719/200),(1839/10000)⟩<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(37/200),(19/100),(6719/200),(7519/200),(863/5000)⟩<85/100 := by decide +kernel
private theorem cell_13 : cost ⟨(37/200),(19/100),(7519/200),(8319/200),(1631/10000)⟩<85/100 := by decide +kernel
private theorem cell_14 : cost ⟨(37/200),(19/100),(8319/200),(9119/200),(1551/10000)⟩<85/100 := by decide +kernel
private theorem cell_15 : cost ⟨(37/200),(19/100),(9119/200),46,(1481/10000)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.185, 0.190]. -/
theorem cover_5 {a x : ℝ} (hl : (37/200)≤a) (hu : a≤(19/100)) (hx : (1242/125)≤x) (hX : x≤46) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(10209/1000)
  · refine ⟨⟨(37/200),(19/100),(1242/125),(10209/1000),(3173/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(10637/1000)
  · refine ⟨⟨(37/200),(19/100),(10209/1000),(10637/1000),(313/1000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(2793/250)
  · refine ⟨⟨(37/200),(19/100),(10637/1000),(2793/250),(3067/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(11841/1000)
  · refine ⟨⟨(37/200),(19/100),(2793/250),(11841/1000),(187/625)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(12889/1000)
  · refine ⟨⟨(37/200),(19/100),(11841/1000),(12889/1000),(2907/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(7099/500)
  · refine ⟨⟨(37/200),(19/100),(12889/1000),(7099/500),(1393/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(3167/200)
  · refine ⟨⟨(37/200),(19/100),(7099/500),(3167/200),(1327/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : x≤(3679/200)
  · refine ⟨⟨(37/200),(19/100),(3167/200),(3679/200),(2513/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : x≤(4319/200)
  · refine ⟨⟨(37/200),(19/100),(3679/200),(4319/200),(583/2500)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : x≤(5119/200)
  · refine ⟨⟨(37/200),(19/100),(4319/200),(5119/200),(269/1250)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_9⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : x≤(5919/200)
  · refine ⟨⟨(37/200),(19/100),(5119/200),(5919/200),(1977/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_10⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : x≤(6719/200)
  · refine ⟨⟨(37/200),(19/100),(5919/200),(6719/200),(1839/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_11⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  by_cases h12 : x≤(7519/200)
  · refine ⟨⟨(37/200),(19/100),(6719/200),(7519/200),(863/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_12⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h11)] | linarith only [h12]
  by_cases h13 : x≤(8319/200)
  · refine ⟨⟨(37/200),(19/100),(7519/200),(8319/200),(1631/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_13⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h12)] | linarith only [h13]
  by_cases h14 : x≤(9119/200)
  · refine ⟨⟨(37/200),(19/100),(8319/200),(9119/200),(1551/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_14⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h13)] | linarith only [h14]
  refine ⟨⟨(37/200),(19/100),(9119/200),46,(1481/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_15⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h14)] | linarith only [hX]

end Borcea.InnerTwentyPanels

