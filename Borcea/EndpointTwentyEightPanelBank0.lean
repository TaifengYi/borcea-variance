import Borcea.EndpointTwentyEightPanelArithmetic
namespace Borcea.TwentyEightPanels
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cell_0 : cost ⟨(53/200),(9007/500),(92/5),(2357/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(9007/500),(92/5),(2357/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(53/200),(92/5),(18893/1000),(583/2500),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(92/5),(18893/1000),(583/2500),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(53/200),(18893/1000),(97/5),(2301/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(18893/1000),(97/5),(2301/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(53/200),(97/5),(401/20),(2271/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(97/5),(401/20),(2271/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(53/200),(401/20),(2089/100),(1117/5000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(401/20),(2089/100),(1117/5000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(53/200),(2089/100),(4397/200),(547/2500),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(2089/100),(4397/200),(547/2500),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(53/200),(4397/200),(937/40),(2133/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(4397/200),(937/40),(2133/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(53/200),(937/40),(25343/1000),(2067/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(937/40),(25343/1000),(2067/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(53/200),(25343/1000),(13969/500),(1987/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(25343/1000),(13969/500),(1987/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(53/200),(13969/500),(15757/500),(473/2500),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(13969/500),(15757/500),(473/2500),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(53/200),(15757/500),(4727/125),(891/5000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(15757/500),(4727/125),(891/5000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(53/200),(4727/125),(4727/100),(1627/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(4727/125),(4727/100),(1627/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(53/200),(4727/100),(59087/1000),(291/2000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(4727/100),(59087/1000),(291/2000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_13 : cost ⟨(53/200),(59087/1000),(36929/500),(1301/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(59087/1000),(36929/500),(1301/10000),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_14 : cost ⟨(53/200),(36929/500),(46161/500),(291/2500),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(36929/500),(46161/500),(291/2500),(53/1600)⟩ true<85/100 := by decide +kernel
private theorem cell_15 : cost ⟨(53/200),(46161/500),(52669/500),(1041/10000),(53/1600)⟩ false<85/100 ∧ cost ⟨(53/200),(46161/500),(52669/500),(1041/10000),(53/1600)⟩ true<85/100 := by decide +kernel

theorem bank_0 {a X : ℝ} (ha : (1/4)≤a) (hA : a≤(53/200)) (hx : (9007/500)≤X) (hX : X≤(52669/500)) :
    ∃ b : Row, a≤b.au ∧ (b.au:ℝ)≤7/25 ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧ X≤b.xu ∧
      0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ a/8≤(b.prim:ℝ) ∧
      cost b false<85/100 ∧ cost b true<85/100 := by
  by_cases h0 : X≤(92/5)
  · refine ⟨⟨(53/200),(9007/500),(92/5),(2357/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [hx] | linarith only [h0]
  by_cases h1 : X≤(18893/1000)
  · refine ⟨⟨(53/200),(92/5),(18893/1000),(583/2500),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : X≤(97/5)
  · refine ⟨⟨(53/200),(18893/1000),(97/5),(2301/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : X≤(401/20)
  · refine ⟨⟨(53/200),(97/5),(401/20),(2271/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : X≤(2089/100)
  · refine ⟨⟨(53/200),(401/20),(2089/100),(1117/5000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : X≤(4397/200)
  · refine ⟨⟨(53/200),(2089/100),(4397/200),(547/2500),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : X≤(937/40)
  · refine ⟨⟨(53/200),(4397/200),(937/40),(2133/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : X≤(25343/1000)
  · refine ⟨⟨(53/200),(937/40),(25343/1000),(2067/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : X≤(13969/500)
  · refine ⟨⟨(53/200),(25343/1000),(13969/500),(1987/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : X≤(15757/500)
  · refine ⟨⟨(53/200),(13969/500),(15757/500),(473/2500),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_9⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : X≤(4727/125)
  · refine ⟨⟨(53/200),(15757/500),(4727/125),(891/5000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_10⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : X≤(4727/100)
  · refine ⟨⟨(53/200),(4727/125),(4727/100),(1627/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_11⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  by_cases h12 : X≤(59087/1000)
  · refine ⟨⟨(53/200),(4727/100),(59087/1000),(291/2000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_12⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h11)] | linarith only [h12]
  by_cases h13 : X≤(36929/500)
  · refine ⟨⟨(53/200),(59087/1000),(36929/500),(1301/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_13⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h12)] | linarith only [h13]
  by_cases h14 : X≤(46161/500)
  · refine ⟨⟨(53/200),(36929/500),(46161/500),(291/2500),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_14⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h13)] | linarith only [h14]
  refine ⟨⟨(53/200),(46161/500),(52669/500),(1041/10000),(53/1600)⟩,?_,?_,?_,?_,?_,?_,?_,?_,cell_15⟩ <;> norm_num <;>
      first | linarith only [hA] | linarith only [(le_of_not_ge h14)] | linarith only [hX]

end Borcea.TwentyEightPanels
