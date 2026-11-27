import Borcea.EndpointQuarterPanelArithmetic
namespace Borcea.QuarterPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(17/80),(93/8),(6127/500),(2933/10000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(93/8),(6127/500),(2933/10000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(17/80),(6127/500),(13057/1000),(2857/10000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(6127/500),(13057/1000),(2857/10000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(17/80),(13057/1000),(7063/500),(173/625),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(13057/1000),(7063/500),(173/625),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(17/80),(7063/500),(15283/1000),(2661/10000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(7063/500),(15283/1000),(2661/10000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(17/80),(15283/1000),(16847/1000),(1279/5000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(15283/1000),(16847/1000),(1279/5000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(17/80),(16847/1000),(19003/1000),(2437/10000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(16847/1000),(19003/1000),(2437/10000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(17/80),(19003/1000),(22043/1000),(1147/5000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(19003/1000),(22043/1000),(1147/5000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(17/80),(22043/1000),(26451/1000),(213/1000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(22043/1000),(26451/1000),(213/1000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(17/80),(26451/1000),(33063/1000),(389/2000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(26451/1000),(33063/1000),(389/2000),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(17/80),(33063/1000),(5166/125),(87/500),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(33063/1000),(5166/125),(87/500),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(17/80),(5166/125),(2583/50),(389/2500),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(5166/125),(2583/50),(389/2500),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(17/80),(2583/50),(2583/40),(87/625),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(2583/50),(2583/40),(87/625),(20471/200000)⟩ true<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(17/80),(2583/40),(13547/200),(249/2000),(20471/200000)⟩ false<85/100 ∧ cost ⟨(17/80),(2583/40),(13547/200),(249/2000),(20471/200000)⟩ true<85/100 := by decide +kernel

theorem bank_0 {a X : ℝ} (ha : (1/5)≤a) (hA : a≤(17/80)) (hx : (93/8)≤X) (hX : X≤(13547/200)) :
    ∃ b : Row, a≤b.au ∧ (b.au:ℝ)≤1/4 ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧ X≤b.xu ∧
      0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧
      (a^2*(68/25)/(1+a)≤(b.prim:ℝ) ∨ 6/25≤a ∧ 13/200≤(b.prim:ℝ)) ∧
      cost b false<85/100 ∧ cost b true<85/100 := by
  have prim : a^2*(68/25)/(1+a)≤(20471/200000) := by
    rw [div_le_iff₀ (by linarith only [ha])]
    nlinarith only [pow_le_pow_left₀ (show 0≤a by linarith only [ha]) hA 2,ha]
  by_cases h0 : X≤(6127/500)
  · refine ⟨⟨(17/80),(93/8),(6127/500),(2933/10000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_0⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [hx] | linarith only [h0]
  by_cases h1 : X≤(13057/1000)
  · refine ⟨⟨(17/80),(6127/500),(13057/1000),(2857/10000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_1⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : X≤(7063/500)
  · refine ⟨⟨(17/80),(13057/1000),(7063/500),(173/625),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_2⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : X≤(15283/1000)
  · refine ⟨⟨(17/80),(7063/500),(15283/1000),(2661/10000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_3⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : X≤(16847/1000)
  · refine ⟨⟨(17/80),(15283/1000),(16847/1000),(1279/5000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_4⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : X≤(19003/1000)
  · refine ⟨⟨(17/80),(16847/1000),(19003/1000),(2437/10000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_5⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : X≤(22043/1000)
  · refine ⟨⟨(17/80),(19003/1000),(22043/1000),(1147/5000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_6⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : X≤(26451/1000)
  · refine ⟨⟨(17/80),(22043/1000),(26451/1000),(213/1000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_7⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : X≤(33063/1000)
  · refine ⟨⟨(17/80),(26451/1000),(33063/1000),(389/2000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_8⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : X≤(5166/125)
  · refine ⟨⟨(17/80),(33063/1000),(5166/125),(87/500),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_9⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : X≤(2583/50)
  · refine ⟨⟨(17/80),(5166/125),(2583/50),(389/2500),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_10⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : X≤(2583/40)
  · refine ⟨⟨(17/80),(2583/50),(2583/40),(87/625),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_11⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  refine ⟨⟨(17/80),(2583/40),(13547/200),(249/2000),(20471/200000)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_12⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h11)] | linarith only [hX]

end Borcea.QuarterPanels
