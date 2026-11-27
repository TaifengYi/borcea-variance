import Borcea.EndpointQuarterPanelArithmetic
namespace Borcea.QuarterPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(9/40),(13123/1000),(539/40),(2761/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(13123/1000),(539/40),(2761/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(9/40),(539/40),(3459/250),(109/400),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(539/40),(3459/250),(109/400),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(9/40),(3459/250),(143/10),(2689/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(3459/250),(143/10),(2689/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(9/40),(143/10),(14899/1000),(529/2000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(143/10),(14899/1000),(529/2000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(9/40),(14899/1000),(15523/1000),(2591/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(14899/1000),(15523/1000),(2591/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(9/40),(15523/1000),(2042/125),(2539/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(15523/1000),(2042/125),(2539/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(9/40),(2042/125),(8703/500),(99/400),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(2042/125),(8703/500),(99/400),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(9/40),(8703/500),(18831/1000),(2397/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(8703/500),(18831/1000),(2397/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(9/40),(18831/1000),(20759/1000),(461/2000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(18831/1000),(20759/1000),(461/2000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(9/40),(20759/1000),(2927/125),(439/2000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(20759/1000),(2927/125),(439/2000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(9/40),(2927/125),(13581/500),(2067/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(2927/125),(13581/500),(2067/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(9/40),(13581/500),(16297/500),(1919/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(13581/500),(16297/500),(1919/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(9/40),(16297/500),(20371/500),(219/1250),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(16297/500),(20371/500),(219/1250),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_13 : cost ⟨(9/40),(20371/500),(50927/1000),(1567/10000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(20371/500),(50927/1000),(1567/10000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_14 : cost ⟨(9/40),(50927/1000),(31829/500),(701/5000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(50927/1000),(31829/500),(701/5000),(3549/31250)⟩ true<85/100 := by decide +kernel
private theorem cell_15 : cost ⟨(9/40),(31829/500),(37969/500),(627/5000),(3549/31250)⟩ false<85/100 ∧ cost ⟨(9/40),(31829/500),(37969/500),(627/5000),(3549/31250)⟩ true<85/100 := by decide +kernel

theorem bank_1 {a X : ℝ} (ha : (17/80)≤a) (hA : a≤(9/40)) (hx : (13123/1000)≤X) (hX : X≤(37969/500)) :
    ∃ b : Row, a≤b.au ∧ (b.au:ℝ)≤1/4 ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧ X≤b.xu ∧
      0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧
      (a^2*(68/25)/(1+a)≤(b.prim:ℝ) ∨ 6/25≤a ∧ 13/200≤(b.prim:ℝ)) ∧
      cost b false<85/100 ∧ cost b true<85/100 := by
  have prim : a^2*(68/25)/(1+a)≤(3549/31250) := by
    rw [div_le_iff₀ (by linarith only [ha])]
    nlinarith only [pow_le_pow_left₀ (show 0≤a by linarith only [ha]) hA 2,ha]
  by_cases h0 : X≤(539/40)
  · refine ⟨⟨(9/40),(13123/1000),(539/40),(2761/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_0⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [hx] | linarith only [h0]
  by_cases h1 : X≤(3459/250)
  · refine ⟨⟨(9/40),(539/40),(3459/250),(109/400),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_1⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : X≤(143/10)
  · refine ⟨⟨(9/40),(3459/250),(143/10),(2689/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_2⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : X≤(14899/1000)
  · refine ⟨⟨(9/40),(143/10),(14899/1000),(529/2000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_3⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : X≤(15523/1000)
  · refine ⟨⟨(9/40),(14899/1000),(15523/1000),(2591/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_4⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : X≤(2042/125)
  · refine ⟨⟨(9/40),(15523/1000),(2042/125),(2539/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_5⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : X≤(8703/500)
  · refine ⟨⟨(9/40),(2042/125),(8703/500),(99/400),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_6⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : X≤(18831/1000)
  · refine ⟨⟨(9/40),(8703/500),(18831/1000),(2397/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_7⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : X≤(20759/1000)
  · refine ⟨⟨(9/40),(18831/1000),(20759/1000),(461/2000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_8⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : X≤(2927/125)
  · refine ⟨⟨(9/40),(20759/1000),(2927/125),(439/2000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_9⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : X≤(13581/500)
  · refine ⟨⟨(9/40),(2927/125),(13581/500),(2067/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_10⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : X≤(16297/500)
  · refine ⟨⟨(9/40),(13581/500),(16297/500),(1919/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_11⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  by_cases h12 : X≤(20371/500)
  · refine ⟨⟨(9/40),(16297/500),(20371/500),(219/1250),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_12⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h11)] | linarith only [h12]
  by_cases h13 : X≤(50927/1000)
  · refine ⟨⟨(9/40),(20371/500),(50927/1000),(1567/10000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_13⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h12)] | linarith only [h13]
  by_cases h14 : X≤(31829/500)
  · refine ⟨⟨(9/40),(50927/1000),(31829/500),(701/5000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_14⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h13)] | linarith only [h14]
  refine ⟨⟨(9/40),(31829/500),(37969/500),(627/5000),(3549/31250)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inl (by simpa using prim),cell_15⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h14)] | linarith only [hX]

end Borcea.QuarterPanels
