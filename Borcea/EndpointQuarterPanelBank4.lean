import Borcea.EndpointQuarterPanelArithmetic
namespace Borcea.QuarterPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(1/4),(837/50),(17099/1000),(489/2000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(837/50),(17099/1000),(489/2000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(1/4),(17099/1000),(17557/1000),(2419/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(17099/1000),(17557/1000),(2419/10000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(1/4),(17557/1000),(9073/500),(2387/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(17557/1000),(9073/500),(2387/10000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(1/4),(9073/500),(18907/1000),(587/2500),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(9073/500),(18907/1000),(587/2500),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(1/4),(18907/1000),(9949/500),(23/100),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(18907/1000),(9949/500),(23/100),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(1/4),(9949/500),(10601/500),(1121/5000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(9949/500),(10601/500),(1121/5000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(1/4),(10601/500),(11469/500),(543/2500),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(10601/500),(11469/500),(543/2500),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(1/4),(11469/500),(12643/500),(261/1250),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(11469/500),(12643/500),(261/1250),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(1/4),(12643/500),(14261/500),(1989/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(12643/500),(14261/500),(1989/10000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(1/4),(14261/500),(6617/200),(1873/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(14261/500),(6617/200),(1873/10000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(1/4),(6617/200),(10339/250),(1739/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(6617/200),(10339/250),(1739/10000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(1/4),(10339/250),(10339/200),(389/2500),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(10339/250),(10339/200),(389/2500),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(1/4),(10339/200),(32309/500),(1391/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(10339/200),(32309/500),(1391/10000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_13 : cost ⟨(1/4),(32309/500),(20193/250),(249/2000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(32309/500),(20193/250),(249/2000),(13/200)⟩ true<85/100 := by decide +kernel
private theorem cell_14 : cost ⟨(1/4),(20193/250),(375/4),(1113/10000),(13/200)⟩ false<85/100 ∧ cost ⟨(1/4),(20193/250),(375/4),(1113/10000),(13/200)⟩ true<85/100 := by decide +kernel

theorem bank_4 {a X : ℝ} (ha : (6/25)≤a) (hA : a≤(1/4)) (hx : (837/50)≤X) (hX : X≤(375/4)) :
    ∃ b : Row, a≤b.au ∧ (b.au:ℝ)≤1/4 ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤X ∧ X≤b.xu ∧
      0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧
      (a^2*(68/25)/(1+a)≤(b.prim:ℝ) ∨ 6/25≤a ∧ 13/200≤(b.prim:ℝ)) ∧
      cost b false<85/100 ∧ cost b true<85/100 := by
  have prim : 6/25≤a ∧ (13/200:ℝ)≤(13/200) := ⟨by linarith only [ha],by norm_num⟩
  by_cases h0 : X≤(17099/1000)
  · refine ⟨⟨(1/4),(837/50),(17099/1000),(489/2000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_0⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [hx] | linarith only [h0]
  by_cases h1 : X≤(17557/1000)
  · refine ⟨⟨(1/4),(17099/1000),(17557/1000),(2419/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_1⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : X≤(9073/500)
  · refine ⟨⟨(1/4),(17557/1000),(9073/500),(2387/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_2⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : X≤(18907/1000)
  · refine ⟨⟨(1/4),(9073/500),(18907/1000),(587/2500),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_3⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : X≤(9949/500)
  · refine ⟨⟨(1/4),(18907/1000),(9949/500),(23/100),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_4⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : X≤(10601/500)
  · refine ⟨⟨(1/4),(9949/500),(10601/500),(1121/5000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_5⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : X≤(11469/500)
  · refine ⟨⟨(1/4),(10601/500),(11469/500),(543/2500),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_6⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : X≤(12643/500)
  · refine ⟨⟨(1/4),(11469/500),(12643/500),(261/1250),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_7⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : X≤(14261/500)
  · refine ⟨⟨(1/4),(12643/500),(14261/500),(1989/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_8⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : X≤(6617/200)
  · refine ⟨⟨(1/4),(14261/500),(6617/200),(1873/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_9⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : X≤(10339/250)
  · refine ⟨⟨(1/4),(6617/200),(10339/250),(1739/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_10⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : X≤(10339/200)
  · refine ⟨⟨(1/4),(10339/250),(10339/200),(389/2500),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_11⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  by_cases h12 : X≤(32309/500)
  · refine ⟨⟨(1/4),(10339/200),(32309/500),(1391/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_12⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h11)] | linarith only [h12]
  by_cases h13 : X≤(20193/250)
  · refine ⟨⟨(1/4),(32309/500),(20193/250),(249/2000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_13⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h12)] | linarith only [h13]
  refine ⟨⟨(1/4),(20193/250),(375/4),(1113/10000),(13/200)⟩,?_,?_,?_,?_,?_,?_,?_,Or.inr (by simpa using prim),cell_14⟩ <;>
      norm_num <;> first | linarith only [hA] | linarith only [(le_of_not_ge h13)] | linarith only [hX]

end Borcea.QuarterPanels
