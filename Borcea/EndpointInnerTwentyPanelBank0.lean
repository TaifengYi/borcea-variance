import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(4/25),(33/200),(1272/125),(1528/125),(627/2000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(4/25),(33/200),(1528/125),(1928/125),(2861/10000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(4/25),(33/200),(1928/125),(2428/125),(2547/10000)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(4/25),(33/200),(2428/125),(2928/125),(2269/10000)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(4/25),(33/200),(2928/125),(3428/125),(2067/10000)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(4/25),(33/200),(3428/125),(3928/125),(191/1000)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(4/25),(33/200),(3928/125),(4428/125),(223/1250)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(4/25),(33/200),(4428/125),36,(1681/10000)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.160, 0.165]. -/
theorem cover_0 {a x : ℝ} (hl : (4/25)≤a) (hu : a≤(33/200)) (hx : (1272/125)≤x) (hX : x≤36) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(1528/125)
  · refine ⟨⟨(4/25),(33/200),(1272/125),(1528/125),(627/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(1928/125)
  · refine ⟨⟨(4/25),(33/200),(1528/125),(1928/125),(2861/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(2428/125)
  · refine ⟨⟨(4/25),(33/200),(1928/125),(2428/125),(2547/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(2928/125)
  · refine ⟨⟨(4/25),(33/200),(2428/125),(2928/125),(2269/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(3428/125)
  · refine ⟨⟨(4/25),(33/200),(2928/125),(3428/125),(2067/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(3928/125)
  · refine ⟨⟨(4/25),(33/200),(3428/125),(3928/125),(191/1000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(4428/125)
  · refine ⟨⟨(4/25),(33/200),(3928/125),(4428/125),(223/1250)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  refine ⟨⟨(4/25),(33/200),(4428/125),36,(1681/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [hX]

end Borcea.InnerTwentyPanels

