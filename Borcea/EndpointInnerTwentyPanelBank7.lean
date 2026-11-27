import Borcea.EndpointInnerTwentyPanels
namespace Borcea.InnerTwentyPanels
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem cell_0 : cost ⟨(39/200),(1/5),(5457/500),(1373/125),(3027/10000)⟩<85/100 := by decide +kernel
private theorem cell_1 : cost ⟨(39/200),(1/5),(1373/125),(1384/125),(1509/5000)⟩<85/100 := by decide +kernel
private theorem cell_2 : cost ⟨(39/200),(1/5),(1384/125),(11183/1000),(1503/5000)⟩<85/100 := by decide +kernel
private theorem cell_3 : cost ⟨(39/200),(1/5),(11183/1000),(5661/500),(2991/10000)⟩<85/100 := by decide +kernel
private theorem cell_4 : cost ⟨(39/200),(1/5),(5661/500),(577/50),(743/2500)⟩<85/100 := by decide +kernel
private theorem cell_5 : cost ⟨(39/200),(1/5),(577/50),(11813/1000),(184/625)⟩<85/100 := by decide +kernel
private theorem cell_6 : cost ⟨(39/200),(1/5),(11813/1000),(2431/200),(291/1000)⟩<85/100 := by decide +kernel
private theorem cell_7 : cost ⟨(39/200),(1/5),(2431/200),(12583/1000),(2869/10000)⟩<85/100 := by decide +kernel
private theorem cell_8 : cost ⟨(39/200),(1/5),(12583/1000),(13119/1000),(141/500)⟩<85/100 := by decide +kernel
private theorem cell_9 : cost ⟨(39/200),(1/5),(13119/1000),(3447/250),(2761/10000)⟩<85/100 := by decide +kernel
private theorem cell_10 : cost ⟨(39/200),(1/5),(3447/250),(117/8),(1347/5000)⟩<85/100 := by decide +kernel
private theorem cell_11 : cost ⟨(39/200),(1/5),(117/8),(3187/200),(523/2000)⟩<85/100 := by decide +kernel
private theorem cell_12 : cost ⟨(39/200),(1/5),(3187/200),(4393/250),(1253/5000)⟩<85/100 := by decide +kernel
private theorem cell_13 : cost ⟨(39/200),(1/5),(4393/250),(19619/1000),(1193/5000)⟩<85/100 := by decide +kernel
private theorem cell_14 : cost ⟨(39/200),(1/5),(19619/1000),(22819/1000),(1129/5000)⟩<85/100 := by decide +kernel
private theorem cell_15 : cost ⟨(39/200),(1/5),(22819/1000),(26819/1000),(1047/5000)⟩<85/100 := by decide +kernel
private theorem cell_16 : cost ⟨(39/200),(1/5),(26819/1000),(30819/1000),(1931/10000)⟩<85/100 := by decide +kernel
private theorem cell_17 : cost ⟨(39/200),(1/5),(30819/1000),(34819/1000),(901/5000)⟩<85/100 := by decide +kernel
private theorem cell_18 : cost ⟨(39/200),(1/5),(34819/1000),(38819/1000),(339/2000)⟩<85/100 := by decide +kernel
private theorem cell_19 : cost ⟨(39/200),(1/5),(38819/1000),(42819/1000),(803/5000)⟩<85/100 := by decide +kernel
private theorem cell_20 : cost ⟨(39/200),(1/5),(42819/1000),46,(1529/10000)⟩<85/100 := by decide +kernel

/-- Exact mass rows for the radius interval [0.195, 0.200]. -/
theorem cover_7 {a x : ℝ} (hl : (39/200)≤a) (hu : a≤(1/5)) (hx : (5457/500)≤x) (hX : x≤46) :
    ∃ b : Row, (b.al:ℝ)≤a ∧ a≤b.au ∧ (b.au:ℝ)≤1/5 ∧ 0≤(b.al:ℝ) ∧ 0≤(b.xl:ℝ) ∧ (b.xl:ℝ)≤x ∧
      x≤b.xu ∧ (b.xu:ℝ)≤46 ∧ 0≤(b.rootBound:ℝ) ∧ 1≤(b.rootBound:ℝ)^2*(b.xl:ℝ) ∧ cost b<85/100 := by
  by_cases h0 : x≤(1373/125)
  · refine ⟨⟨(39/200),(1/5),(5457/500),(1373/125),(3027/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_0⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [hx] | linarith only [h0]
  by_cases h1 : x≤(1384/125)
  · refine ⟨⟨(39/200),(1/5),(1373/125),(1384/125),(1509/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_1⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h0)] | linarith only [h1]
  by_cases h2 : x≤(11183/1000)
  · refine ⟨⟨(39/200),(1/5),(1384/125),(11183/1000),(1503/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_2⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h1)] | linarith only [h2]
  by_cases h3 : x≤(5661/500)
  · refine ⟨⟨(39/200),(1/5),(11183/1000),(5661/500),(2991/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_3⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h2)] | linarith only [h3]
  by_cases h4 : x≤(577/50)
  · refine ⟨⟨(39/200),(1/5),(5661/500),(577/50),(743/2500)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_4⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h3)] | linarith only [h4]
  by_cases h5 : x≤(11813/1000)
  · refine ⟨⟨(39/200),(1/5),(577/50),(11813/1000),(184/625)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_5⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h4)] | linarith only [h5]
  by_cases h6 : x≤(2431/200)
  · refine ⟨⟨(39/200),(1/5),(11813/1000),(2431/200),(291/1000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_6⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h5)] | linarith only [h6]
  by_cases h7 : x≤(12583/1000)
  · refine ⟨⟨(39/200),(1/5),(2431/200),(12583/1000),(2869/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_7⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h6)] | linarith only [h7]
  by_cases h8 : x≤(13119/1000)
  · refine ⟨⟨(39/200),(1/5),(12583/1000),(13119/1000),(141/500)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_8⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h7)] | linarith only [h8]
  by_cases h9 : x≤(3447/250)
  · refine ⟨⟨(39/200),(1/5),(13119/1000),(3447/250),(2761/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_9⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h8)] | linarith only [h9]
  by_cases h10 : x≤(117/8)
  · refine ⟨⟨(39/200),(1/5),(3447/250),(117/8),(1347/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_10⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h9)] | linarith only [h10]
  by_cases h11 : x≤(3187/200)
  · refine ⟨⟨(39/200),(1/5),(117/8),(3187/200),(523/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_11⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h10)] | linarith only [h11]
  by_cases h12 : x≤(4393/250)
  · refine ⟨⟨(39/200),(1/5),(3187/200),(4393/250),(1253/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_12⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h11)] | linarith only [h12]
  by_cases h13 : x≤(19619/1000)
  · refine ⟨⟨(39/200),(1/5),(4393/250),(19619/1000),(1193/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_13⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h12)] | linarith only [h13]
  by_cases h14 : x≤(22819/1000)
  · refine ⟨⟨(39/200),(1/5),(19619/1000),(22819/1000),(1129/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_14⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h13)] | linarith only [h14]
  by_cases h15 : x≤(26819/1000)
  · refine ⟨⟨(39/200),(1/5),(22819/1000),(26819/1000),(1047/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_15⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h14)] | linarith only [h15]
  by_cases h16 : x≤(30819/1000)
  · refine ⟨⟨(39/200),(1/5),(26819/1000),(30819/1000),(1931/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_16⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h15)] | linarith only [h16]
  by_cases h17 : x≤(34819/1000)
  · refine ⟨⟨(39/200),(1/5),(30819/1000),(34819/1000),(901/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_17⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h16)] | linarith only [h17]
  by_cases h18 : x≤(38819/1000)
  · refine ⟨⟨(39/200),(1/5),(34819/1000),(38819/1000),(339/2000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_18⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h17)] | linarith only [h18]
  by_cases h19 : x≤(42819/1000)
  · refine ⟨⟨(39/200),(1/5),(38819/1000),(42819/1000),(803/5000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_19⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h18)] | linarith only [h19]
  refine ⟨⟨(39/200),(1/5),(42819/1000),46,(1529/10000)⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cell_20⟩ <;>
      norm_num <;> first | linarith only [hl] | linarith only [hu] | linarith only [(le_of_not_ge h19)] | linarith only [hX]

end Borcea.InnerTwentyPanels

