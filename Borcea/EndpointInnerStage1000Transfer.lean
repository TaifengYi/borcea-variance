import Borcea.EndpointInnerStagePhysicalBox
import Borcea.EndpointInnerStageOrdinaryBox

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus High

theorem EndpointViolation.inner_ratio_from1000_of_bands {m : ℕ} (hm : 1000≤m) (hmU : m≤1500)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stage1000Small0 : OrdinaryCovered ⟨⟨0.105,0.11⟩,⟨(1/6),0.9⟩,⟨11.025,18.15⟩⟩ 0.987 (17/5) 1000)
    (stage1000Small1 : OrdinaryCovered ⟨⟨0.11,0.12⟩,⟨(1/6),0.9⟩,⟨12.1,21.6⟩⟩ 0.985 (17/5) 1000)
    (stage1000Small2 : OrdinaryCovered ⟨⟨0.12,0.13⟩,⟨(1/6),0.9⟩,⟨14.4,25.35⟩⟩ 0.983 (17/5) 1000)
    (stage1000Small3 : OrdinaryCovered ⟨⟨0.13,0.14⟩,⟨(1/6),0.9⟩,⟨16.9,29.4⟩⟩ 0.98 (17/5) 1000)
    (stage1000Small4 : OrdinaryCovered ⟨⟨0.14,0.15⟩,⟨(1/6),0.9⟩,⟨19.6,33.75⟩⟩ 0.977 (17/5) 1000)
    (stage1000Small5 : OrdinaryCovered ⟨⟨0.15,0.16⟩,⟨(1/6),0.9⟩,⟨22.5,38.4⟩⟩ 0.974 (17/5) 1000)
    (stage1000Band4 : Covered ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/2)⟩,⟨(4951/200),(324/5)⟩⟩ (967/1000) (17/5) (933/1000))
    (stage1000Band5 : Covered ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(4951/200),(324/5)⟩⟩ (967/1000) (17/5) (789/1000))
    (stage1000Band6 : Covered ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(1/2)⟩,⟨(3888/125),80⟩⟩ (24/25) (17/5) (933/1000))
    (stage1000Band7 : Covered ⟨⟨(9/50),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(3888/125),80⟩⟩ (24/25) (17/5) (773/1000))
    (stage1000Band8 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(1/2)⟩,⟨(942/25),(576/5)⟩⟩ (471/500) (17/5) (933/1000))
    (stage1000Band9 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(942/25),(576/5)⟩⟩ (471/500) (17/5) (371/500))
    (stage1000Band10 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(1/2)⟩,⟨(10627/250),(784/5)⟩⟩ (369/500) (17/5) (933/1000))
    (stage1000Band11 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(10627/250),(784/5)⟩⟩ (369/500) (17/5) (71/100))
    (stage1000Band12 : Covered ⟨⟨(7/25),(8/25)⟩,⟨(1/6),(1/2)⟩,⟨(57859/1000),(1024/5)⟩⟩ (369/500) (9/2) (933/1000))
    (stage1000Band13 : Covered ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(57859/1000),(1024/5)⟩⟩ (369/500) (17/5) (677/1000))
    (stage1000Band14 : Covered ⟨⟨(8/25),(7/20)⟩,⟨(1/6),(1/2)⟩,⟨(75571/1000),245⟩⟩ (369/500) (9/2) (933/1000))
    (stage1000Band15 : Covered ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(75571/1000),245⟩⟩ (369/500) (17/5) (653/1000))
    (stage1000Band16 : Covered ⟨⟨(7/20),(19/50)⟩,⟨(1/6),(1/2)⟩,⟨(22601/250),(1444/5)⟩⟩ (369/500) (9/2) (933/1000))
    (stage1000Band17 : Covered ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(22601/250),(1444/5)⟩⟩ (369/500) (17/5) (629/1000))
    (ha : 21/200≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  obtain ⟨r,rl,ru,re,floor,s1,sfloor⟩ :=
    v.inner_stage_coordinates (by omega) ζ hζ ha hA hdr
  have r0 : 0≤r := by linarith only [rl]
  have rlo : 1/6≤r := rl
  have rhi : r≤9/10 := ru
  by_cases a0 : a≤0.11
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [ha,a0])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.987:ℝ)≤1-(0.11:ℝ)^2 by norm_num).trans (sfloor _ a0 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1000Small0
  by_cases a1 : a≤0.12
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a0,a1])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.985:ℝ)≤1-(0.12:ℝ)^2 by norm_num).trans (sfloor _ a1 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1000Small1
  by_cases a2 : a≤0.13
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a1,a2])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.983:ℝ)≤1-(0.13:ℝ)^2 by norm_num).trans (sfloor _ a2 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1000Small2
  by_cases a3 : a≤0.14
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a2,a3])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.98:ℝ)≤1-(0.14:ℝ)^2 by norm_num).trans (sfloor _ a3 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1000Small3
  by_cases a4 : a≤0.15
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a3,a4])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.977:ℝ)≤1-(0.15:ℝ)^2 by norm_num).trans (sfloor _ a4 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1000Small4
  by_cases a5 : a≤0.16
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a4,a5])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.974:ℝ)≤1-(0.16:ℝ)^2 by norm_num).trans (sfloor _ a5 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1000Small5
  by_cases a6 : a≤(9/50)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a5,a6])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((967/1000):ℝ)≤1-((9/50):ℝ)^2 by norm_num).trans (sfloor _ a6 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band4
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(9/50))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a5,a6])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((967/1000):ℝ)≤1-((9/50):ℝ)^2 by norm_num).trans (sfloor _ a6 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band5
        (Or.inl rfl)
  by_cases a7 : a≤(1/5)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a6,a7])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((24/25):ℝ)≤1-((1/5):ℝ)^2 by norm_num).trans (sfloor _ a7 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band6
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(1/5))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a6,a7])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((24/25):ℝ)≤1-((1/5):ℝ)^2 by norm_num).trans (sfloor _ a7 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band7
        (Or.inl rfl)
  by_cases a8 : a≤(6/25)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a7,a8])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((471/500):ℝ)≤1-((6/25):ℝ)^2 by norm_num).trans (sfloor _ a8 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band8
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(6/25))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a7,a8])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((471/500):ℝ)≤1-((6/25):ℝ)^2 by norm_num).trans (sfloor _ a8 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band9
        (Or.inl rfl)
  by_cases a9 : a≤(7/25)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a8,a9])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band10
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(7/25))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a8,a9])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band11
        (Or.inl rfl)
  by_cases a10 : a≤(8/25)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a9,a10])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band12
        (Or.inr ⟨rfl,by linarith only [le_of_not_ge a9],ratio⟩)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(8/25))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a9,a10])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band13
        (Or.inl rfl)
  by_cases a11 : a≤(7/20)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a10,a11])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band14
        (Or.inr ⟨rfl,by linarith only [le_of_not_ge a10],ratio⟩)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(7/20))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a10,a11])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band15
        (Or.inl rfl)
  have a12 : a≤(19/50) := hA
  by_cases ratio : r≤1/2
  · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a11,a12])
      (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
      (by push_cast;exact floor) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band16
      (Or.inr ⟨rfl,by linarith only [le_of_not_ge a11],ratio⟩)
  · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(19/50))
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a11,a12])
      (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
      (by push_cast;exact floor) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1000Band17
      (Or.inl rfl)

end Borcea
