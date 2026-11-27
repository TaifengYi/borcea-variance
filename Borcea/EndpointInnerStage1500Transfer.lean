import Borcea.EndpointInnerStagePhysicalBox
import Borcea.EndpointInnerStageOrdinaryBox

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus High

theorem EndpointViolation.inner_ratio_from1500_of_bands {m : ℕ} (hm : 1500≤m) (hmU : m≤2000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stage1500Small0 : OrdinaryCovered ⟨⟨0.105,0.11⟩,⟨(1/6),0.9⟩,⟨16.537,24.2⟩⟩ 0.987 (17/5) 1500)
    (stage1500Small1 : OrdinaryCovered ⟨⟨0.11,0.12⟩,⟨(1/6),0.9⟩,⟨18.15,28.8⟩⟩ 0.985 (17/5) 1500)
    (stage1500Small2 : OrdinaryCovered ⟨⟨0.12,0.13⟩,⟨(1/6),0.9⟩,⟨21.6,33.8⟩⟩ 0.983 (17/5) 1500)
    (stage1500Band4 : Covered ⟨⟨(13/100),(7/50)⟩,⟨(1/6),(1/2)⟩,⟨(24843/1000),(196/5)⟩⟩ (49/50) (17/5) (933/1000))
    (stage1500Band5 : Covered ⟨⟨(13/100),(7/50)⟩,⟨(1/2),(9/10)⟩,⟨(24843/1000),(196/5)⟩⟩ (49/50) (17/5) (411/500))
    (stage1500Band6 : Covered ⟨⟨(7/50),(3/20)⟩,⟨(1/6),(1/2)⟩,⟨(28723/1000),45⟩⟩ (977/1000) (17/5) (933/1000))
    (stage1500Band7 : Covered ⟨⟨(7/50),(3/20)⟩,⟨(1/2),(9/10)⟩,⟨(28723/1000),45⟩⟩ (977/1000) (17/5) (407/500))
    (stage1500Band8 : Covered ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(1/2)⟩,⟨(32771/1000),(57801/1000)⟩⟩ (971/1000) (17/5) (933/1000))
    (stage1500Band9 : Covered ⟨⟨(3/20),(17/100)⟩,⟨(1/2),(9/10)⟩,⟨(32771/1000),(57801/1000)⟩⟩ (971/1000) (17/5) (797/1000))
    (stage1500Band10 : Covered ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(1/2)⟩,⟨(5202/125),80⟩⟩ (24/25) (17/5) (933/1000))
    (stage1500Band11 : Covered ⟨⟨(17/100),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(5202/125),80⟩⟩ (24/25) (17/5) (773/1000))
    (stage1500Band12 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(1/2)⟩,⟨(56519/1000),(576/5)⟩⟩ (471/500) (17/5) (933/1000))
    (stage1500Band13 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(56519/1000),(576/5)⟩⟩ (471/500) (17/5) (371/500))
    (stage1500Band14 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(1/2)⟩,⟨(63763/1000),(784/5)⟩⟩ (369/500) (17/5) (933/1000))
    (stage1500Band15 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(63763/1000),(784/5)⟩⟩ (369/500) (17/5) (71/100))
    (stage1500Band16 : Covered ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(1/2)⟩,⟨(21697/250),(1089/5)⟩⟩ (369/500) (9/2) (933/1000))
    (stage1500Band17 : Covered ⟨⟨(7/25),(33/100)⟩,⟨(1/2),(9/10)⟩,⟨(21697/250),(1089/5)⟩⟩ (369/500) (17/5) (669/1000))
    (stage1500Band18 : Covered ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(1/2)⟩,⟨(15069/125),(1444/5)⟩⟩ (369/500) (9/2) (933/1000))
    (stage1500Band19 : Covered ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(15069/125),(1444/5)⟩⟩ (369/500) (17/5) (629/1000))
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
      (by norm_num) (by norm_num) stage1500Small0
  by_cases a1 : a≤0.12
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a0,a1])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.985:ℝ)≤1-(0.12:ℝ)^2 by norm_num).trans (sfloor _ a1 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1500Small1
  by_cases a2 : a≤0.13
  · exact v.inner_stage_ordinary_box (by decide) hm hmU ζ hζ re _ _
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a1,a2])
      (by constructor <;> norm_num <;> linarith only [rl,ru])
      (by push_cast;exact (show (0.983:ℝ)≤1-(0.13:ℝ)^2 by norm_num).trans (sfloor _ a2 (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) stage1500Small2
  by_cases a3 : a≤(7/50)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a2,a3])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((49/50):ℝ)≤1-((7/50):ℝ)^2 by norm_num).trans (sfloor _ a3 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band4
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(7/50))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a2,a3])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((49/50):ℝ)≤1-((7/50):ℝ)^2 by norm_num).trans (sfloor _ a3 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band5
        (Or.inl rfl)
  by_cases a4 : a≤(3/20)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a3,a4])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((977/1000):ℝ)≤1-((3/20):ℝ)^2 by norm_num).trans (sfloor _ a4 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band6
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(3/20))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a3,a4])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((977/1000):ℝ)≤1-((3/20):ℝ)^2 by norm_num).trans (sfloor _ a4 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band7
        (Or.inl rfl)
  by_cases a5 : a≤(17/100)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a4,a5])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((971/1000):ℝ)≤1-((17/100):ℝ)^2 by norm_num).trans (sfloor _ a5 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band8
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(17/100))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a4,a5])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((971/1000):ℝ)≤1-((17/100):ℝ)^2 by norm_num).trans (sfloor _ a5 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band9
        (Or.inl rfl)
  by_cases a6 : a≤(1/5)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a5,a6])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((24/25):ℝ)≤1-((1/5):ℝ)^2 by norm_num).trans (sfloor _ a6 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band10
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(1/5))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a5,a6])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((24/25):ℝ)≤1-((1/5):ℝ)^2 by norm_num).trans (sfloor _ a6 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band11
        (Or.inl rfl)
  by_cases a7 : a≤(6/25)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a6,a7])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((471/500):ℝ)≤1-((6/25):ℝ)^2 by norm_num).trans (sfloor _ a7 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band12
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(6/25))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a6,a7])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact (show ((471/500):ℝ)≤1-((6/25):ℝ)^2 by norm_num).trans (sfloor _ a7 (by norm_num))) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band13
        (Or.inl rfl)
  by_cases a8 : a≤(7/25)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a7,a8])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band14
        (Or.inl rfl)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(7/25))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a7,a8])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band15
        (Or.inl rfl)
  by_cases a9 : a≤(33/100)
  · by_cases ratio : r≤1/2
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a8,a9])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band16
        (Or.inr ⟨rfl,by linarith only [le_of_not_ge a8],ratio⟩)
    · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(33/100))
        (by constructor <;> norm_num <;> linarith only [le_of_not_ge a8,a9])
        (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
        (by push_cast;exact floor) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band17
        (Or.inl rfl)
  have a10 : a≤(19/50) := hA
  by_cases ratio : r≤1/2
  · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ 0
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a9,a10])
      (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
      (by push_cast;exact floor) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band18
      (Or.inr ⟨rfl,by linarith only [le_of_not_ge a9],ratio⟩)
  · exact v.inner_stage_integral_box (by decide) hm (show m≤2000 by omega) ζ hζ re s1 _ _ _ _ (4/5*(19/50))
      (by constructor <;> norm_num <;> linarith only [le_of_not_ge a9,a10])
      (by constructor <;> norm_num <;> linarith only [rl,ru,ratio]) r0
      (by push_cast;exact floor) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) stage1500Band19
      (Or.inl rfl)

end Borcea
