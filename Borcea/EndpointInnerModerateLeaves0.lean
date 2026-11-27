import Borcea.EndpointInnerModerateCoverTools
import Borcea.EndpointInnerModerateBank0
import Borcea.EndpointInnerModerateGaussian0

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem leaf1 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (43/250)≤g) (gu : g≤(393/500)) (jl : 0≤j) (ju : j≤(23/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box1 (7/25) (2/5) 0 (23/200) (971/1000) (4233/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box1] <;> exact gl)
    (by norm_num [box1] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price1⟩)
  exact mass_of_sector (v:=(721/2000)) (d:=(417/5000)) (b:=(5247/5000)) (T:=(20623/10000)) (by decide +kernel)

theorem leaf2 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (43/250)≤g) (gu : g≤(651/2000)) (jl : (23/200)≤j) (ju : j≤(23/100)) : Found a X g j := by
  apply found_of_leaf s joint sch box2 (7/25) (2/5) (23/200) (23/100) (987/1000) (8591/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box2] <;> exact gl)
    (by norm_num [box2] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price2⟩)
  exact mass_of_sector (v:=(2311/5000)) (d:=(417/5000)) (b:=(9769/10000)) (T:=(20623/10000)) (by decide +kernel)

theorem leaf3 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (651/2000)≤g) (gu : g≤(479/1000)) (jl : (23/200)≤j) (ju : j≤(23/100)) : Found a X g j := by
  apply found_of_leaf s joint sch box3 (7/25) (2/5) (23/200) (23/100) (491/500) (4279/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box3] <;> exact gl)
    (by norm_num [box3] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price3⟩)
  exact mass_of_sector (v:=(2733/5000)) (d:=(417/5000)) (b:=(10603/10000)) (T:=(9757/2500)) (by decide +kernel)

theorem leaf4 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (479/1000)≤g) (gu : g≤(393/500)) (jl : (23/200)≤j) (ju : j≤(23/100)) : Found a X g j := by
  apply found_of_leaf s joint sch box4 (7/25) (2/5) (23/200) (23/100) (971/1000) (8493/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box4] <;> exact gl)
    (by norm_num [box4] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price4⟩)
  exact mass_of_sector (v:=(2733/5000)) (d:=(417/5000)) (b:=(6069/5000)) (T:=(28717/5000)) (by decide +kernel)

theorem leaf5 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (393/500)≤g) (gu : g≤(7/5)) (jl : 0≤j) (ju : j≤(23/100)) : Found a X g j := by
  apply found_of_leaf s joint sch box5 (7/25) (2/5) 0 (23/100) (19/20) (8341/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box5] <;> exact gl)
    (by norm_num [box5] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inr (Or.inl price5)

theorem leaf6 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (43/250)≤g) (gu : g≤(651/2000)) (jl : (23/100)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box6 (7/25) (2/5) (23/100) (1/2) (987/1000) (8619/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box6] <;> exact gl)
    (by norm_num [box6] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf7 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (651/2000)≤g) (gu : g≤(4023/10000)) (jl : (23/100)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box7 (7/25) (2/5) (23/100) (1/2) (123/125) (4301/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box7] <;> exact gl)
    (by norm_num [box7] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf8 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (4023/10000)≤g) (gu : g≤(843/2000)) (jl : (23/100)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box8 (7/25) (2/5) (23/100) (1/2) (123/125) (4299/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box8] <;> exact gl)
    (by norm_num [box8] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf9 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (843/2000)≤g) (gu : g≤(4407/10000)) (jl : (23/100)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box9 (7/25) (2/5) (23/100) (1/2) (983/1000) (4297/5000) (351/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box9] <;> exact gl)
    (by norm_num [box9] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price9⟩)
  exact mass_of_sector (v:=(1121/2000)) (d:=(417/5000)) (b:=(11439/10000)) (T:=(50539/10000)) (by decide +kernel)

theorem leaf10 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (4407/10000)≤g) (gu : g≤(4599/10000)) (jl : (23/100)≤j) (ju : j≤(1319/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box10 (7/25) (17/50) (23/100) (1319/5000) (493/500) (9221/10000) (373/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box10] <;> exact gl)
    (by norm_num [box10] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price10⟩)
  exact mass_of_sector (v:=(5743/10000)) (d:=(417/5000)) (b:=(5753/5000)) (T:=(52841/10000)) (by decide +kernel)

theorem leaf11 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (4599/10000)≤g) (gu : g≤(479/1000)) (jl : (23/100)≤j) (ju : j≤(1319/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box11 (7/25) (17/50) (23/100) (1319/5000) (493/500) (9217/10000) (391/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box11] <;> exact gl)
    (by norm_num [box11] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price11⟩)
  exact mass_of_sector (v:=(5897/10000)) (d:=(417/5000)) (b:=(2889/2500)) (T:=(55143/10000)) (by decide +kernel)

theorem leaf12 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (4407/10000)≤g) (gu : g≤(479/1000)) (jl : (1319/5000)≤j) (ju : j≤(119/400)) : Found a X g j := by
  apply found_of_leaf s joint sch box12 (7/25) (17/50) (1319/5000) (119/400) (493/500) (2307/2500) (73/100)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box12] <;> exact gl)
    (by norm_num [box12] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf13 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (4407/10000)≤g) (gu : g≤(479/1000)) (jl : (119/400)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box13 (7/25) (17/50) (119/400) (73/200) (493/500) (9239/10000) (731/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box13] <;> exact gl)
    (by norm_num [box13] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf14 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (4407/10000)≤g) (gu : g≤(479/1000)) (jl : (73/200)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box14 (7/25) (17/50) (73/200) (1/2) (493/500) (463/500) (369/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box14] <;> exact gl)
    (by norm_num [box14] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf15 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (17/50)≤a) (au : a≤(2/5)) (gl : (4407/10000)≤g) (gu : g≤(479/1000)) (jl : (23/100)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box15 (17/50) (2/5) (23/100) (1/2) (491/500) (9173/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box15] <;> exact gl)
    (by norm_num [box15] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf16 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (479/1000)≤g) (gu : g≤(2587/5000)) (jl : (23/100)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box16 (7/25) (2/5) (23/100) (73/200) (49/50) (8577/10000) (199/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box16] <;> exact gl)
    (by norm_num [box16] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price16⟩)
  exact mass_of_sector (v:=(6237/10000)) (d:=(417/5000)) (b:=(11423/10000)) (T:=(28717/5000)) (by decide +kernel)

theorem leaf17 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (2587/5000)≤g) (gu : g≤(2779/5000)) (jl : (23/100)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box17 (7/25) (2/5) (23/100) (73/200) (979/1000) (8569/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box17] <;> exact gl)
    (by norm_num [box17] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price17⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass320) (by norm_num [box17]) (by norm_num [box17]) (by norm_num)

theorem leaf18 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (2779/5000)≤g) (gu : g≤(2971/5000)) (jl : (23/100)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box18 (7/25) (3/10) (23/100) (73/200) (197/200) (9687/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box18] <;> exact gl)
    (by norm_num [box18] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price18⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass320) (by norm_num [box18]) (by norm_num [box18]) (by norm_num)

theorem leaf19 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(2/5)) (gl : (2779/5000)≤g) (gu : g≤(2971/5000)) (jl : (23/100)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box19 (3/10) (2/5) (23/100) (73/200) (977/1000) (1747/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box19] <;> exact gl)
    (by norm_num [box19] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price19⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass320) (by norm_num [box19]) (by norm_num [box19]) (by norm_num)

theorem leaf20 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (2971/5000)≤g) (gu : g≤(253/400)) (jl : (23/100)≤j) (ju : j≤(1/4)) : Found a X g j := by
  apply found_of_leaf s joint sch box20 (7/25) (3/10) (23/100) (1/4) (123/125) (4839/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box20] <;> exact gl)
    (by norm_num [box20] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price20⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass280) (by norm_num [box20]) (by norm_num [box20]) (by norm_num)

theorem leaf21 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (2971/5000)≤g) (gu : g≤(253/400)) (jl : (1/4)≤j) (ju : j≤(123/400)) : Found a X g j := by
  apply found_of_leaf s joint sch box21 (7/25) (3/10) (1/4) (123/400) (123/125) (4843/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box21] <;> exact gl)
    (by norm_num [box21] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price21⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass320) (by norm_num [box21]) (by norm_num [box21]) (by norm_num)

theorem leaf22 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (2971/5000)≤g) (gu : g≤(253/400)) (jl : (123/400)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box22 (7/25) (3/10) (123/400) (73/200) (123/125) (2427/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box22] <;> exact gl)
    (by norm_num [box22] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price22⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass340) (by norm_num [box22]) (by norm_num [box22]) (by norm_num)

theorem leaf23 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(2/5)) (gl : (2971/5000)≤g) (gu : g≤(253/400)) (jl : (23/100)≤j) (ju : j≤(73/200)) : Found a X g j := by
  apply found_of_leaf s joint sch box23 (3/10) (2/5) (23/100) (73/200) (122/125) (4363/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box23] <;> exact gl)
    (by norm_num [box23] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price23⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass340) (by norm_num [box23]) (by norm_num [box23]) (by norm_num)

theorem leaf24 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (479/1000)≤g) (gu : g≤(253/400)) (jl : (73/200)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box24 (7/25) (2/5) (73/200) (1/2) (122/125) (4293/5000) (13/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box24] <;> exact gl)
    (by norm_num [box24] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf25 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (253/400)≤g) (gu : g≤(393/500)) (jl : (23/100)≤j) (ju : j≤(1/4)) : Found a X g j := by
  apply found_of_leaf s joint sch box25 (7/25) (2/5) (23/100) (1/4) (971/1000) (213/250) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box25] <;> exact gl)
    (by norm_num [box25] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price25⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass280) (by norm_num [box25]) (by norm_num [box25]) (by norm_num)

theorem leaf26 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (253/400)≤g) (gu : g≤(1773/2500)) (jl : (1/4)≤j) (ju : j≤(13/40)) : Found a X g j := by
  apply found_of_leaf s joint sch box26 (7/25) (17/50) (1/4) (13/40) (979/1000) (9173/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box26] <;> exact gl)
    (by norm_num [box26] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price26⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass340) (by norm_num [box26]) (by norm_num [box26]) (by norm_num)

theorem leaf27 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(59/200)) (gl : (253/400)≤g) (gu : g≤(1629/2500)) (jl : (13/40)≤j) (ju : j≤(29/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box27 (7/25) (59/200) (13/40) (29/80) (123/125) (9779/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box27] <;> exact gl)
    (by norm_num [box27] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price27⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass340) (by norm_num [box27]) (by norm_num [box27]) (by norm_num)

theorem leaf28 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(59/200)) (gl : (1629/2500)≤g) (gu : g≤(1677/2500)) (jl : (13/40)≤j) (ju : j≤(29/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box28 (7/25) (59/200) (13/40) (29/80) (123/125) (4887/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box28] <;> exact gl)
    (by norm_num [box28] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price28⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass350) (by norm_num [box28]) (by norm_num [box28]) (by norm_num)

end Borcea.ScaledDrift.InnerModerate
