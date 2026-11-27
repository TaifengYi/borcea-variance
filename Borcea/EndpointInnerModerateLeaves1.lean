import Borcea.EndpointInnerModerateCoverTools
import Borcea.EndpointInnerModerateBank1
import Borcea.EndpointInnerModerateGaussian0
import Borcea.EndpointInnerModerateGaussian1

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem leaf29 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(59/200)) (gl : (253/400)≤g) (gu : g≤(1677/2500)) (jl : (29/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box29 (7/25) (59/200) (29/80) (2/5) (123/125) (9789/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box29] <;> exact gl)
    (by norm_num [box29] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf30 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(31/100)) (gl : (253/400)≤g) (gu : g≤(1677/2500)) (jl : (13/40)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box30 (59/200) (31/100) (13/40) (2/5) (491/500) (4887/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box30] <;> exact gl)
    (by norm_num [box30] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price30⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass340) (by norm_num [box30]) (by norm_num [box30]) (by norm_num)

theorem leaf31 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(23/80)) (gl : (1677/2500)≤g) (gu : g≤(69/100)) (jl : (13/40)≤j) (ju : j≤(29/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box31 (7/25) (23/80) (13/40) (29/80) (123/125) (4937/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box31] <;> exact gl)
    (by norm_num [box31] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price31⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass360) (by norm_num [box31]) (by norm_num [box31]) (by norm_num)

theorem leaf32 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(59/200)) (gl : (1677/2500)≤g) (gu : g≤(69/100)) (jl : (13/40)≤j) (ju : j≤(29/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box32 (23/80) (59/200) (13/40) (29/80) (983/1000) (2469/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box32] <;> exact gl)
    (by norm_num [box32] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price32⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass350) (by norm_num [box32]) (by norm_num [box32]) (by norm_num)

theorem leaf33 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(59/200)) (gl : (1677/2500)≤g) (gu : g≤(69/100)) (jl : (29/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box33 (7/25) (59/200) (29/80) (2/5) (983/1000) (1957/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box33] <;> exact gl)
    (by norm_num [box33] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf34 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(31/100)) (gl : (1677/2500)≤g) (gu : g≤(69/100)) (jl : (13/40)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box34 (59/200) (31/100) (13/40) (2/5) (491/500) (977/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box34] <;> exact gl)
    (by norm_num [box34] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price34⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass350) (by norm_num [box34]) (by norm_num [box34]) (by norm_num)

theorem leaf35 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(23/80)) (gl : (69/100)≤g) (gu : g≤(1773/2500)) (jl : (13/40)≤j) (ju : j≤(29/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box35 (7/25) (23/80) (13/40) (29/80) (983/1000) (987/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box35] <;> exact gl)
    (by norm_num [box35] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price35⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass370) (by norm_num [box35]) (by norm_num [box35]) (by norm_num)

theorem leaf36 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(23/80)) (gl : (69/100)≤g) (gu : g≤(1773/2500)) (jl : (29/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box36 (7/25) (23/80) (29/80) (2/5) (983/1000) (1977/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box36] <;> exact gl)
    (by norm_num [box36] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf37 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(59/200)) (gl : (69/100)≤g) (gu : g≤(1773/2500)) (jl : (13/40)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box37 (23/80) (59/200) (13/40) (2/5) (983/1000) (9871/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box37] <;> exact gl)
    (by norm_num [box37] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price37⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass360) (by norm_num [box37]) (by norm_num [box37]) (by norm_num)

theorem leaf38 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(31/100)) (gl : (69/100)≤g) (gu : g≤(1773/2500)) (jl : (13/40)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box38 (59/200) (31/100) (13/40) (2/5) (491/500) (1953/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box38] <;> exact gl)
    (by norm_num [box38] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price38⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass360) (by norm_num [box38]) (by norm_num [box38]) (by norm_num)

theorem leaf39 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (31/100)≤a) (au : a≤(17/50)) (gl : (253/400)≤g) (gu : g≤(1773/2500)) (jl : (13/40)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box39 (31/100) (17/50) (13/40) (2/5) (979/1000) (9557/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box39] <;> exact gl)
    (by norm_num [box39] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price39⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass350) (by norm_num [box39]) (by norm_num [box39]) (by norm_num)

theorem leaf40 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (17/50)≤a) (au : a≤(2/5)) (gl : (253/400)≤g) (gu : g≤(1773/2500)) (jl : (1/4)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box40 (17/50) (2/5) (1/4) (2/5) (973/1000) (9119/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box40] <;> exact gl)
    (by norm_num [box40] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price40⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass340) (by norm_num [box40]) (by norm_num [box40]) (by norm_num)

theorem leaf41 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (253/400)≤g) (gu : g≤(1773/2500)) (jl : (2/5)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box41 (7/25) (2/5) (2/5) (1/2) (973/1000) (4289/5000) (11/50)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box41] <;> exact gl)
    (by norm_num [box41] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf42 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (1/4)≤j) (ju : j≤(5/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box42 (7/25) (17/50) (1/4) (5/16) (977/1000) (9157/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box42] <;> exact gl)
    (by norm_num [box42] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price42⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass320) (by norm_num [box42]) (by norm_num [box42]) (by norm_num)

theorem leaf43 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (5/16)≤j) (ju : j≤(1719/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box43 (7/25) (17/50) (5/16) (1719/5000) (977/1000) (1147/1250) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box43] <;> exact gl)
    (by norm_num [box43] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price43⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass350) (by norm_num [box43]) (by norm_num [box43]) (by norm_num)

theorem leaf44 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (1773/2500)≤g) (gu : g≤(1869/2500)) (jl : (1719/5000)≤j) (ju : j≤(1797/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box44 (7/25) (3/10) (1719/5000) (1797/5000) (981/1000) (606/625) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box44] <;> exact gl)
    (by norm_num [box44] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price44⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass360) (by norm_num [box44]) (by norm_num [box44]) (by norm_num)

theorem leaf45 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(57/200)) (gl : (1773/2500)≤g) (gu : g≤(1821/2500)) (jl : (1797/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box45 (7/25) (57/200) (1797/5000) (3/8) (983/1000) (1983/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box45] <;> exact gl)
    (by norm_num [box45] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price45⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass370) (by norm_num [box45]) (by norm_num [box45]) (by norm_num)

theorem leaf46 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(29/100)) (gl : (1773/2500)≤g) (gu : g≤(1821/2500)) (jl : (1797/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box46 (57/200) (29/100) (1797/5000) (3/8) (983/1000) (9917/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box46] <;> exact gl)
    (by norm_num [box46] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price46⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass370) (by norm_num [box46]) (by norm_num [box46]) (by norm_num)

theorem leaf47 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(29/100)) (gl : (1821/2500)≤g) (gu : g≤(1869/2500)) (jl : (1797/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box47 (7/25) (29/100) (1797/5000) (3/8) (491/500) (123/125) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box47] <;> exact gl)
    (by norm_num [box47] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price47⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass375) (by norm_num [box47]) (by norm_num [box47]) (by norm_num)

theorem leaf48 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (1773/2500)≤g) (gu : g≤(1821/2500)) (jl : (1797/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box48 (29/100) (3/10) (1797/5000) (3/8) (491/500) (4923/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box48] <;> exact gl)
    (by norm_num [box48] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price48⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass370) (by norm_num [box48]) (by norm_num [box48]) (by norm_num)

theorem leaf49 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (1821/2500)≤g) (gu : g≤(1869/2500)) (jl : (1797/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box49 (29/100) (3/10) (1797/5000) (3/8) (981/1000) (9841/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box49] <;> exact gl)
    (by norm_num [box49] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price49⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass375) (by norm_num [box49]) (by norm_num [box49]) (by norm_num)

theorem leaf50 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(31/100)) (gl : (1773/2500)≤g) (gu : g≤(1869/2500)) (jl : (1719/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box50 (3/10) (31/100) (1719/5000) (3/8) (981/1000) (2459/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box50] <;> exact gl)
    (by norm_num [box50] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price50⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass370) (by norm_num [box50]) (by norm_num [box50]) (by norm_num)

theorem leaf51 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (31/100)≤a) (au : a≤(17/50)) (gl : (1773/2500)≤g) (gu : g≤(1869/2500)) (jl : (1719/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box51 (31/100) (17/50) (1719/5000) (3/8) (489/500) (2389/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box51] <;> exact gl)
    (by norm_num [box51] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price51⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass370) (by norm_num [box51]) (by norm_num [box51]) (by norm_num)

theorem leaf52 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (1869/2500)≤g) (gu : g≤(393/500)) (jl : (1719/5000)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box52 (7/25) (17/50) (1719/5000) (3/8) (977/1000) (4593/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box52] <;> exact gl)
    (by norm_num [box52] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price52⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass375) (by norm_num [box52]) (by norm_num [box52]) (by norm_num)

theorem leaf53 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(59/200)) (gl : (1773/2500)≤g) (gu : g≤(1821/2500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box53 (7/25) (59/200) (3/8) (4063/10000) (491/500) (9781/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box53] <;> exact gl)
    (by norm_num [box53] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf54 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(1419/5000)) (gl : (1821/2500)≤g) (gu : g≤(1869/2500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box54 (7/25) (1419/5000) (3/8) (4063/10000) (983/1000) (1987/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box54] <;> exact gl)
    (by norm_num [box54] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price54⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass380) (by norm_num [box54]) (by norm_num [box54]) (by norm_num)

theorem leaf55 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (1419/5000)≤a) (au : a≤(23/80)) (gl : (1821/2500)≤g) (gu : g≤(1869/2500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box55 (1419/5000) (23/80) (3/8) (4063/10000) (491/500) (4969/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box55] <;> exact gl)
    (by norm_num [box55] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf56 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(59/200)) (gl : (1821/2500)≤g) (gu : g≤(1869/2500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box56 (23/80) (59/200) (3/8) (4063/10000) (491/500) (2471/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box56] <;> exact gl)
    (by norm_num [box56] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

end Borcea.ScaledDrift.InnerModerate
