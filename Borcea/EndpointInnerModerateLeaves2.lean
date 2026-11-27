import Borcea.EndpointInnerModerateCoverTools
import Borcea.EndpointInnerModerateBank2
import Borcea.EndpointInnerModerateGaussian0
import Borcea.EndpointInnerModerateGaussian1
import Borcea.EndpointGaussianCubicMass2
import Borcea.EndpointInnerModerateGaussian4

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem leaf57 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(31/100)) (gl : (1773/2500)≤g) (gu : g≤(1869/2500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box57 (59/200) (31/100) (3/8) (4063/10000) (981/1000) (4889/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box57] <;> exact gl)
    (by norm_num [box57] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf58 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (1869/2500)≤g) (gu : g≤(1917/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box58 (7/25) (113/400) (3/8) (2/5) (491/500) (9949/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box58] <;> exact gl)
    (by norm_num [box58] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price58⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass385) (by norm_num [box58]) (by norm_num [box58]) (by norm_num)

theorem leaf59 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (1869/2500)≤g) (gu : g≤(1917/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box59 (113/400) (57/200) (3/8) (2/5) (491/500) (199/200) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box59] <;> exact gl)
    (by norm_num [box59] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price59⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass385) (by norm_num [box59]) (by norm_num [box59]) (by norm_num)

theorem leaf60 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(29/100)) (gl : (1869/2500)≤g) (gu : g≤(1917/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box60 (57/200) (29/100) (3/8) (2/5) (491/500) (1983/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box60] <;> exact gl)
    (by norm_num [box60] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price60⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass385) (by norm_num [box60]) (by norm_num [box60]) (by norm_num)

theorem leaf61 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (1917/2500)≤g) (gu : g≤(1941/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box61 (7/25) (113/400) (3/8) (2/5) (491/500) (2487/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box61] <;> exact gl)
    (by norm_num [box61] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price61⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass390) (by norm_num [box61]) (by norm_num [box61]) (by norm_num)

theorem leaf62 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (1917/2500)≤g) (gu : g≤(1941/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box62 (113/400) (57/200) (3/8) (2/5) (491/500) (2487/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box62] <;> exact gl)
    (by norm_num [box62] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price62⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass390) (by norm_num [box62]) (by norm_num [box62]) (by norm_num)

theorem leaf63 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(57/200)) (gl : (1941/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(31/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box63 (7/25) (57/200) (3/8) (31/80) (491/500) (9909/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box63] <;> exact gl)
    (by norm_num [box63] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price63⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass390) (by norm_num [box63]) (by norm_num [box63]) (by norm_num)

theorem leaf64 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (1941/2500)≤g) (gu : g≤(393/500)) (jl : (31/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box64 (7/25) (113/400) (31/80) (2/5) (491/500) (9951/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box64] <;> exact gl)
    (by norm_num [box64] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price64⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE1) (by norm_num [box64]) (by norm_num [box64]) (by norm_num)

theorem leaf65 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (1941/2500)≤g) (gu : g≤(393/500)) (jl : (31/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box65 (113/400) (57/200) (31/80) (2/5) (491/500) (9951/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box65] <;> exact gl)
    (by norm_num [box65] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price65⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE1) (by norm_num [box65]) (by norm_num [box65]) (by norm_num)

theorem leaf66 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(29/100)) (gl : (1917/2500)≤g) (gu : g≤(1941/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box66 (57/200) (29/100) (3/8) (2/5) (491/500) (1239/1250) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box66] <;> exact gl)
    (by norm_num [box66] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price66⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass390) (by norm_num [box66]) (by norm_num [box66]) (by norm_num)

theorem leaf67 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(29/100)) (gl : (1941/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box67 (57/200) (29/100) (3/8) (2/5) (981/1000) (991/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box67] <;> exact gl)
    (by norm_num [box67] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price67⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE1) (by norm_num [box67]) (by norm_num [box67]) (by norm_num)

theorem leaf68 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(29/100)) (gl : (1869/2500)≤g) (gu : g≤(393/500)) (jl : (2/5)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box68 (7/25) (29/100) (2/5) (4063/10000) (981/1000) (1231/1250) (279/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box68] <;> exact gl)
    (by norm_num [box68] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf69 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (1869/2500)≤g) (gu : g≤(1917/2500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box69 (29/100) (3/10) (3/8) (4063/10000) (981/1000) (2461/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box69] <;> exact gl)
    (by norm_num [box69] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price69⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass380) (by norm_num [box69]) (by norm_num [box69]) (by norm_num)

theorem leaf70 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(59/200)) (gl : (1917/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(3907/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box70 (29/100) (59/200) (3/8) (3907/10000) (981/1000) (1239/1250) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box70] <;> exact gl)
    (by norm_num [box70] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price70⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass390) (by norm_num [box70]) (by norm_num [box70]) (by norm_num)

theorem leaf71 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(3/10)) (gl : (1917/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(3907/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box71 (59/200) (3/10) (3/8) (3907/10000) (981/1000) (9913/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box71] <;> exact gl)
    (by norm_num [box71] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price71⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass385) (by norm_num [box71]) (by norm_num [box71]) (by norm_num)

theorem leaf72 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (1917/2500)≤g) (gu : g≤(393/500)) (jl : (3907/10000)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box72 (29/100) (3/10) (3907/10000) (4063/10000) (981/1000) (4923/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box72] <;> exact gl)
    (by norm_num [box72] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf73 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(31/100)) (gl : (1869/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box73 (3/10) (31/100) (3/8) (4063/10000) (49/50) (9841/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box73] <;> exact gl)
    (by norm_num [box73] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price73⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass380) (by norm_num [box73]) (by norm_num [box73]) (by norm_num)

theorem leaf74 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(31/100)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (4063/10000)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box74 (7/25) (31/100) (4063/10000) (7/16) (49/50) (4789/5000) (153/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box74] <;> exact gl)
    (by norm_num [box74] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf75 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (31/100)≤a) (au : a≤(13/40)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box75 (31/100) (13/40) (3/8) (7/16) (489/500) (977/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box75] <;> exact gl)
    (by norm_num [box75] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf76 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (13/40)≤a) (au : a≤(17/50)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (3/8)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box76 (13/40) (17/50) (3/8) (7/16) (977/1000) (2443/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box76] <;> exact gl)
    (by norm_num [box76] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf77 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (7/16)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box77 (7/25) (17/50) (7/16) (1/2) (977/1000) (1843/2000) (51/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box77] <;> exact gl)
    (by norm_num [box77] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf78 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (17/50)≤a) (au : a≤(2/5)) (gl : (1773/2500)≤g) (gu : g≤(393/500)) (jl : (1/4)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box78 (17/50) (2/5) (1/4) (1/2) (971/1000) (9099/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box78] <;> exact gl)
    (by norm_num [box78] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price78⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass375) (by norm_num [box78]) (by norm_num [box78]) (by norm_num)

theorem leaf79 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (393/500)≤g) (gu : g≤(7/5)) (jl : (23/100)≤j) (ju : j≤(1/4)) : Found a X g j := by
  apply found_of_leaf s joint sch box79 (7/25) (2/5) (23/100) (1/4) (19/20) (1049/1250) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box79] <;> exact gl)
    (by norm_num [box79] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inr (Or.inl price79)

theorem leaf80 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (393/500)≤g) (gu : g≤(7/5)) (jl : (1/4)≤j) (ju : j≤(3/8)) : Found a X g j := by
  apply found_of_leaf s joint sch box80 (7/25) (2/5) (1/4) (3/8) (19/20) (8397/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box80] <;> exact gl)
    (by norm_num [box80] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price80⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass375) (by norm_num [box80]) (by norm_num [box80]) (by norm_num)

theorem leaf81 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (393/500)≤g) (gu : g≤(2157/2500)) (jl : (3/8)≤j) (ju : j≤(31/80)) : Found a X g j := by
  apply found_of_leaf s joint sch box81 (7/25) (17/50) (3/8) (31/80) (39/40) (9179/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box81] <;> exact gl)
    (by norm_num [box81] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price81⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass390) (by norm_num [box81]) (by norm_num [box81]) (by norm_num)

theorem leaf82 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(29/100)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (31/80)≤j) (ju : j≤(1969/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box82 (7/25) (29/100) (31/80) (1969/5000) (981/1000) (4917/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box82] <;> exact gl)
    (by norm_num [box82] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price82⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass395) (by norm_num [box82]) (by norm_num [box82]) (by norm_num)

theorem leaf83 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (31/80)≤j) (ju : j≤(1969/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box83 (29/100) (3/10) (31/80) (1969/5000) (49/50) (2459/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box83] <;> exact gl)
    (by norm_num [box83] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price83⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass395) (by norm_num [box83]) (by norm_num [box83]) (by norm_num)

theorem leaf84 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (1969/5000)≤j) (ju : j≤(3969/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box84 (7/25) (113/400) (1969/5000) (3969/10000) (491/500) (9949/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box84] <;> exact gl)
    (by norm_num [box84] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price84⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box84]) (by norm_num [box84]) (by norm_num)

end Borcea.ScaledDrift.InnerModerate
