import Borcea.EndpointInnerModerateCoverTools
import Borcea.EndpointInnerModerateBank3
import Borcea.EndpointGaussianCubicMass2
import Borcea.EndpointInnerModerateGaussian4
import Borcea.EndpointInnerModerateGaussian5

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem leaf85 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (1969/5000)≤j) (ju : j≤(3969/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box85 (113/400) (57/200) (1969/5000) (3969/10000) (981/1000) (9949/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box85] <;> exact gl)
    (by norm_num [box85] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price85⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box85]) (by norm_num [box85]) (by norm_num)

theorem leaf86 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(23/80)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (1969/5000)≤j) (ju : j≤(3969/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box86 (57/200) (23/80) (1969/5000) (3969/10000) (981/1000) (9951/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box86] <;> exact gl)
    (by norm_num [box86] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price86⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box86]) (by norm_num [box86]) (by norm_num)

theorem leaf87 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(29/100)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (1969/5000)≤j) (ju : j≤(3969/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box87 (23/80) (29/100) (1969/5000) (3969/10000) (981/1000) (9951/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box87] <;> exact gl)
    (by norm_num [box87] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf88 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (393/500)≤g) (gu : g≤(1989/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box88 (7/25) (113/400) (3969/10000) (2/5) (491/500) (9953/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box88] <;> exact gl)
    (by norm_num [box88] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price88⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box88]) (by norm_num [box88]) (by norm_num)

theorem leaf89 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (393/500)≤g) (gu : g≤(1989/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box89 (113/400) (57/200) (3969/10000) (2/5) (491/500) (9953/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box89] <;> exact gl)
    (by norm_num [box89] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf90 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(29/100)) (gl : (393/500)≤g) (gu : g≤(1989/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box90 (57/200) (29/100) (3969/10000) (2/5) (981/1000) (4959/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box90] <;> exact gl)
    (by norm_num [box90] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf91 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (1989/2500)≤g) (gu : g≤(2001/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box91 (7/25) (113/400) (3969/10000) (2/5) (491/500) (9951/10000) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box91] <;> exact gl)
    (by norm_num [box91] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price91⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE4) (by norm_num [box91]) (by norm_num [box91]) (by norm_num)

theorem leaf92 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (2001/2500)≤g) (gu : g≤(2013/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box92 (7/25) (113/400) (3969/10000) (2/5) (491/500) (199/200) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box92] <;> exact gl)
    (by norm_num [box92] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price92⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE4) (by norm_num [box92]) (by norm_num [box92]) (by norm_num)

theorem leaf93 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (1989/2500)≤g) (gu : g≤(2013/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box93 (113/400) (57/200) (3969/10000) (2/5) (981/1000) (9951/10000) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box93] <;> exact gl)
    (by norm_num [box93] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price93⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE4) (by norm_num [box93]) (by norm_num [box93]) (by norm_num)

theorem leaf94 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(23/80)) (gl : (1989/2500)≤g) (gu : g≤(2013/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box94 (57/200) (23/80) (3969/10000) (2/5) (981/1000) (622/625) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box94] <;> exact gl)
    (by norm_num [box94] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf95 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(29/100)) (gl : (1989/2500)≤g) (gu : g≤(2013/2500)) (jl : (3969/10000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box95 (23/80) (29/100) (3969/10000) (2/5) (981/1000) (9953/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box95] <;> exact gl)
    (by norm_num [box95] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf96 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(59/200)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (1969/5000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box96 (29/100) (59/200) (1969/5000) (2/5) (981/1000) (1983/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box96] <;> exact gl)
    (by norm_num [box96] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf97 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(3/10)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (1969/5000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box97 (59/200) (3/10) (1969/5000) (2/5) (49/50) (9917/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box97] <;> exact gl)
    (by norm_num [box97] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf98 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(29/100)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (1969/5000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box98 (7/25) (29/100) (1969/5000) (2/5) (981/1000) (9837/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box98] <;> exact gl)
    (by norm_num [box98] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price98⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass400) (by norm_num [box98]) (by norm_num [box98]) (by norm_num)

theorem leaf99 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (1969/5000)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box99 (29/100) (3/10) (1969/5000) (2/5) (49/50) (4919/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box99] <;> exact gl)
    (by norm_num [box99] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price99⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass400) (by norm_num [box99]) (by norm_num [box99]) (by norm_num)

theorem leaf100 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(31/100)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (31/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box100 (3/10) (31/100) (31/80) (2/5) (979/1000) (4919/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box100] <;> exact gl)
    (by norm_num [box100] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price100⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box100]) (by norm_num [box100]) (by norm_num)

theorem leaf101 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (31/100)≤a) (au : a≤(17/50)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (31/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box101 (31/100) (17/50) (31/80) (2/5) (122/125) (2389/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box101] <;> exact gl)
    (by norm_num [box101] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price101⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box101]) (by norm_num [box101]) (by norm_num)

theorem leaf102 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(17/50)) (gl : (2061/2500)≤g) (gu : g≤(2157/2500)) (jl : (31/80)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box102 (7/25) (17/50) (31/80) (2/5) (39/40) (4591/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box102] <;> exact gl)
    (by norm_num [box102] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price102⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass400) (by norm_num [box102]) (by norm_num [box102]) (by norm_num)

theorem leaf103 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (17/50)≤a) (au : a≤(2/5)) (gl : (393/500)≤g) (gu : g≤(2157/2500)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box103 (17/50) (2/5) (3/8) (2/5) (121/125) (1827/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box103] <;> exact gl)
    (by norm_num [box103] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price103⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE3) (by norm_num [box103]) (by norm_num [box103]) (by norm_num)

theorem leaf104 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (2157/2500)≤g) (gu : g≤(1879/2000)) (jl : (3/8)≤j) (ju : j≤(2/5)) : Found a X g j := by
  apply found_of_leaf s joint sch box104 (7/25) (2/5) (3/8) (2/5) (193/200) (4261/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box104] <;> exact gl)
    (by norm_num [box104] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price104⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass400) (by norm_num [box104]) (by norm_num [box104]) (by norm_num)

theorem leaf105 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(57/200)) (gl : (393/500)≤g) (gu : g≤(1989/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box105 (7/25) (57/200) (2/5) (503/1250) (491/500) (9917/10000) (659/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box105] <;> exact gl)
    (by norm_num [box105] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf106 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (1989/2500)≤g) (gu : g≤(2001/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box106 (7/25) (113/400) (2/5) (503/1250) (491/500) (9953/10000) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box106] <;> exact gl)
    (by norm_num [box106] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf107 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2813/10000)) (gl : (2001/2500)≤g) (gu : g≤(2013/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box107 (7/25) (2813/10000) (2/5) (503/1250) (491/500) (9969/10000) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box107] <;> exact gl)
    (by norm_num [box107] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price107⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE4) (by norm_num [box107]) (by norm_num [box107]) (by norm_num)

theorem leaf108 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (2813/10000)≤a) (au : a≤(113/400)) (gl : (2001/2500)≤g) (gu : g≤(2013/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box108 (2813/10000) (113/400) (2/5) (503/1250) (491/500) (9971/10000) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box108] <;> exact gl)
    (by norm_num [box108] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf109 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (1989/2500)≤g) (gu : g≤(2013/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box109 (113/400) (57/200) (2/5) (503/1250) (981/1000) (9953/10000) (849/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box109] <;> exact gl)
    (by norm_num [box109] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf110 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(29/100)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box110 (57/200) (29/100) (2/5) (503/1250) (981/1000) (2479/2500) (667/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box110] <;> exact gl)
    (by norm_num [box110] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf111 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (2013/2500)≤g) (gu : g≤(2037/2500)) (jl : (2/5)≤j) (ju : j≤(2003/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box111 (7/25) (113/400) (2/5) (2003/5000) (981/1000) (9949/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box111] <;> exact gl)
    (by norm_num [box111] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price111⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE5) (by norm_num [box111]) (by norm_num [box111]) (by norm_num)

theorem leaf112 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (2037/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(2003/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box112 (7/25) (113/400) (2/5) (2003/5000) (981/1000) (9947/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box112] <;> exact gl)
    (by norm_num [box112] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price112⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE5) (by norm_num [box112]) (by norm_num [box112]) (by norm_num)

end Borcea.ScaledDrift.InnerModerate
