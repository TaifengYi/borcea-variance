import Borcea.EndpointInnerModerateCoverTools
import Borcea.EndpointInnerModerateBank4
import Borcea.EndpointGaussianCubicMass2
import Borcea.EndpointInnerModerateGaussian3
import Borcea.EndpointInnerModerateGaussian5

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem leaf113 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(113/400)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (2003/5000)≤j) (ju : j≤(1003/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box113 (7/25) (113/400) (2003/5000) (1003/2500) (981/1000) (9947/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box113] <;> exact gl)
    (by norm_num [box113] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf114 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (113/400)≤a) (au : a≤(57/200)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(1003/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box114 (113/400) (57/200) (2/5) (1003/2500) (981/1000) (2487/2500) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box114] <;> exact gl)
    (by norm_num [box114] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price114⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE5) (by norm_num [box114]) (by norm_num [box114]) (by norm_num)

theorem leaf115 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(57/200)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (1003/2500)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box115 (7/25) (57/200) (1003/2500) (503/1250) (981/1000) (9911/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box115] <;> exact gl)
    (by norm_num [box115] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf116 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(23/80)) (gl : (2013/2500)≤g) (gu : g≤(2037/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box116 (57/200) (23/80) (2/5) (503/1250) (981/1000) (9951/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box116] <;> exact gl)
    (by norm_num [box116] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price116⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE5) (by norm_num [box116]) (by norm_num [box116]) (by norm_num)

theorem leaf117 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (57/200)≤a) (au : a≤(23/80)) (gl : (2037/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box117 (57/200) (23/80) (2/5) (503/1250) (981/1000) (9949/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box117] <;> exact gl)
    (by norm_num [box117] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price117⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE5) (by norm_num [box117]) (by norm_num [box117]) (by norm_num)

theorem leaf118 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(29/100)) (gl : (2013/2500)≤g) (gu : g≤(2037/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box118 (23/80) (29/100) (2/5) (503/1250) (981/1000) (622/625) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box118] <;> exact gl)
    (by norm_num [box118] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf119 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (23/80)≤a) (au : a≤(29/100)) (gl : (2037/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(503/1250)) : Found a X g j := by
  apply found_of_leaf s joint sch box119 (23/80) (29/100) (2/5) (503/1250) (981/1000) (9949/10000) (21/25)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box119] <;> exact gl)
    (by norm_num [box119] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price119⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE6) (by norm_num [box119]) (by norm_num [box119]) (by norm_num)

theorem leaf120 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(29/100)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (503/1250)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box120 (7/25) (29/100) (503/1250) (4047/10000) (981/1000) (123/125) (319/500)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box120] <;> exact gl)
    (by norm_num [box120] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf121 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(3/10)) (gl : (393/500)≤g) (gu : g≤(2013/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box121 (29/100) (3/10) (2/5) (4047/10000) (49/50) (4923/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box121] <;> exact gl)
    (by norm_num [box121] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf122 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(117/400)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box122 (29/100) (117/400) (2/5) (4047/10000) (49/50) (9951/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box122] <;> exact gl)
    (by norm_num [box122] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf123 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (117/400)≤a) (au : a≤(59/200)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box123 (117/400) (59/200) (2/5) (4047/10000) (49/50) (622/625) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box123] <;> exact gl)
    (by norm_num [box123] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf124 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(3/10)) (gl : (2013/2500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box124 (59/200) (3/10) (2/5) (4047/10000) (49/50) (1983/2000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box124] <;> exact gl)
    (by norm_num [box124] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf125 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(29/100)) (gl : (2061/2500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box125 (7/25) (29/100) (2/5) (4047/10000) (49/50) (983/1000) (21/25)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box125] <;> exact gl)
    (by norm_num [box125] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price125⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE6) (by norm_num [box125]) (by norm_num [box125]) (by norm_num)

theorem leaf126 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (29/100)≤a) (au : a≤(59/200)) (gl : (2061/2500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box126 (29/100) (59/200) (2/5) (4047/10000) (979/1000) (1981/2000) (21/25)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box126] <;> exact gl)
    (by norm_num [box126] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price126⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE6) (by norm_num [box126]) (by norm_num [box126]) (by norm_num)

theorem leaf127 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(3/10)) (gl : (2061/2500)≤g) (gu : g≤(417/500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box127 (59/200) (3/10) (2/5) (4047/10000) (979/1000) (9913/10000) (211/250)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box127] <;> exact gl)
    (by norm_num [box127] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price127⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE5) (by norm_num [box127]) (by norm_num [box127]) (by norm_num)

theorem leaf128 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(3/10)) (gl : (417/500)≤g) (gu : g≤(2109/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box128 (59/200) (3/10) (2/5) (4047/10000) (979/1000) (9911/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box128] <;> exact gl)
    (by norm_num [box128] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price128⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass405) (by norm_num [box128]) (by norm_num [box128]) (by norm_num)

theorem leaf129 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (59/200)≤a) (au : a≤(3/10)) (gl : (2109/2500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box129 (59/200) (3/10) (2/5) (4047/10000) (979/1000) (4953/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box129] <;> exact gl)
    (by norm_num [box129] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price129⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass405) (by norm_num [box129]) (by norm_num [box129]) (by norm_num)

theorem leaf130 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (2157/2500)≤g) (gu : g≤(1879/2000)) (jl : (2/5)≤j) (ju : j≤(4047/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box130 (7/25) (3/10) (2/5) (4047/10000) (977/1000) (387/400) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box130] <;> exact gl)
    (by norm_num [box130] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price130⟩)
  exact mass_of_normalized (cell := GaussianCubic.mass405) (by norm_num [box130]) (by norm_num [box130]) (by norm_num)

theorem leaf131 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (393/500)≤g) (gu : g≤(1879/2000)) (jl : (4047/10000)≤j) (ju : j≤(2047/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box131 (7/25) (3/10) (4047/10000) (2047/5000) (977/1000) (9677/10000) (123/200)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box131] <;> exact gl)
    (by norm_num [box131] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf132 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (393/500)≤g) (gu : g≤(1879/2000)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box132 (7/25) (3/10) (2047/5000) (1047/2500) (977/1000) (4839/5000) (31/50)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box132] <;> exact gl)
    (by norm_num [box132] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf133 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (393/500)≤g) (gu : g≤(1879/2000)) (jl : (1047/2500)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box133 (7/25) (3/10) (1047/2500) (7/16) (977/1000) (4841/5000) (627/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box133] <;> exact gl)
    (by norm_num [box133] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf134 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(5/16)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box134 (3/10) (5/16) (2/5) (1047/2500) (489/500) (9807/10000) (84/125)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box134] <;> exact gl)
    (by norm_num [box134] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf135 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (5/16)≤a) (au : a≤(13/40)) (gl : (393/500)≤g) (gu : g≤(2061/2500)) (jl : (2/5)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box135 (5/16) (13/40) (2/5) (1047/2500) (977/1000) (981/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box135] <;> exact gl)
    (by norm_num [box135] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf136 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(5/16)) (gl : (2061/2500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box136 (3/10) (5/16) (2/5) (1047/2500) (489/500) (9797/10000) (167/200)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box136] <;> exact gl)
    (by norm_num [box136] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price136⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE9) (by norm_num [box136]) (by norm_num [box136]) (by norm_num)

theorem leaf137 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (5/16)≤a) (au : a≤(13/40)) (gl : (2061/2500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box137 (5/16) (13/40) (2/5) (1047/2500) (122/125) (9799/10000) (21/25)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box137] <;> exact gl)
    (by norm_num [box137] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price137⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.massE6) (by norm_num [box137]) (by norm_num [box137]) (by norm_num)

theorem leaf138 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (13/40)≤a) (au : a≤(7/20)) (gl : (393/500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box138 (13/40) (7/20) (2/5) (1047/2500) (487/500) (9619/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box138] <;> exact gl)
    (by norm_num [box138] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf139 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(7/20)) (gl : (2157/2500)≤g) (gu : g≤(1879/2000)) (jl : (2/5)≤j) (ju : j≤(2047/5000)) : Found a X g j := by
  apply found_of_leaf s joint sch box139 (3/10) (7/20) (2/5) (2047/5000) (971/1000) (9277/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box139] <;> exact gl)
    (by norm_num [box139] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price139⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass410) (by norm_num [box139]) (by norm_num [box139]) (by norm_num)

theorem leaf140 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(5/16)) (gl : (2157/2500)≤g) (gu : g≤(2253/2500)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box140 (3/10) (5/16) (2047/5000) (1047/2500) (977/1000) (9793/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box140] <;> exact gl)
    (by norm_num [box140] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

end Borcea.ScaledDrift.InnerModerate
