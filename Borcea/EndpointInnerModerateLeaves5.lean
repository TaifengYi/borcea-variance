import Borcea.EndpointInnerModerateCoverTools
import Borcea.EndpointInnerModerateBank5
import Borcea.EndpointInnerModerateGaussian3

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem leaf141 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (5/16)≤a) (au : a≤(797/2500)) (gl : (2157/2500)≤g) (gu : g≤(2253/2500)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box141 (5/16) (797/2500) (2047/5000) (1047/2500) (122/125) (9887/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box141] <;> exact gl)
    (by norm_num [box141] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf142 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (797/2500)≤a) (au : a≤(13/40)) (gl : (2157/2500)≤g) (gu : g≤(2253/2500)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box142 (797/2500) (13/40) (2047/5000) (1047/2500) (39/40) (989/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box142] <;> exact gl)
    (by norm_num [box142] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf143 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (13/40)≤a) (au : a≤(27/80)) (gl : (2157/2500)≤g) (gu : g≤(2253/2500)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box143 (13/40) (27/80) (2047/5000) (1047/2500) (487/500) (2449/2500) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box143] <;> exact gl)
    (by norm_num [box143] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf144 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (27/80)≤a) (au : a≤(7/20)) (gl : (2157/2500)≤g) (gu : g≤(2253/2500)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box144 (27/80) (7/20) (2047/5000) (1047/2500) (973/1000) (9799/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box144] <;> exact gl)
    (by norm_num [box144] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf145 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(7/20)) (gl : (2253/2500)≤g) (gu : g≤(1879/2000)) (jl : (2047/5000)≤j) (ju : j≤(1047/2500)) : Found a X g j := by
  apply found_of_leaf s joint sch box145 (3/10) (7/20) (2047/5000) (1047/2500) (971/1000) (9281/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box145] <;> exact gl)
    (by norm_num [box145] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price145⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass420) (by norm_num [box145]) (by norm_num [box145]) (by norm_num)

theorem leaf146 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(7/20)) (gl : (393/500)≤g) (gu : g≤(1879/2000)) (jl : (1047/2500)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box146 (3/10) (7/20) (1047/2500) (7/16) (971/1000) (2321/2500) (489/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box146] <;> exact gl)
    (by norm_num [box146] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf147 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/20)≤a) (au : a≤(2/5)) (gl : (393/500)≤g) (gu : g≤(2157/2500)) (jl : (2/5)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box147 (7/20) (2/5) (2/5) (7/16) (121/125) (927/1000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box147] <;> exact gl)
    (by norm_num [box147] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf148 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/20)≤a) (au : a≤(2/5)) (gl : (2157/2500)≤g) (gu : g≤(2253/2500)) (jl : (2/5)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box148 (7/20) (2/5) (2/5) (7/16) (967/1000) (9259/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box148] <;> exact gl)
    (by norm_num [box148] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf149 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/20)≤a) (au : a≤(2/5)) (gl : (2253/2500)≤g) (gu : g≤(1879/2000)) (jl : (2/5)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box149 (7/20) (2/5) (2/5) (7/16) (193/200) (578/625) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box149] <;> exact gl)
    (by norm_num [box149] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price149⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass420) (by norm_num [box149]) (by norm_num [box149]) (by norm_num)

theorem leaf150 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(3/10)) (gl : (1879/2000)≤g) (gu : g≤(1093/1000)) (jl : (3/8)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box150 (7/25) (3/10) (3/8) (7/16) (973/1000) (9631/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box150] <;> exact gl)
    (by norm_num [box150] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price150⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass410) (by norm_num [box150]) (by norm_num [box150]) (by norm_num)

theorem leaf151 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(2/5)) (gl : (1879/2000)≤g) (gu : g≤(1093/1000)) (jl : (3/8)≤j) (ju : j≤(4063/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box151 (3/10) (2/5) (3/8) (4063/10000) (24/25) (1083/1250) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box151] <;> exact gl)
    (by norm_num [box151] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price151⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass410) (by norm_num [box151]) (by norm_num [box151]) (by norm_num)

theorem leaf152 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(2/5)) (gl : (1879/2000)≤g) (gu : g≤(1093/1000)) (jl : (4063/10000)≤j) (ju : j≤(4219/10000)) : Found a X g j := by
  apply found_of_leaf s joint sch box152 (3/10) (2/5) (4063/10000) (4219/10000) (24/25) (8673/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box152] <;> exact gl)
    (by norm_num [box152] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price152⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass425) (by norm_num [box152]) (by norm_num [box152]) (by norm_num)

theorem leaf153 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (3/10)≤a) (au : a≤(2/5)) (gl : (1879/2000)≤g) (gu : g≤(1093/1000)) (jl : (4219/10000)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box153 (3/10) (2/5) (4219/10000) (7/16) (24/25) (4339/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box153] <;> exact gl)
    (by norm_num [box153] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price153⟩)
  exact mass_of_normalized (cell := GaussianCubic.Bernstein.mass430) (by norm_num [box153]) (by norm_num [box153]) (by norm_num)

theorem leaf154 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (1093/1000)≤g) (gu : g≤(7/5)) (jl : (3/8)≤j) (ju : j≤(7/16)) : Found a X g j := by
  apply found_of_leaf s joint sch box154 (7/25) (2/5) (3/8) (7/16) (19/20) (337/400) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box154] <;> exact gl)
    (by norm_num [box154] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine Or.inr (Or.inr ⟨by decide +kernel, ?_, price154⟩)
  exact mass_of_sector (v:=(8777/10000)) (d:=(2211/10000)) (b:=(3633/2500)) (T:=(24717/5000)) (by decide +kernel)

theorem leaf155 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (393/500)≤g) (gu : g≤(7/5)) (jl : (7/16)≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box155 (7/25) (2/5) (7/16) (1/2) (19/20) (211/250) (339/1000)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box155] <;> exact gl)
    (by norm_num [box155] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf156 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (7/5)≤g) (gu : g≤2) (jl : 0≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box156 (7/25) (2/5) 0 (1/2) (931/1000) (8223/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box156] <;> exact gl)
    (by norm_num [box156] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inr (Or.inl price156)

theorem leaf157 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : 2≤g) (gu : g≤(1243/500)) (jl : 0≤j) (ju : j≤(1/2)) : Found a X g j := by
  apply found_of_leaf s joint sch box157 (7/25) (2/5) 0 (1/2) (229/250) (8131/10000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box157] <;> exact gl)
    (by norm_num [box157] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inr (Or.inl price157)

theorem leaf158 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (43/250)≤g) (gu : g≤(1243/500)) (jl : (1/2)≤j) (ju : j≤1) : Found a X g j := by
  apply found_of_leaf s joint sch box158 (7/25) (2/5) (1/2) 1 (229/250) (4117/5000) 0
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box158] <;> exact gl)
    (by norm_num [box158] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inl (by decide +kernel)

theorem leaf159 {a X g j : ℝ} (s : Stats 299 a X g j) (joint : JointFloor a X g j) (sch : InnerSchurStats a X g j)
    (al : (7/25)≤a) (au : a≤(2/5)) (gl : (1243/500)≤g) (gu : g≤(24/5)) (jl : 0≤j) (ju : j≤1) : Found a X g j := by
  apply found_of_leaf s joint sch box159 (7/25) (2/5) 0 1 (171/200) (3861/5000) (17/20)
    (by norm_num <;> exact al) (by norm_num <;> exact au) (by norm_num [box159] <;> exact gl)
    (by norm_num [box159] <;> exact gu) (by norm_num <;> exact jl) (by norm_num <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact Or.inr (Or.inl price159)

end Borcea.ScaledDrift.InnerModerate
