import Borcea.EndpointInterior300Data1
import Borcea.EndpointInterior300Data2
import Borcea.EndpointInterior300Data3
import Borcea.EndpointInterior300Data4
import Borcea.EndpointInterior300Data5
import Borcea.EndpointInterior300Data6
import Borcea.EndpointInterior300Physical

namespace Borcea.ScaledDrift.Interior300
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def CellResult (a X g j : ℝ) : Prop := ∃ (b : Box) (j₀ A Z v d B T : ℚ), 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ 0<(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ (j₀:ℝ)≤j ∧ j≤(b.imag:ℝ) ∧
      a≤(A:ℝ) ∧ (Direct b ∨ (b.imag<1/2 ∧ GaussOK b.lo b.imag Z v d B T ∧ Adjoint b j₀ A Z))

private theorem ofCell {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (l A j₀ j₁ c t Z v d B T : ℚ) (b : Box)
    (al' : (l:ℝ)≤a) (au' : a≤(A:ℝ)) (gl' : (b.lo:ℝ)≤g) (gu' : g≤(b.hi:ℝ))
    (jl' : (j₀:ℝ)≤j) (ju' : j≤(j₁:ℝ))
    (num : 0≤j₀ ∧ 0<b.root ∧ 0<b.lo ∧ b.hi≤53/10)
    (rt : RootOK 299 l A b.hi j₀ b.root c ∨ VariableOK 299 l A b.hi b.root ∨ jointOK l A b.hi j₀ t b.root)
    (im : ImagOK l A j₁ b)
    (test : b.imag<j₀ ∨ Direct b ∨ (b.imag<1/2 ∧ GaussOK b.lo b.imag Z v d B T ∧ Adjoint b j₀ A Z)) : CellResult a X g j := by
  have bound : (b.root:ℝ)≤X := by
    rcases rt with e|e|e
    · exact root_from_stats s (n:=299) rfl (by norm_num) al' au' gu' jl' (by exact_mod_cast num.1) (by exact_mod_cast num.2.1) e
    · exact variable_root s var (n:=299) rfl al' au' gu' e
    · exact jointOK_sound e joint al' au' gu' jl'
  have ij := imag_from_stats s b al' au' gu' ju' bound im
  rcases test with bad|good
  · have bad' : (b.imag:ℝ)<j₀ := by exact_mod_cast bad
    exact False.elim ((not_lt_of_ge (jl'.trans ij)) bad')
  exact ⟨b,j₀,A,Z,v,d,B,T,by exact_mod_cast num.2.1,bound,by exact_mod_cast num.2.2.1,gl',gu',
    by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr num.2.2.2,jl',ij,au',good⟩

private theorem cell1 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(7/10)) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (2/5) (7/10) 0 (23/100) (953/1000) (6953/10000) (17/20) (2271/5000) (417/5000) (9831/10000) (20623/10000) box1
    (by norm_num [box1] <;> exact al) (by norm_num [box1] <;> exact au) (by norm_num [box1] <;> exact gl) (by norm_num [box1] <;> exact gu) (by norm_num [box1] <;> exact jl) (by norm_num [box1] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price1⟩))

private theorem cell2 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/10)≤a) (au : a≤1) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (7/10) 1 0 (23/100) (859/1000) (791/1250) (17/20) (39/100) (417/5000) (10299/10000) (20623/10000) box2
    (by norm_num [box2] <;> exact al) (by norm_num [box2] <;> exact au) (by norm_num [box2] <;> exact gl) (by norm_num [box2] <;> exact gu) (by norm_num [box2] <;> exact jl) (by norm_num [box2] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price2⟩))

private theorem cell3 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) 0 (23/100) (19/25) (779/1250) (17/20) (1873/5000) (417/5000) (10403/10000) (20623/10000) box3
    (by norm_num [box3] <;> exact al) (by norm_num [box3] <;> exact au) (by norm_num [box3] <;> exact gl) (by norm_num [box3] <;> exact gu) (by norm_num [box3] <;> exact jl) (by norm_num [box3] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price3⟩))

private theorem cell4 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(7/5)) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (6/5) (7/5) 0 (23/100) (667/1000) (5731/10000) (17/20) (3623/10000) (417/5000) (10483/10000) (20623/10000) box4
    (by norm_num [box4] <;> exact al) (by norm_num [box4] <;> exact au) (by norm_num [box4] <;> exact gl) (by norm_num [box4] <;> exact gu) (by norm_num [box4] <;> exact jl) (by norm_num [box4] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price4⟩))

private theorem cell5 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (2/5)≤g) (gu : g≤(629/1000)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) 0 (23/100) (483/500) (4241/5000) (17/20) (2733/5000) (417/5000) (2837/2500) (47961/10000) box5
    (by norm_num [box5] <;> exact al) (by norm_num [box5] <;> exact au) (by norm_num [box5] <;> exact gl) (by norm_num [box5] <;> exact gu) (by norm_num [box5] <;> exact jl) (by norm_num [box5] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price5⟩))

private theorem cell6 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(7/5)) (gl : (2/5)≤g) (gu : g≤(629/1000)) (jl : 0≤j) (ju : j≤(23/200)) : CellResult a X g j :=
  ofCell s var joint (1/2) (7/5) 0 (23/200) (647/1000) (4491/10000) (17/20) (721/2000) (417/5000) (6387/5000) (47961/10000) box6
    (by norm_num [box6] <;> exact al) (by norm_num [box6] <;> exact au) (by norm_num [box6] <;> exact gl) (by norm_num [box6] <;> exact gu) (by norm_num [box6] <;> exact jl) (by norm_num [box6] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price6⟩))

private theorem cell7 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤1) (gl : (2/5)≤g) (gu : g≤(629/1000)) (jl : (23/200)≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (1/2) 1 (23/200) (23/100) (413/500) (5733/10000) (17/20) (2733/5000) (417/5000) (2837/2500) (47961/10000) box7
    (by norm_num [box7] <;> exact al) (by norm_num [box7] <;> exact au) (by norm_num [box7] <;> exact gl) (by norm_num [box7] <;> exact gu) (by norm_num [box7] <;> exact jl) (by norm_num [box7] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price7⟩))

private theorem cell8 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (2/5)≤g) (gu : g≤(629/1000)) (jl : (23/200)≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (23/200) (23/100) (733/1000) (1249/2000) (17/20) (1/2) (417/5000) (2349/2000) (47961/10000) box8
    (by norm_num [box8] <;> exact al) (by norm_num [box8] <;> exact au) (by norm_num [box8] <;> exact gl) (by norm_num [box8] <;> exact gu) (by norm_num [box8] <;> exact jl) (by norm_num [box8] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price8⟩))

private theorem cell9 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(7/5)) (gl : (2/5)≤g) (gu : g≤(103/200)) (jl : (23/200)≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (6/5) (7/5) (23/200) (23/100) (657/1000) (5801/10000) (17/20) (4283/10000) (417/5000) (6153/5000) (47961/10000) box9
    (by norm_num [box9] <;> exact al) (by norm_num [box9] <;> exact au) (by norm_num [box9] <;> exact gl) (by norm_num [box9] <;> exact gu) (by norm_num [box9] <;> exact jl) (by norm_num [box9] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price9⟩))

private theorem cell10 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(7/5)) (gl : (103/200)≤g) (gu : g≤(629/1000)) (jl : (23/200)≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (6/5) (7/5) (23/200) (23/100) (647/1000) (1437/2500) (17/20) (4969/10000) (417/5000) (12921/10000) (247/40) box10
    (by norm_num [box10] <;> exact al) (by norm_num [box10] <;> exact au) (by norm_num [box10] <;> exact gl) (by norm_num [box10] <;> exact gu) (by norm_num [box10] <;> exact jl) (by norm_num [box10] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price10⟩))

private theorem cell11 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (629/1000)≤g) (gu : g≤(429/500)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) 0 (23/100) (477/500) (526/625) (17/20) (2733/5000) (417/5000) (6819/5000) (75419/10000) box11
    (by norm_num [box11] <;> exact al) (by norm_num [box11] <;> exact au) (by norm_num [box11] <;> exact gl) (by norm_num [box11] <;> exact gu) (by norm_num [box11] <;> exact jl) (by norm_num [box11] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price11⟩))

private theorem cell12 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(7/5)) (gl : (629/1000)≤g) (gu : g≤(429/500)) (jl : 0≤j) (ju : j≤(23/200)) : CellResult a X g j :=
  ofCell s var joint (1/2) (7/5) 0 (23/200) (629/1000) (89/200) (17/20) (721/2000) (417/5000) (1883/1250) (75419/10000) box12
    (by norm_num [box12] <;> exact al) (by norm_num [box12] <;> exact au) (by norm_num [box12] <;> exact gl) (by norm_num [box12] <;> exact gu) (by norm_num [box12] <;> exact jl) (by norm_num [box12] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price12⟩))

private theorem cell13 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(7/5)) (gl : (629/1000)≤g) (gu : g≤(93/125)) (jl : (23/200)≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (1/2) (7/5) (23/200) (23/100) (319/500) (4479/10000) (17/20) (2733/5000) (417/5000) (6819/5000) (75419/10000) box13
    (by norm_num [box13] <;> exact al) (by norm_num [box13] <;> exact au) (by norm_num [box13] <;> exact gl) (by norm_num [box13] <;> exact gu) (by norm_num [box13] <;> exact jl) (by norm_num [box13] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price13⟩))

private theorem cell14 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(7/5)) (gl : (93/125)≤g) (gu : g≤(429/500)) (jl : (23/200)≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (1/2) (7/5) (23/200) (23/100) (629/1000) (4459/10000) (17/20) (2733/5000) (417/5000) (3697/2500) (11151/1250) box14
    (by norm_num [box14] <;> exact al) (by norm_num [box14] <;> exact au) (by norm_num [box14] <;> exact gl) (by norm_num [box14] <;> exact gu) (by norm_num [box14] <;> exact jl) (by norm_num [box14] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price14⟩))

private theorem cell15 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(7/5)) (gl : (429/500)≤g) (gu : g≤(543/500)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (2/5) (7/5) 0 (23/100) (307/500) (2159/5000) (17/20) (2733/5000) (417/5000) (1991/1250) (102877/10000) box15
    (by norm_num [box15] <;> exact al) (by norm_num [box15] <;> exact au) (by norm_num [box15] <;> exact gl) (by norm_num [box15] <;> exact gu) (by norm_num [box15] <;> exact jl) (by norm_num [box15] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price15⟩))

private theorem cell16 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (977/1000) (867/1000) 0 0 0 0 0 box16
    (by norm_num [box16] <;> exact al) (by norm_num [box16] <;> exact au) (by norm_num [box16] <;> exact gl) (by norm_num [box16] <;> exact gu) (by norm_num [box16] <;> exact jl) (by norm_num [box16] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell17 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (2/5)≤g) (gu : g≤(103/200)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (971/1000) (4317/5000) 0 0 0 0 0 box17
    (by norm_num [box17] <;> exact al) (by norm_num [box17] <;> exact au) (by norm_num [box17] <;> exact gl) (by norm_num [box17] <;> exact gu) (by norm_num [box17] <;> exact jl) (by norm_num [box17] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell18 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (103/200)≤g) (gu : g≤(629/1000)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (483/500) (4299/5000) (17/20) (599/1000) (417/5000) (601/500) (247/40) box18
    (by norm_num [box18] <;> exact al) (by norm_num [box18] <;> exact au) (by norm_num [box18] <;> exact gl) (by norm_num [box18] <;> exact gu) (by norm_num [box18] <;> exact jl) (by norm_num [box18] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price18⟩))

private theorem cell19 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (629/1000)≤g) (gu : g≤(93/125)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (24/25) (8563/10000) (17/20) (6797/10000) (189/2000) (3089/2500) (832/125) box19
    (by norm_num [box19] <;> exact al) (by norm_num [box19] <;> exact au) (by norm_num [box19] <;> exact gl) (by norm_num [box19] <;> exact gu) (by norm_num [box19] <;> exact jl) (by norm_num [box19] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price19⟩))

private theorem cell20 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (93/125)≤g) (gu : g≤(429/500)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (477/500) (8529/10000) (203/250) (1523/2000) (1491/10000) (12597/10000) (49899/10000) box20
    (by norm_num [box20] <;> exact al) (by norm_num [box20] <;> exact au) (by norm_num [box20] <;> exact gl) (by norm_num [box20] <;> exact gu) (by norm_num [box20] <;> exact jl) (by norm_num [box20] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price20⟩))

private theorem cell21 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (429/500)≤g) (gu : g≤(183/200)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (951/1000) (8511/10000) (17/20) (8013/10000) (349/2000) (13249/10000) (49169/10000) box21
    (by norm_num [box21] <;> exact al) (by norm_num [box21] <;> exact au) (by norm_num [box21] <;> exact gl) (by norm_num [box21] <;> exact gu) (by norm_num [box21] <;> exact jl) (by norm_num [box21] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price21⟩))

private theorem cell22 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (183/200)≤g) (gu : g≤(243/250)) (jl : (23/100)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (123/200) (949/1000) (4247/5000) (811/1000) (8423/10000) (999/5000) (13273/10000) (9159/2000) box22
    (by norm_num [box22] <;> exact al) (by norm_num [box22] <;> exact au) (by norm_num [box22] <;> exact gl) (by norm_num [box22] <;> exact gu) (by norm_num [box22] <;> exact jl) (by norm_num [box22] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price22⟩))

private theorem cell23 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤(1/4)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (23/100) (1/4) (943/1000) (8461/10000) (17/20) (2887/5000) (417/5000) (16791/10000) (58273/5000) box23
    (by norm_num [box23] <;> exact al) (by norm_num [box23] <;> exact au) (by norm_num [box23] <;> exact gl) (by norm_num [box23] <;> exact gu) (by norm_num [box23] <;> exact jl) (by norm_num [box23] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price23⟩))

private theorem cell24 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(9/20)) (gl : (243/250)≤g) (gu : g≤(1029/1000)) (jl : (1/4)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (9/20) (1/4) (123/200) (191/200) (568/625) (31/40) (8811/10000) (2231/10000) (13269/10000) (43567/10000) box24
    (by norm_num [box24] <;> exact al) (by norm_num [box24] <;> exact au) (by norm_num [box24] <;> exact gl) (by norm_num [box24] <;> exact gu) (by norm_num [box24] <;> exact jl) (by norm_num [box24] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price24⟩))

private theorem cell25 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (9/20)≤a) (au : a≤(1/2)) (gl : (243/250)≤g) (gu : g≤(1029/1000)) (jl : (1/4)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (9/20) (1/2) (1/4) (123/200) (473/500) (4513/5000) (17/20) (1657/2000) (957/5000) (877/625) (50783/10000) box25
    (by norm_num [box25] <;> exact al) (by norm_num [box25] <;> exact au) (by norm_num [box25] <;> exact gl) (by norm_num [box25] <;> exact gu) (by norm_num [box25] <;> exact jl) (by norm_num [box25] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price25⟩))

private theorem cell26 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (1029/1000)≤g) (gu : g≤(543/500)) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (1/4) (2/5) (943/1000) (8471/10000) (17/20) (1633/2000) (23/125) (7381/5000) (55923/10000) box26
    (by norm_num [box26] <;> exact al) (by norm_num [box26] <;> exact au) (by norm_num [box26] <;> exact gl) (by norm_num [box26] <;> exact gu) (by norm_num [box26] <;> exact jl) (by norm_num [box26] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price26⟩))

private theorem cell27 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(9/20)) (gl : (1029/1000)≤g) (gu : g≤(529/500)) (jl : (2/5)≤j) (ju : j≤(127/250)) : CellResult a X g j :=
  ofCell s var joint (2/5) (9/20) (2/5) (127/250) (953/1000) (9179/10000) (777/1000) (4541/5000) (2389/10000) (3347/2500) (2692/625) box27
    (by norm_num [box27] <;> exact al) (by norm_num [box27] <;> exact au) (by norm_num [box27] <;> exact gl) (by norm_num [box27] <;> exact gu) (by norm_num [box27] <;> exact jl) (by norm_num [box27] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price27⟩))

private theorem cell28 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (9/20)≤a) (au : a≤(1/2)) (gl : (1029/1000)≤g) (gu : g≤(529/500)) (jl : (2/5)≤j) (ju : j≤(127/250)) : CellResult a X g j :=
  ofCell s var joint (9/20) (1/2) (2/5) (127/250) (189/200) (1143/1250) (17/20) (8493/10000) (2041/10000) (7157/5000) (3151/625) box28
    (by norm_num [box28] <;> exact al) (by norm_num [box28] <;> exact au) (by norm_num [box28] <;> exact gl) (by norm_num [box28] <;> exact gu) (by norm_num [box28] <;> exact jl) (by norm_num [box28] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price28⟩))

private theorem cell29 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(17/40)) (gl : (529/500)≤g) (gu : g≤(543/500)) (jl : (2/5)≤j) (ju : j≤(127/250)) : CellResult a X g j :=
  ofCell s var joint (2/5) (17/40) (2/5) (127/250) (239/250) (4769/5000) (767/1000) (9249/10000) (497/2000) (3343/2500) (1703/400) box29
    (by norm_num [box29] <;> exact al) (by norm_num [box29] <;> exact au) (by norm_num [box29] <;> exact gl) (by norm_num [box29] <;> exact gu) (by norm_num [box29] <;> exact jl) (by norm_num [box29] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price29⟩))

private theorem cell30 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (17/40)≤a) (au : a≤(9/20)) (gl : (529/500)≤g) (gu : g≤(543/500)) (jl : (2/5)≤j) (ju : j≤(127/250)) : CellResult a X g j :=
  ofCell s var joint (17/40) (9/20) (2/5) (127/250) (119/125) (9533/10000) (17/20) (1791/2000) (463/2000) (1737/1250) (45701/10000) box30
    (by norm_num [box30] <;> exact al) (by norm_num [box30] <;> exact au) (by norm_num [box30] <;> exact gl) (by norm_num [box30] <;> exact gu) (by norm_num [box30] <;> exact jl) (by norm_num [box30] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price30⟩))

private theorem cell31 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (9/20)≤a) (au : a≤(1/2)) (gl : (529/500)≤g) (gu : g≤(543/500)) (jl : (2/5)≤j) (ju : j≤(127/250)) : CellResult a X g j :=
  ofCell s var joint (9/20) (1/2) (2/5) (127/250) (943/1000) (2283/2500) (17/20) (4343/5000) (2157/10000) (14321/10000) (49049/10000) box31
    (by norm_num [box31] <;> exact al) (by norm_num [box31] <;> exact au) (by norm_num [box31] <;> exact gl) (by norm_num [box31] <;> exact gu) (by norm_num [box31] <;> exact jl) (by norm_num [box31] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price31⟩))

private theorem cell32 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (1029/1000)≤g) (gu : g≤(543/500)) (jl : (127/250)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (127/250) (123/200) (943/1000) (8603/10000) 0 0 0 0 0 box32
    (by norm_num [box32] <;> exact al) (by norm_num [box32] <;> exact au) (by norm_num [box32] <;> exact gl) (by norm_num [box32] <;> exact gu) (by norm_num [box32] <;> exact jl) (by norm_num [box32] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell33 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (43/250)≤g) (gu : g≤(543/500)) (jl : (123/200)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (123/200) 1 (943/1000) (8661/10000) 0 0 0 0 0 box33
    (by norm_num [box33] <;> exact al) (by norm_num [box33] <;> exact au) (by norm_num [box33] <;> exact gl) (by norm_num [box33] <;> exact gu) (by norm_num [box33] <;> exact jl) (by norm_num [box33] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell34 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤1) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) 1 (23/100) 1 (859/1000) (363/625) 0 0 0 0 0 box34
    (by norm_num [box34] <;> exact al) (by norm_num [box34] <;> exact au) (by norm_num [box34] <;> exact gl) (by norm_num [box34] <;> exact gu) (by norm_num [box34] <;> exact jl) (by norm_num [box34] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell35 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤1) (gl : (2/5)≤g) (gu : g≤(103/200)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) 1 (23/100) 1 (841/1000) (5781/10000) 0 0 0 0 0 box35
    (by norm_num [box35] <;> exact al) (by norm_num [box35] <;> exact au) (by norm_num [box35] <;> exact gl) (by norm_num [box35] <;> exact gu) (by norm_num [box35] <;> exact jl) (by norm_num [box35] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell36 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤1) (gl : (103/200)≤g) (gu : g≤(629/1000)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) 1 (23/100) 1 (413/500) (1151/2000) (17/20) (301/500) (417/5000) (11991/10000) (247/40) box36
    (by norm_num [box36] <;> exact al) (by norm_num [box36] <;> exact au) (by norm_num [box36] <;> exact gl) (by norm_num [box36] <;> exact gu) (by norm_num [box36] <;> exact jl) (by norm_num [box36] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price36⟩))

private theorem cell37 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (43/250)≤g) (gu : g≤(629/1000)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (23/100) 1 (647/1000) (1057/2000) 0 0 0 0 0 box37
    (by norm_num [box37] <;> exact al) (by norm_num [box37] <;> exact au) (by norm_num [box37] <;> exact gl) (by norm_num [box37] <;> exact gu) (by norm_num [box37] <;> exact jl) (by norm_num [box37] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell38 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(3/4)) (gl : (629/1000)≤g) (gu : g≤(429/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) (3/4) (23/100) 1 (897/1000) (7031/10000) (167/200) (3533/5000) (141/1250) (12069/10000) (27881/5000) box38
    (by norm_num [box38] <;> exact al) (by norm_num [box38] <;> exact au) (by norm_num [box38] <;> exact gl) (by norm_num [box38] <;> exact gu) (by norm_num [box38] <;> exact jl) (by norm_num [box38] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price38⟩))

private theorem cell39 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤1) (gl : (629/1000)≤g) (gu : g≤(429/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (3/4) 1 (23/100) 1 (4/5) (3251/5000) (17/20) (6407/10000) (417/5000) (2551/2000) (75419/10000) box39
    (by norm_num [box39] <;> exact al) (by norm_num [box39] <;> exact au) (by norm_num [box39] <;> exact gl) (by norm_num [box39] <;> exact gu) (by norm_num [box39] <;> exact jl) (by norm_num [box39] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price39⟩))

private theorem cell40 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(3/4)) (gl : (429/500)≤g) (gu : g≤(243/250)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) (3/4) (23/100) 1 (887/1000) (3499/5000) (17/20) (7863/10000) (33/200) (13437/10000) (26/5) box40
    (by norm_num [box40] <;> exact al) (by norm_num [box40] <;> exact au) (by norm_num [box40] <;> exact gl) (by norm_num [box40] <;> exact gu) (by norm_num [box40] <;> exact jl) (by norm_num [box40] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price40⟩))

private theorem cell41 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(5/8)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) (5/8) (23/100) 1 (183/200) (801/1000) (17/20) (2097/2500) (1977/10000) (13891/10000) (9833/2000) box41
    (by norm_num [box41] <;> exact al) (by norm_num [box41] <;> exact au) (by norm_num [box41] <;> exact gl) (by norm_num [box41] <;> exact gu) (by norm_num [box41] <;> exact jl) (by norm_num [box41] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price41⟩))

private theorem cell42 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/8)≤a) (au : a≤(3/4)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (5/8) (3/4) (23/100) 1 (439/500) (7739/10000) (17/20) (773/1000) (313/2000) (14739/10000) (15527/2500) box42
    (by norm_num [box42] <;> exact al) (by norm_num [box42] <;> exact au) (by norm_num [box42] <;> exact gl) (by norm_num [box42] <;> exact gu) (by norm_num [box42] <;> exact jl) (by norm_num [box42] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price42⟩))

private theorem cell43 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤1) (gl : (429/500)≤g) (gu : g≤(243/250)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (3/4) 1 (23/100) 1 (789/1000) (323/500) (17/20) (3541/5000) (1139/10000) (14341/10000) (75329/10000) box43
    (by norm_num [box43] <;> exact al) (by norm_num [box43] <;> exact au) (by norm_num [box43] <;> exact gl) (by norm_num [box43] <;> exact gu) (by norm_num [box43] <;> exact jl) (by norm_num [box43] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price43⟩))

private theorem cell44 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤1) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (3/4) 1 (23/100) 1 (389/500) (321/500) (17/20) (7813/10000) (809/5000) (14639/10000) (30037/5000) box44
    (by norm_num [box44] <;> exact al) (by norm_num [box44] <;> exact au) (by norm_num [box44] <;> exact gl) (by norm_num [box44] <;> exact gu) (by norm_num [box44] <;> exact jl) (by norm_num [box44] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price44⟩))

private theorem cell45 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (629/1000)≤g) (gu : g≤(93/125)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (23/100) 1 (721/1000) (789/1250) (17/20) (1127/2000) (417/5000) (13487/10000) (75419/10000) box45
    (by norm_num [box45] <;> exact al) (by norm_num [box45] <;> exact au) (by norm_num [box45] <;> exact gl) (by norm_num [box45] <;> exact gu) (by norm_num [box45] <;> exact jl) (by norm_num [box45] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price45⟩))

private theorem cell46 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : (629/1000)≤g) (gu : g≤(93/125)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (23/100) 1 (339/500) (413/625) (17/20) (2733/5000) (417/5000) (6819/5000) (75419/10000) box46
    (by norm_num [box46] <;> exact al) (by norm_num [box46] <;> exact au) (by norm_num [box46] <;> exact gl) (by norm_num [box46] <;> exact gu) (by norm_num [box46] <;> exact jl) (by norm_num [box46] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price46⟩))

private theorem cell47 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (629/1000)≤g) (gu : g≤(93/125)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (23/100) 1 (319/500) (6293/10000) 0 0 0 0 0 box47
    (by norm_num [box47] <;> exact al) (by norm_num [box47] <;> exact au) (by norm_num [box47] <;> exact gl) (by norm_num [box47] <;> exact gu) (by norm_num [box47] <;> exact jl) (by norm_num [box47] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell48 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (93/125)≤g) (gu : g≤(429/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (23/100) 1 (711/1000) (6259/10000) (17/20) (1567/2500) (417/5000) (14043/10000) (11151/1250) box48
    (by norm_num [box48] <;> exact al) (by norm_num [box48] <;> exact au) (by norm_num [box48] <;> exact gl) (by norm_num [box48] <;> exact gu) (by norm_num [box48] <;> exact jl) (by norm_num [box48] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price48⟩))

private theorem cell49 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : (93/125)≤g) (gu : g≤(429/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (23/100) 1 (167/250) (3263/5000) (17/20) (384/625) (417/5000) (14163/10000) (11151/1250) box49
    (by norm_num [box49] <;> exact al) (by norm_num [box49] <;> exact au) (by norm_num [box49] <;> exact gl) (by norm_num [box49] <;> exact gu) (by norm_num [box49] <;> exact jl) (by norm_num [box49] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price49⟩))

private theorem cell50 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (93/125)≤g) (gu : g≤(429/500)) (jl : (23/100)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (23/100) 1 (629/1000) (3107/5000) (17/20) (5789/10000) (417/5000) (906/625) (11151/1250) box50
    (by norm_num [box50] <;> exact al) (by norm_num [box50] <;> exact au) (by norm_num [box50] <;> exact gl) (by norm_num [box50] <;> exact gu) (by norm_num [box50] <;> exact jl) (by norm_num [box50] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price50⟩))

private theorem cell51 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (429/500)≤g) (gu : g≤(243/250)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (23/100) (423/1000) (701/1000) (3103/5000) (17/20) (1723/2500) (101/1000) (7273/5000) (1699/200) box51
    (by norm_num [box51] <;> exact al) (by norm_num [box51] <;> exact au) (by norm_num [box51] <;> exact gl) (by norm_num [box51] <;> exact gu) (by norm_num [box51] <;> exact jl) (by norm_num [box51] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price51⟩))

private theorem cell52 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : (429/500)≤g) (gu : g≤(243/250)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (23/100) (423/1000) (33/50) (403/625) (17/20) (27/40) (57/625) (2939/2000) (47039/5000) box52
    (by norm_num [box52] <;> exact al) (by norm_num [box52] <;> exact au) (by norm_num [box52] <;> exact gl) (by norm_num [box52] <;> exact gu) (by norm_num [box52] <;> exact jl) (by norm_num [box52] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price52⟩))

private theorem cell53 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (429/500)≤g) (gu : g≤(243/250)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (23/100) (423/1000) (621/1000) (307/500) (17/20) (6423/10000) (417/5000) (15029/10000) (102877/10000) box53
    (by norm_num [box53] <;> exact al) (by norm_num [box53] <;> exact au) (by norm_num [box53] <;> exact gl) (by norm_num [box53] <;> exact gu) (by norm_num [box53] <;> exact jl) (by norm_num [box53] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price53⟩))

private theorem cell54 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (23/100) (423/1000) (173/250) (1539/2500) (17/20) (3799/5000) (37/250) (931/625) (2627/400) box54
    (by norm_num [box54] <;> exact al) (by norm_num [box54] <;> exact au) (by norm_num [box54] <;> exact gl) (by norm_num [box54] <;> exact gu) (by norm_num [box54] <;> exact jl) (by norm_num [box54] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price54⟩))

private theorem cell55 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(5/4)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint (6/5) (5/4) (23/100) (423/1000) (671/1000) (6907/10000) (17/20) (3549/5000) (23/200) (1933/1250) (84521/10000) box55
    (by norm_num [box55] <;> exact al) (by norm_num [box55] <;> exact au) (by norm_num [box55] <;> exact gl) (by norm_num [box55] <;> exact gu) (by norm_num [box55] <;> exact jl) (by norm_num [box55] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price55⟩))

private theorem cell56 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/4)≤a) (au : a≤(13/10)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint (5/4) (13/10) (23/100) (423/1000) (651/1000) (6721/10000) (17/20) (3573/5000) (591/5000) (3853/2500) (82233/10000) box56
    (by norm_num [box56] <;> exact al) (by norm_num [box56] <;> exact au) (by norm_num [box56] <;> exact gl) (by norm_num [box56] <;> exact gu) (by norm_num [box56] <;> exact jl) (by norm_num [box56] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price56⟩))

private theorem cell57 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (243/250)≤g) (gu : g≤(543/500)) (jl : (23/100)≤j) (ju : j≤(423/1000)) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (23/100) (423/1000) (307/500) (1517/2500) (17/20) (3549/5000) (23/200) (1933/1250) (84521/10000) box57
    (by norm_num [box57] <;> exact al) (by norm_num [box57] <;> exact au) (by norm_num [box57] <;> exact gl) (by norm_num [box57] <;> exact gu) (by norm_num [box57] <;> exact jl) (by norm_num [box57] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price57⟩))

private theorem cell58 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (429/500)≤g) (gu : g≤(543/500)) (jl : (423/1000)≤j) (ju : j≤(123/200)) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (423/1000) (123/200) (307/500) (5239/10000) 0 0 0 0 0 box58
    (by norm_num [box58] <;> exact al) (by norm_num [box58] <;> exact au) (by norm_num [box58] <;> exact gl) (by norm_num [box58] <;> exact gu) (by norm_num [box58] <;> exact jl) (by norm_num [box58] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell59 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (429/500)≤g) (gu : g≤(543/500)) (jl : (123/200)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (123/200) 1 (307/500) (5343/10000) 0 0 0 0 0 box59
    (by norm_num [box59] <;> exact al) (by norm_num [box59] <;> exact au) (by norm_num [box59] <;> exact gl) (by norm_num [box59] <;> exact gu) (by norm_num [box59] <;> exact jl) (by norm_num [box59] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell60 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (43/250)≤g) (gu : g≤(2/5)) (jl : 0≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) 0 1 (627/1000) (363/625) (17/20) (1713/5000) (417/5000) (663/625) (20623/10000) box60
    (by norm_num [box60] <;> exact al) (by norm_num [box60] <;> exact au) (by norm_num [box60] <;> exact gl) (by norm_num [box60] <;> exact gu) (by norm_num [box60] <;> exact jl) (by norm_num [box60] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price60⟩))

private theorem cell61 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (2/5)≤g) (gu : g≤(629/1000)) (jl : 0≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) 0 1 (609/1000) (2843/5000) (17/20) (2279/5000) (417/5000) (12099/10000) (47961/10000) box61
    (by norm_num [box61] <;> exact al) (by norm_num [box61] <;> exact au) (by norm_num [box61] <;> exact gl) (by norm_num [box61] <;> exact gu) (by norm_num [box61] <;> exact jl) (by norm_num [box61] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price61⟩))

private theorem cell62 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (629/1000)≤g) (gu : g≤(429/500)) (jl : 0≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) 0 1 (297/500) (5573/10000) (17/20) (5651/10000) (417/5000) (13473/10000) (75419/10000) box62
    (by norm_num [box62] <;> exact al) (by norm_num [box62] <;> exact au) (by norm_num [box62] <;> exact gl) (by norm_num [box62] <;> exact gu) (by norm_num [box62] <;> exact jl) (by norm_num [box62] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price62⟩))

private theorem cell63 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (429/500)≤g) (gu : g≤(543/500)) (jl : 0≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) 0 1 (579/1000) (1367/2500) (17/20) (1369/2000) (489/5000) (3649/2500) (8773/1000) box63
    (by norm_num [box63] <;> exact al) (by norm_num [box63] <;> exact au) (by norm_num [box63] <;> exact gl) (by norm_num [box63] <;> exact gu) (by norm_num [box63] <;> exact jl) (by norm_num [box63] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price63⟩))

private theorem cell64 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(3/2)) (gl : (543/500)≤g) (gu : g≤2) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (2/5) (3/2) 0 (23/100) (267/500) (497/1250) (17/20) (2733/5000) (417/5000) (1138/625) (26043/2000) box64
    (by norm_num [box64] <;> exact al) (by norm_num [box64] <;> exact au) (by norm_num [box64] <;> exact gl) (by norm_num [box64] <;> exact gu) (by norm_num [box64] <;> exact jl) (by norm_num [box64] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price64⟩))

private theorem cell65 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(3/2)) (gl : (543/500)≤g) (gu : g≤2) (jl : (23/100)≤j) (ju : j≤(1/4)) : CellResult a X g j :=
  ofCell s var joint (2/5) (3/2) (23/100) (1/4) (267/500) (797/2000) (17/20) (2887/5000) (417/5000) (17931/10000) (26043/2000) box65
    (by norm_num [box65] <;> exact al) (by norm_num [box65] <;> exact au) (by norm_num [box65] <;> exact gl) (by norm_num [box65] <;> exact gu) (by norm_num [box65] <;> exact jl) (by norm_num [box65] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price65⟩))

private theorem cell66 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (543/500)≤g) (gu : g≤2) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (1/4) (2/5) (113/125) (2053/2500) (17/20) (1633/2000) (23/125) (3833/2500) (59021/10000) box66
    (by norm_num [box66] <;> exact al) (by norm_num [box66] <;> exact au) (by norm_num [box66] <;> exact gl) (by norm_num [box66] <;> exact gu) (by norm_num [box66] <;> exact jl) (by norm_num [box66] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price66⟩))

private theorem cell67 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (543/500)≤g) (gu : g≤(7/5)) (jl : (2/5)≤j) (ju : j≤(457/1000)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (2/5) (457/1000) (929/1000) (2113/2500) (104/125) (4587/5000) (1221/5000) (862/625) (44471/10000) box67
    (by norm_num [box67] <;> exact al) (by norm_num [box67] <;> exact au) (by norm_num [box67] <;> exact gl) (by norm_num [box67] <;> exact gu) (by norm_num [box67] <;> exact jl) (by norm_num [box67] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price67⟩))

private theorem cell68 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(413/1000)) (gl : (543/500)≤g) (gu : g≤(563/500)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (413/1000) (457/1000) (97/200) (957/1000) (9769/10000) (751/1000) (9417/10000) (2581/10000) (13309/10000) (10519/2500) box68
    (by norm_num [box68] <;> exact al) (by norm_num [box68] <;> exact au) (by norm_num [box68] <;> exact gl) (by norm_num [box68] <;> exact gu) (by norm_num [box68] <;> exact jl) (by norm_num [box68] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price68⟩))

private theorem cell69 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(413/1000)) (gl : (563/500)≤g) (gu : g≤(233/200)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (2/5) (413/1000) (457/1000) (97/200) (239/250) (4877/5000) (801/1000) (1891/2000) (1301/5000) (6813/5000) (21637/5000) box69
    (by norm_num [box69] <;> exact al) (by norm_num [box69] <;> exact au) (by norm_num [box69] <;> exact gl) (by norm_num [box69] <;> exact gu) (by norm_num [box69] <;> exact jl) (by norm_num [box69] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price69⟩))

private theorem cell70 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (413/1000)≤a) (au : a≤(17/40)) (gl : (543/500)≤g) (gu : g≤(563/500)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (413/1000) (17/40) (457/1000) (97/200) (191/200) (9791/10000) 0 0 0 0 0 box70
    (by norm_num [box70] <;> exact al) (by norm_num [box70] <;> exact au) (by norm_num [box70] <;> exact gl) (by norm_num [box70] <;> exact gu) (by norm_num [box70] <;> exact jl) (by norm_num [box70] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell71 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (413/1000)≤a) (au : a≤(17/40)) (gl : (563/500)≤g) (gu : g≤(233/200)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (413/1000) (17/40) (457/1000) (97/200) (477/500) (391/400) (801/1000) (1891/2000) (1301/5000) (6813/5000) (21637/5000) box71
    (by norm_num [box71] <;> exact al) (by norm_num [box71] <;> exact au) (by norm_num [box71] <;> exact gl) (by norm_num [box71] <;> exact gu) (by norm_num [box71] <;> exact jl) (by norm_num [box71] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price71⟩))

private theorem cell72 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (17/40)≤a) (au : a≤(219/500)) (gl : (543/500)≤g) (gu : g≤(233/200)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (17/40) (219/500) (457/1000) (97/200) (951/1000) (9761/10000) (779/1000) (4671/5000) (1269/5000) (13467/10000) (42789/10000) box72
    (by norm_num [box72] <;> exact al) (by norm_num [box72] <;> exact au) (by norm_num [box72] <;> exact gl) (by norm_num [box72] <;> exact gu) (by norm_num [box72] <;> exact jl) (by norm_num [box72] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price72⟩))

private theorem cell73 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (219/500)≤a) (au : a≤(9/20)) (gl : (543/500)≤g) (gu : g≤(233/200)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (219/500) (9/20) (457/1000) (97/200) (949/1000) (1957/2000) 0 0 0 0 0 box73
    (by norm_num [box73] <;> exact al) (by norm_num [box73] <;> exact au) (by norm_num [box73] <;> exact gl) (by norm_num [box73] <;> exact gu) (by norm_num [box73] <;> exact jl) (by norm_num [box73] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell74 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(9/20)) (gl : (543/500)≤g) (gu : g≤(233/200)) (jl : (97/200)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (2/5) (9/20) (97/200) (513/1000) (949/1000) (9201/10000) 0 0 0 0 0 box74
    (by norm_num [box74] <;> exact al) (by norm_num [box74] <;> exact au) (by norm_num [box74] <;> exact gl) (by norm_num [box74] <;> exact gu) (by norm_num [box74] <;> exact jl) (by norm_num [box74] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell75 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (9/20)≤a) (au : a≤(1/2)) (gl : (543/500)≤g) (gu : g≤(233/200)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (9/20) (1/2) (457/1000) (513/1000) (47/50) (9151/10000) (99/125) (1861/2000) (2517/10000) (13543/10000) (21573/5000) box75
    (by norm_num [box75] <;> exact al) (by norm_num [box75] <;> exact au) (by norm_num [box75] <;> exact gl) (by norm_num [box75] <;> exact gu) (by norm_num [box75] <;> exact jl) (by norm_num [box75] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price75⟩))

private theorem cell76 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(9/20)) (gl : (233/200)≤g) (gu : g≤(1243/1000)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (2/5) (9/20) (457/1000) (513/1000) (473/500) (1831/2000) (387/500) (1937/2000) (2731/10000) (6719/5000) (21329/5000) box76
    (by norm_num [box76] <;> exact al) (by norm_num [box76] <;> exact au) (by norm_num [box76] <;> exact gl) (by norm_num [box76] <;> exact gu) (by norm_num [box76] <;> exact jl) (by norm_num [box76] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price76⟩))

private theorem cell77 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (9/20)≤a) (au : a≤(463/1000)) (gl : (233/200)≤g) (gu : g≤(1243/1000)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (9/20) (463/1000) (457/1000) (513/1000) (118/125) (1217/1250) (823/1000) (9551/10000) (166/625) (6897/5000) (21931/5000) box77
    (by norm_num [box77] <;> exact al) (by norm_num [box77] <;> exact au) (by norm_num [box77] <;> exact gl) (by norm_num [box77] <;> exact gu) (by norm_num [box77] <;> exact jl) (by norm_num [box77] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price77⟩))

private theorem cell78 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (463/1000)≤a) (au : a≤(19/40)) (gl : (233/200)≤g) (gu : g≤(1243/1000)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (463/1000) (19/40) (457/1000) (513/1000) (941/1000) (122/125) (17/20) (469/500) (32/125) (14179/10000) (45507/10000) box78
    (by norm_num [box78] <;> exact al) (by norm_num [box78] <;> exact au) (by norm_num [box78] <;> exact gl) (by norm_num [box78] <;> exact gu) (by norm_num [box78] <;> exact jl) (by norm_num [box78] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price78⟩))

private theorem cell79 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/40)≤a) (au : a≤(1/2)) (gl : (233/200)≤g) (gu : g≤(1243/1000)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (19/40) (1/2) (457/1000) (513/1000) (117/125) (9519/10000) (17/20) (2359/2500) (162/625) (7029/5000) (8989/2000) box79
    (by norm_num [box79] <;> exact al) (by norm_num [box79] <;> exact au) (by norm_num [box79] <;> exact gl) (by norm_num [box79] <;> exact gu) (by norm_num [box79] <;> exact jl) (by norm_num [box79] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price79⟩))

private theorem cell80 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(9/20)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (2/5) (9/20) (457/1000) (513/1000) (47/50) (4551/5000) (17/20) (1937/2000) (2731/10000) (7109/5000) (22757/5000) box80
    (by norm_num [box80] <;> exact al) (by norm_num [box80] <;> exact au) (by norm_num [box80] <;> exact gl) (by norm_num [box80] <;> exact gu) (by norm_num [box80] <;> exact jl) (by norm_num [box80] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price80⟩))

private theorem cell81 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (9/20)≤a) (au : a≤(19/40)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (457/1000)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (9/20) (19/40) (457/1000) (513/1000) (187/200) (9451/10000) (819/1000) (4921/5000) (1409/5000) (6847/5000) (44109/10000) box81
    (by norm_num [box81] <;> exact al) (by norm_num [box81] <;> exact au) (by norm_num [box81] <;> exact gl) (by norm_num [box81] <;> exact gu) (by norm_num [box81] <;> exact jl) (by norm_num [box81] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price81⟩))

private theorem cell82 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/40)≤a) (au : a≤(1/2)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (457/1000)≤j) (ju : j≤(97/200)) : CellResult a X g j :=
  ofCell s var joint (19/40) (1/2) (457/1000) (97/200) (929/1000) (9443/10000) (17/20) (1941/2000) (1371/5000) (7081/5000) (45331/10000) box82
    (by norm_num [box82] <;> exact al) (by norm_num [box82] <;> exact au) (by norm_num [box82] <;> exact gl) (by norm_num [box82] <;> exact gu) (by norm_num [box82] <;> exact jl) (by norm_num [box82] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price82⟩))

private theorem cell83 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/40)≤a) (au : a≤(61/125)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (97/200)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (19/40) (61/125) (97/200) (513/1000) (233/250) (4851/5000) (191/250) (9941/10000) (359/1250) (3301/2500) (43279/10000) box83
    (by norm_num [box83] <;> exact al) (by norm_num [box83] <;> exact au) (by norm_num [box83] <;> exact gl) (by norm_num [box83] <;> exact gu) (by norm_num [box83] <;> exact jl) (by norm_num [box83] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price83⟩))

private theorem cell84 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (61/125)≤a) (au : a≤(1/2)) (gl : (1243/1000)≤g) (gu : g≤(661/500)) (jl : (97/200)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (61/125) (1/2) (97/200) (513/1000) (933/1000) (9769/10000) 0 0 0 0 0 box84
    (by norm_num [box84] <;> exact al) (by norm_num [box84] <;> exact au) (by norm_num [box84] <;> exact gl) (by norm_num [box84] <;> exact gu) (by norm_num [box84] <;> exact jl) (by norm_num [box84] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell85 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (61/125)≤a) (au : a≤(1/2)) (gl : (661/500)≤g) (gu : g≤(7/5)) (jl : (97/200)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (61/125) (1/2) (97/200) (513/1000) (929/1000) (4863/5000) 0 0 0 0 0 box85
    (by norm_num [box85] <;> exact al) (by norm_num [box85] <;> exact au) (by norm_num [box85] <;> exact gl) (by norm_num [box85] <;> exact gu) (by norm_num [box85] <;> exact jl) (by norm_num [box85] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price85))

private theorem cell86 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (7/5)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (2/5) (513/1000) (923/1000) (841/1000) 0 0 0 0 0 box86
    (by norm_num [box86] <;> exact al) (by norm_num [box86] <;> exact au) (by norm_num [box86] <;> exact gl) (by norm_num [box86] <;> exact gu) (by norm_num [box86] <;> exact jl) (by norm_num [box86] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price86))

private theorem cell87 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (1543/1000)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤(513/1000)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (2/5) (513/1000) (113/125) (207/250) 0 0 0 0 0 box87
    (by norm_num [box87] <;> exact al) (by norm_num [box87] <;> exact au) (by norm_num [box87] <;> exact gl) (by norm_num [box87] <;> exact gu) (by norm_num [box87] <;> exact jl) (by norm_num [box87] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price87))

private theorem cell88 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (543/500)≤g) (gu : g≤2) (jl : (513/1000)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (513/1000) (5/8) (113/125) (2083/2500) 0 0 0 0 0 box88
    (by norm_num [box88] <;> exact al) (by norm_num [box88] <;> exact au) (by norm_num [box88] <;> exact gl) (by norm_num [box88] <;> exact gu) (by norm_num [box88] <;> exact jl) (by norm_num [box88] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell89 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : (543/500)≤g) (gu : g≤2) (jl : (5/8)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (5/8) 1 (113/125) (1677/2000) 0 0 0 0 0 box89
    (by norm_num [box89] <;> exact al) (by norm_num [box89] <;> exact au) (by norm_num [box89] <;> exact gl) (by norm_num [box89] <;> exact gu) (by norm_num [box89] <;> exact jl) (by norm_num [box89] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell90 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(19/20)) (gl : (543/500)≤g) (gu : g≤(7/5)) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (1/2) (19/20) (1/4) (2/5) (387/500) (5797/10000) (17/20) (1633/2000) (23/125) (3833/2500) (59021/10000) box90
    (by norm_num [box90] <;> exact al) (by norm_num [box90] <;> exact au) (by norm_num [box90] <;> exact gl) (by norm_num [box90] <;> exact gu) (by norm_num [box90] <;> exact jl) (by norm_num [box90] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price90⟩))

private theorem cell91 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤1) (gl : (543/500)≤g) (gu : g≤(7/5)) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (19/20) 1 (1/4) (2/5) (753/1000) (761/1000) (17/20) (1633/2000) (23/125) (3833/2500) (59021/10000) box91
    (by norm_num [box91] <;> exact al) (by norm_num [box91] <;> exact au) (by norm_num [box91] <;> exact gl) (by norm_num [box91] <;> exact gu) (by norm_num [box91] <;> exact jl) (by norm_num [box91] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price91⟩))

private theorem cell92 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (543/500)≤g) (gu : g≤(7/5)) (jl : (1/4)≤j) (ju : j≤(13/40)) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (1/4) (13/40) (119/200) (5061/10000) (17/20) (6939/10000) (521/5000) (2097/1250) (52111/5000) box92
    (by norm_num [box92] <;> exact al) (by norm_num [box92] <;> exact au) (by norm_num [box92] <;> exact gl) (by norm_num [box92] <;> exact gu) (by norm_num [box92] <;> exact jl) (by norm_num [box92] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price92⟩))

private theorem cell93 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (543/500)≤g) (gu : g≤(233/200)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (13/40) (2/5) (343/500) (1243/2000) (17/20) (8081/10000) (1787/10000) (7721/5000) (15193/2500) box93
    (by norm_num [box93] <;> exact al) (by norm_num [box93] <;> exact au) (by norm_num [box93] <;> exact gl) (by norm_num [box93] <;> exact gu) (by norm_num [box93] <;> exact jl) (by norm_num [box93] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price93⟩))

private theorem cell94 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (233/200)≤g) (gu : g≤(1243/1000)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (13/40) (2/5) (17/25) (309/500) (17/20) (1633/2000) (23/125) (8061/5000) (12663/2000) box94
    (by norm_num [box94] <;> exact al) (by norm_num [box94] <;> exact au) (by norm_num [box94] <;> exact gl) (by norm_num [box94] <;> exact gu) (by norm_num [box94] <;> exact jl) (by norm_num [box94] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price94⟩))

private theorem cell95 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(5/4)) (gl : (543/500)≤g) (gu : g≤(1243/1000)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (6/5) (5/4) (13/40) (2/5) (33/50) (7043/10000) (17/20) (389/500) (1597/10000) (15819/10000) (34001/5000) box95
    (by norm_num [box95] <;> exact al) (by norm_num [box95] <;> exact au) (by norm_num [box95] <;> exact gl) (by norm_num [box95] <;> exact gu) (by norm_num [box95] <;> exact jl) (by norm_num [box95] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price95⟩))

private theorem cell96 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/4)≤a) (au : a≤(13/10)) (gl : (543/500)≤g) (gu : g≤(1243/1000)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (5/4) (13/10) (13/40) (2/5) (16/25) (428/625) (17/20) (7829/10000) (407/2500) (7879/5000) (66707/10000) box96
    (by norm_num [box96] <;> exact al) (by norm_num [box96] <;> exact au) (by norm_num [box96] <;> exact gl) (by norm_num [box96] <;> exact gu) (by norm_num [box96] <;> exact jl) (by norm_num [box96] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price96⟩))

private theorem cell97 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : (543/500)≤g) (gu : g≤(1243/1000)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (13/40) (2/5) (311/500) (6657/10000) (17/20) (7879/10000) (83/500) (15697/10000) (65421/10000) box97
    (by norm_num [box97] <;> exact al) (by norm_num [box97] <;> exact au) (by norm_num [box97] <;> exact gl) (by norm_num [box97] <;> exact gu) (by norm_num [box97] <;> exact jl) (by norm_num [box97] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price97⟩))

private theorem cell98 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : (543/500)≤g) (gu : g≤(1243/1000)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (13/40) (2/5) (151/250) (6469/10000) (17/20) (773/1000) (313/2000) (15879/10000) (4337/625) box98
    (by norm_num [box98] <;> exact al) (by norm_num [box98] <;> exact au) (by norm_num [box98] <;> exact gl) (by norm_num [box98] <;> exact gu) (by norm_num [box98] <;> exact jl) (by norm_num [box98] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price98⟩))

private theorem cell99 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (13/40) (2/5) (669/1000) (611/1000) (17/20) (1633/2000) (23/125) (8451/5000) (33777/5000) box99
    (by norm_num [box99] <;> exact al) (by norm_num [box99] <;> exact au) (by norm_num [box99] <;> exact gl) (by norm_num [box99] <;> exact gu) (by norm_num [box99] <;> exact jl) (by norm_num [box99] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price99⟩))

private theorem cell100 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (13/40) (2/5) (63/100) (3171/5000) (17/20) (1633/2000) (23/125) (8451/5000) (33777/5000) box100
    (by norm_num [box100] <;> exact al) (by norm_num [box100] <;> exact au) (by norm_num [box100] <;> exact gl) (by norm_num [box100] <;> exact gu) (by norm_num [box100] <;> exact jl) (by norm_num [box100] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price100⟩))

private theorem cell101 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (1243/1000)≤g) (gu : g≤(7/5)) (jl : (13/40)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (13/40) (2/5) (119/200) (1509/2500) (17/20) (1633/2000) (23/125) (8451/5000) (33777/5000) box101
    (by norm_num [box101] <;> exact al) (by norm_num [box101] <;> exact au) (by norm_num [box101] <;> exact gl) (by norm_num [box101] <;> exact gu) (by norm_num [box101] <;> exact jl) (by norm_num [box101] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price101⟩))

private theorem cell102 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(7/5)) (gl : (7/5)≤g) (gu : g≤(1543/1000)) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (1/2) (7/5) (1/4) (2/5) (587/1000) (87/200) (17/20) (1633/2000) (23/125) (2309/1250) (38043/5000) box102
    (by norm_num [box102] <;> exact al) (by norm_num [box102] <;> exact au) (by norm_num [box102] <;> exact gl) (by norm_num [box102] <;> exact gu) (by norm_num [box102] <;> exact jl) (by norm_num [box102] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price102⟩))

private theorem cell103 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(7/5)) (gl : (1543/1000)≤g) (gu : g≤2) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (1/2) (7/5) (1/4) (2/5) (141/250) (2137/5000) 0 0 0 0 0 box103
    (by norm_num [box103] <;> exact al) (by norm_num [box103] <;> exact au) (by norm_num [box103] <;> exact gl) (by norm_num [box103] <;> exact gu) (by norm_num [box103] <;> exact jl) (by norm_num [box103] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price103))

private theorem cell104 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(5/8)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (1/2) (5/8) (2/5) (11/20) (227/250) (8081/10000) (821/1000) (2303/2500) (154/625) (13723/10000) (22037/5000) box104
    (by norm_num [box104] <;> exact al) (by norm_num [box104] <;> exact au) (by norm_num [box104] <;> exact gl) (by norm_num [box104] <;> exact gu) (by norm_num [box104] <;> exact jl) (by norm_num [box104] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price104⟩))

private theorem cell105 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/8)≤a) (au : a≤(3/4)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (5/8) (3/4) (2/5) (11/20) (869/1000) (7851/10000) (17/20) (4229/5000) (2019/10000) (7467/5000) (53789/10000) box105
    (by norm_num [box105] <;> exact al) (by norm_num [box105] <;> exact au) (by norm_num [box105] <;> exact gl) (by norm_num [box105] <;> exact gu) (by norm_num [box105] <;> exact jl) (by norm_num [box105] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price105⟩))

private theorem cell106 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(5/8)) (gl : (1201/1000)≤g) (gu : g≤(629/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (1/2) (5/8) (2/5) (11/20) (181/200) (403/500) (33/40) (1937/2000) (2731/10000) (6899/5000) (5497/1250) box106
    (by norm_num [box106] <;> exact al) (by norm_num [box106] <;> exact au) (by norm_num [box106] <;> exact gl) (by norm_num [box106] <;> exact gu) (by norm_num [box106] <;> exact jl) (by norm_num [box106] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price106⟩))

private theorem cell107 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(133/250)) (gl : (629/500)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (1/2) (133/250) (2/5) (11/20) (463/500) (116/125) (17/20) (9881/10000) (2839/10000) (547/400) (44311/10000) box107
    (by norm_num [box107] <;> exact al) (by norm_num [box107] <;> exact au) (by norm_num [box107] <;> exact gl) (by norm_num [box107] <;> exact gu) (by norm_num [box107] <;> exact jl) (by norm_num [box107] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price107⟩))

private theorem cell108 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (133/250)≤a) (au : a≤(563/1000)) (gl : (629/500)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (133/250) (563/1000) (2/5) (11/20) (459/500) (371/400) (17/20) (9493/10000) (164/625) (743/500) (23971/5000) box108
    (by norm_num [box108] <;> exact al) (by norm_num [box108] <;> exact au) (by norm_num [box108] <;> exact gl) (by norm_num [box108] <;> exact gu) (by norm_num [box108] <;> exact jl) (by norm_num [box108] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price108⟩))

private theorem cell109 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (563/1000)≤a) (au : a≤(5/8)) (gl : (629/500)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (563/1000) (5/8) (2/5) (11/20) (901/1000) (8727/10000) (17/20) (1891/2000) (1301/5000) (7473/5000) (48347/10000) box109
    (by norm_num [box109] <;> exact al) (by norm_num [box109] <;> exact au) (by norm_num [box109] <;> exact gl) (by norm_num [box109] <;> exact gu) (by norm_num [box109] <;> exact jl) (by norm_num [box109] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price109⟩))

private theorem cell110 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/8)≤a) (au : a≤(3/4)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (5/8) (3/4) (2/5) (11/20) (861/1000) (7799/10000) (17/20) (4643/5000) (2507/10000) (1473/1000) (9581/2000) box110
    (by norm_num [box110] <;> exact al) (by norm_num [box110] <;> exact au) (by norm_num [box110] <;> exact gl) (by norm_num [box110] <;> exact gu) (by norm_num [box110] <;> exact jl) (by norm_num [box110] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price110⟩))

private theorem cell111 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(3/4)) (gl : (543/500)≤g) (gu : g≤(263/200)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1/2) (3/4) (11/20) (7/10) (861/1000) (7023/10000) 0 0 0 0 0 box111
    (by norm_num [box111] <;> exact al) (by norm_num [box111] <;> exact au) (by norm_num [box111] <;> exact gl) (by norm_num [box111] <;> exact gu) (by norm_num [box111] <;> exact jl) (by norm_num [box111] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell112 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(5/8)) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(19/40)) : CellResult a X g j :=
  ofCell s var joint (1/2) (5/8) (2/5) (19/40) (111/125) (199/250) (17/20) (1189/1250) (1317/5000) (7693/5000) (12481/2500) box112
    (by norm_num [box112] <;> exact al) (by norm_num [box112] <;> exact au) (by norm_num [box112] <;> exact gl) (by norm_num [box112] <;> exact gu) (by norm_num [box112] <;> exact jl) (by norm_num [box112] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price112⟩))

private theorem cell113 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(133/250)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (1/2) (133/250) (19/40) (11/20) (23/25) (9317/10000) 0 0 0 0 0 box113
    (by norm_num [box113] <;> exact al) (by norm_num [box113] <;> exact au) (by norm_num [box113] <;> exact gl) (by norm_num [box113] <;> exact gu) (by norm_num [box113] <;> exact jl) (by norm_num [box113] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price113))

private theorem cell114 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (133/250)≤a) (au : a≤(563/1000)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (133/250) (563/1000) (19/40) (11/20) (114/125) (4661/5000) 0 0 0 0 0 box114
    (by norm_num [box114] <;> exact al) (by norm_num [box114] <;> exact au) (by norm_num [box114] <;> exact gl) (by norm_num [box114] <;> exact gu) (by norm_num [box114] <;> exact jl) (by norm_num [box114] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price114))

private theorem cell115 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (563/1000)≤a) (au : a≤(297/500)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (563/1000) (297/500) (19/40) (11/20) (113/125) (9309/10000) (17/20) (9921/10000) (2861/10000) (3511/2500) (22981/5000) box115
    (by norm_num [box115] <;> exact al) (by norm_num [box115] <;> exact au) (by norm_num [box115] <;> exact gl) (by norm_num [box115] <;> exact gu) (by norm_num [box115] <;> exact jl) (by norm_num [box115] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price115⟩))

private theorem cell116 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (297/500)≤a) (au : a≤(5/8)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (297/500) (5/8) (19/40) (11/20) (179/200) (4649/5000) (17/20) (1201/1250) (168/625) (303/200) (48921/10000) box116
    (by norm_num [box116] <;> exact al) (by norm_num [box116] <;> exact au) (by norm_num [box116] <;> exact gl) (by norm_num [box116] <;> exact gu) (by norm_num [box116] <;> exact jl) (by norm_num [box116] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price116⟩))

private theorem cell117 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(5/8)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (1/2) (5/8) (19/40) (11/20) (111/125) (1001/1250) 0 0 0 0 0 box117
    (by norm_num [box117] <;> exact al) (by norm_num [box117] <;> exact au) (by norm_num [box117] <;> exact gl) (by norm_num [box117] <;> exact gu) (by norm_num [box117] <;> exact jl) (by norm_num [box117] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price117))

private theorem cell118 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(5/8)) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1/2) (5/8) (11/20) (7/10) (111/125) (4029/5000) 0 0 0 0 0 box118
    (by norm_num [box118] <;> exact al) (by norm_num [box118] <;> exact au) (by norm_num [box118] <;> exact gl) (by norm_num [box118] <;> exact gu) (by norm_num [box118] <;> exact jl) (by norm_num [box118] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell119 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/8)≤a) (au : a≤(86/125)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (5/8) (86/125) (2/5) (7/10) (437/500) (1069/1250) (17/20) (9861/10000) (707/2500) (14333/10000) (46499/10000) box119
    (by norm_num [box119] <;> exact al) (by norm_num [box119] <;> exact au) (by norm_num [box119] <;> exact gl) (by norm_num [box119] <;> exact gu) (by norm_num [box119] <;> exact jl) (by norm_num [box119] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price119⟩))

private theorem cell120 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (86/125)≤a) (au : a≤(3/4)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (86/125) (3/4) (2/5) (7/10) (853/1000) (2113/2500) (17/20) (957/1000) (2667/10000) (15247/10000) (24653/5000) box120
    (by norm_num [box120] <;> exact al) (by norm_num [box120] <;> exact au) (by norm_num [box120] <;> exact gl) (by norm_num [box120] <;> exact gu) (by norm_num [box120] <;> exact jl) (by norm_num [box120] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price120⟩))

private theorem cell121 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/8)≤a) (au : a≤(3/4)) (gl : (1429/1000)≤g) (gu : g≤(743/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (5/8) (3/4) (2/5) (7/10) (849/1000) (1931/2500) 0 0 0 0 0 box121
    (by norm_num [box121] <;> exact al) (by norm_num [box121] <;> exact au) (by norm_num [box121] <;> exact gl) (by norm_num [box121] <;> exact gu) (by norm_num [box121] <;> exact jl) (by norm_num [box121] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price121))

private theorem cell122 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/8)≤a) (au : a≤(3/4)) (gl : (743/500)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (5/8) (3/4) (2/5) (7/10) (169/200) (77/100) 0 0 0 0 0 box122
    (by norm_num [box122] <;> exact al) (by norm_num [box122] <;> exact au) (by norm_num [box122] <;> exact gl) (by norm_num [box122] <;> exact gu) (by norm_num [box122] <;> exact jl) (by norm_num [box122] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price122))

private theorem cell123 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(3/4)) (gl : (543/500)≤g) (gu : g≤(1543/1000)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) (3/4) (7/10) 1 (169/200) (877/1250) 0 0 0 0 0 box123
    (by norm_num [box123] <;> exact al) (by norm_num [box123] <;> exact au) (by norm_num [box123] <;> exact gl) (by norm_num [box123] <;> exact gu) (by norm_num [box123] <;> exact jl) (by norm_num [box123] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell124 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤(7/8)) (gl : (543/500)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (3/4) (7/8) (2/5) 1 (203/250) (301/400) (17/20) (8847/10000) (563/2500) (897/625) (48223/10000) box124
    (by norm_num [box124] <;> exact al) (by norm_num [box124] <;> exact au) (by norm_num [box124] <;> exact gl) (by norm_num [box124] <;> exact gu) (by norm_num [box124] <;> exact jl) (by norm_num [box124] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price124⟩))

private theorem cell125 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/8)≤a) (au : a≤(469/500)) (gl : (543/500)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/8) (469/500) (2/5) 1 (393/500) (8101/10000) (17/20) (8217/10000) (117/625) (954/625) (14503/2500) box125
    (by norm_num [box125] <;> exact al) (by norm_num [box125] <;> exact au) (by norm_num [box125] <;> exact gl) (by norm_num [box125] <;> exact gu) (by norm_num [box125] <;> exact jl) (by norm_num [box125] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price125⟩))

private theorem cell126 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (469/500)≤a) (au : a≤1) (gl : (543/500)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (469/500) 1 (2/5) 1 (759/1000) (993/1250) 0 0 0 0 0 box126
    (by norm_num [box126] <;> exact al) (by norm_num [box126] <;> exact au) (by norm_num [box126] <;> exact gl) (by norm_num [box126] <;> exact gu) (by norm_num [box126] <;> exact jl) (by norm_num [box126] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell127 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤(7/8)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (3/4) (7/8) (2/5) (7/10) (803/1000) (1493/2000) (17/20) (1937/2000) (2731/10000) (7469/5000) (963/200) box127
    (by norm_num [box127] <;> exact al) (by norm_num [box127] <;> exact au) (by norm_num [box127] <;> exact gl) (by norm_num [box127] <;> exact gu) (by norm_num [box127] <;> exact jl) (by norm_num [box127] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price127⟩))

private theorem cell128 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/8)≤a) (au : a≤1) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (7/8) 1 (2/5) (7/10) (3/4) (7149/10000) (17/20) (1189/1250) (1317/5000) (7693/5000) (12481/2500) box128
    (by norm_num [box128] <;> exact al) (by norm_num [box128] <;> exact au) (by norm_num [box128] <;> exact gl) (by norm_num [box128] <;> exact gu) (by norm_num [box128] <;> exact jl) (by norm_num [box128] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price128⟩))

private theorem cell129 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤(7/8)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (3/4) (7/8) (2/5) (7/10) (159/200) (7407/10000) 0 0 0 0 0 box129
    (by norm_num [box129] <;> exact al) (by norm_num [box129] <;> exact au) (by norm_num [box129] <;> exact gl) (by norm_num [box129] <;> exact gu) (by norm_num [box129] <;> exact jl) (by norm_num [box129] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price129))

private theorem cell130 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/8)≤a) (au : a≤1) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (7/8) 1 (2/5) (7/10) (371/500) (1771/2500) 0 0 0 0 0 box130
    (by norm_num [box130] <;> exact al) (by norm_num [box130] <;> exact au) (by norm_num [box130] <;> exact gl) (by norm_num [box130] <;> exact gu) (by norm_num [box130] <;> exact jl) (by norm_num [box130] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price130))

private theorem cell131 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (3/4)≤a) (au : a≤1) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (3/4) 1 (7/10) 1 (371/500) (3283/5000) 0 0 0 0 0 box131
    (by norm_num [box131] <;> exact al) (by norm_num [box131] <;> exact au) (by norm_num [box131] <;> exact gl) (by norm_num [box131] <;> exact gu) (by norm_num [box131] <;> exact jl) (by norm_num [box131] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell132 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(11/10)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (2/5)≤j) (ju : j≤(19/40)) : CellResult a X g j :=
  ofCell s var joint 1 (11/10) (2/5) (19/40) (29/40) (3627/5000) 0 0 0 0 0 box132
    (by norm_num [box132] <;> exact al) (by norm_num [box132] <;> exact au) (by norm_num [box132] <;> exact gl) (by norm_num [box132] <;> exact gu) (by norm_num [box132] <;> exact jl) (by norm_num [box132] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell133 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/10)≤a) (au : a≤(6/5)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (2/5)≤j) (ju : j≤(19/40)) : CellResult a X g j :=
  ofCell s var joint (11/10) (6/5) (2/5) (19/40) (683/1000) (139/200) 0 0 0 0 0 box133
    (by norm_num [box133] <;> exact al) (by norm_num [box133] <;> exact au) (by norm_num [box133] <;> exact gl) (by norm_num [box133] <;> exact gu) (by norm_num [box133] <;> exact jl) (by norm_num [box133] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell134 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (2/5)≤j) (ju : j≤(19/40)) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (2/5) (19/40) (643/1000) (6633/10000) 0 0 0 0 0 box134
    (by norm_num [box134] <;> exact al) (by norm_num [box134] <;> exact au) (by norm_num [box134] <;> exact gl) (by norm_num [box134] <;> exact gu) (by norm_num [box134] <;> exact jl) (by norm_num [box134] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell135 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (2/5)≤j) (ju : j≤(19/40)) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (2/5) (19/40) (607/1000) (1263/2000) 0 0 0 0 0 box135
    (by norm_num [box135] <;> exact al) (by norm_num [box135] <;> exact au) (by norm_num [box135] <;> exact gl) (by norm_num [box135] <;> exact gu) (by norm_num [box135] <;> exact jl) (by norm_num [box135] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell136 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (19/40) (11/20) (607/1000) (5229/10000) 0 0 0 0 0 box136
    (by norm_num [box136] <;> exact al) (by norm_num [box136] <;> exact au) (by norm_num [box136] <;> exact gl) (by norm_num [box136] <;> exact gu) (by norm_num [box136] <;> exact jl) (by norm_num [box136] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell137 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(11/10)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint 1 (11/10) (2/5) (11/20) (179/250) (3583/5000) (17/20) (8651/10000) (267/1250) (3951/2500) (28113/5000) box137
    (by norm_num [box137] <;> exact al) (by norm_num [box137] <;> exact au) (by norm_num [box137] <;> exact gl) (by norm_num [box137] <;> exact gu) (by norm_num [box137] <;> exact jl) (by norm_num [box137] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price137⟩))

private theorem cell138 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/10)≤a) (au : a≤(6/5)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (11/10) (6/5) (2/5) (11/20) (27/40) (343/500) (17/20) (1723/2000) (1057/5000) (15857/10000) (56811/10000) box138
    (by norm_num [box138] <;> exact al) (by norm_num [box138] <;> exact au) (by norm_num [box138] <;> exact gl) (by norm_num [box138] <;> exact gu) (by norm_num [box138] <;> exact jl) (by norm_num [box138] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price138⟩))

private theorem cell139 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(5/4)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (6/5) (5/4) (2/5) (11/20) (131/200) (1447/2000) 0 0 0 0 0 box139
    (by norm_num [box139] <;> exact al) (by norm_num [box139] <;> exact au) (by norm_num [box139] <;> exact gl) (by norm_num [box139] <;> exact gu) (by norm_num [box139] <;> exact jl) (by norm_num [box139] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell140 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/4)≤a) (au : a≤(13/10)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (5/4) (13/10) (2/5) (11/20) (159/250) (7029/10000) 0 0 0 0 0 box140
    (by norm_num [box140] <;> exact al) (by norm_num [box140] <;> exact au) (by norm_num [box140] <;> exact gl) (by norm_num [box140] <;> exact gu) (by norm_num [box140] <;> exact jl) (by norm_num [box140] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell141 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (2/5) (11/20) (617/1000) (273/400) 0 0 0 0 0 box141
    (by norm_num [box141] <;> exact al) (by norm_num [box141] <;> exact au) (by norm_num [box141] <;> exact gl) (by norm_num [box141] <;> exact gu) (by norm_num [box141] <;> exact jl) (by norm_num [box141] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell142 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (2/5) (11/20) (3/5) (53/80) 0 0 0 0 0 box142
    (by norm_num [box142] <;> exact al) (by norm_num [box142] <;> exact au) (by norm_num [box142] <;> exact gl) (by norm_num [box142] <;> exact gu) (by norm_num [box142] <;> exact jl) (by norm_num [box142] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell143 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (543/500)≤g) (gu : g≤(263/200)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (11/20) (7/10) (3/5) (5231/10000) 0 0 0 0 0 box143
    (by norm_num [box143] <;> exact al) (by norm_num [box143] <;> exact au) (by norm_num [box143] <;> exact gl) (by norm_num [box143] <;> exact gu) (by norm_num [box143] <;> exact jl) (by norm_num [box143] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell144 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (543/500)≤g) (gu : g≤(263/200)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (7/10) 1 (3/5) (332/625) 0 0 0 0 0 box144
    (by norm_num [box144] <;> exact al) (by norm_num [box144] <;> exact au) (by norm_num [box144] <;> exact gl) (by norm_num [box144] <;> exact gu) (by norm_num [box144] <;> exact jl) (by norm_num [box144] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell145 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(21/20)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint 1 (21/20) (2/5) (11/20) (729/1000) (7861/10000) (17/20) (429/500) (2093/10000) (2131/1250) (15707/2500) box145
    (by norm_num [box145] <;> exact al) (by norm_num [box145] <;> exact au) (by norm_num [box145] <;> exact gl) (by norm_num [box145] <;> exact gu) (by norm_num [box145] <;> exact jl) (by norm_num [box145] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price145⟩))

private theorem cell146 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (21/20)≤a) (au : a≤(11/10)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (21/20) (11/10) (2/5) (11/20) (177/250) (7683/10000) (17/20) (8563/10000) (2083/10000) (8537/5000) (6313/1000) box146
    (by norm_num [box146] <;> exact al) (by norm_num [box146] <;> exact au) (by norm_num [box146] <;> exact gl) (by norm_num [box146] <;> exact gu) (by norm_num [box146] <;> exact jl) (by norm_num [box146] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price146⟩))

private theorem cell147 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/10)≤a) (au : a≤(23/20)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (11/10) (23/20) (2/5) (11/20) (687/1000) (3747/5000) (17/20) (8563/10000) (2083/10000) (8537/5000) (6313/1000) box147
    (by norm_num [box147] <;> exact al) (by norm_num [box147] <;> exact au) (by norm_num [box147] <;> exact gl) (by norm_num [box147] <;> exact gu) (by norm_num [box147] <;> exact jl) (by norm_num [box147] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price147⟩))

private theorem cell148 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (23/20)≤a) (au : a≤(6/5)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (23/20) (6/5) (2/5) (11/20) (667/1000) (7299/10000) (17/20) (4299/5000) (263/1250) (8511/5000) (25/4) box148
    (by norm_num [box148] <;> exact al) (by norm_num [box148] <;> exact au) (by norm_num [box148] <;> exact gl) (by norm_num [box148] <;> exact gu) (by norm_num [box148] <;> exact jl) (by norm_num [box148] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price148⟩))

private theorem cell149 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(21/20)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint 1 (21/20) (2/5) (11/20) (721/1000) (3867/5000) (17/20) (9323/10000) (158/625) (3387/2000) (28263/5000) box149
    (by norm_num [box149] <;> exact al) (by norm_num [box149] <;> exact au) (by norm_num [box149] <;> exact gl) (by norm_num [box149] <;> exact gu) (by norm_num [box149] <;> exact jl) (by norm_num [box149] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price149⟩))

private theorem cell150 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (21/20)≤a) (au : a≤(11/10)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (21/20) (11/10) (2/5) (11/20) (7/10) (3777/5000) (17/20) (1861/2000) (2517/10000) (16973/10000) (56773/10000) box150
    (by norm_num [box150] <;> exact al) (by norm_num [box150] <;> exact au) (by norm_num [box150] <;> exact gl) (by norm_num [box150] <;> exact gu) (by norm_num [box150] <;> exact jl) (by norm_num [box150] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price150⟩))

private theorem cell151 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/10)≤a) (au : a≤(23/20)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (11/10) (23/20) (2/5) (11/20) (679/1000) (7367/10000) (17/20) (1861/2000) (2517/10000) (16973/10000) (56773/10000) box151
    (by norm_num [box151] <;> exact al) (by norm_num [box151] <;> exact au) (by norm_num [box151] <;> exact gl) (by norm_num [box151] <;> exact gu) (by norm_num [box151] <;> exact jl) (by norm_num [box151] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price151⟩))

private theorem cell152 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (23/20)≤a) (au : a≤(6/5)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (23/20) (6/5) (2/5) (11/20) (33/50) (287/400) (17/20) (4671/5000) (1269/5000) (16897/10000) (3519/625) box152
    (by norm_num [box152] <;> exact al) (by norm_num [box152] <;> exact au) (by norm_num [box152] <;> exact gl) (by norm_num [box152] <;> exact gu) (by norm_num [box152] <;> exact jl) (by norm_num [box152] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price152⟩))

private theorem cell153 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (11/20) (7/10) (33/50) (1569/2500) 0 0 0 0 0 box153
    (by norm_num [box153] <;> exact al) (by norm_num [box153] <;> exact au) (by norm_num [box153] <;> exact gl) (by norm_num [box153] <;> exact gu) (by norm_num [box153] <;> exact jl) (by norm_num [box153] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell154 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(49/40)) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (6/5) (49/40) (2/5) (7/10) (13/20) (3719/5000) (17/20) (8919/10000) (1147/5000) (8263/5000) (57323/10000) box154
    (by norm_num [box154] <;> exact al) (by norm_num [box154] <;> exact au) (by norm_num [box154] <;> exact gl) (by norm_num [box154] <;> exact gu) (by norm_num [box154] <;> exact jl) (by norm_num [box154] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price154⟩))

private theorem cell155 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (49/40)≤a) (au : a≤(5/4)) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (49/40) (5/4) (2/5) (7/10) (16/25) (7319/10000) (17/20) (1791/2000) (463/2000) (8233/5000) (56803/10000) box155
    (by norm_num [box155] <;> exact al) (by norm_num [box155] <;> exact au) (by norm_num [box155] <;> exact gl) (by norm_num [box155] <;> exact gu) (by norm_num [box155] <;> exact jl) (by norm_num [box155] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price155⟩))

private theorem cell156 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/4)≤a) (au : a≤(13/10)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (5/4) (13/10) (2/5) (7/10) (629/1000) (6901/10000) (17/20) (8739/10000) (547/2500) (1681/1000) (601/100) box156
    (by norm_num [box156] <;> exact al) (by norm_num [box156] <;> exact au) (by norm_num [box156] <;> exact gl) (by norm_num [box156] <;> exact gu) (by norm_num [box156] <;> exact jl) (by norm_num [box156] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price156⟩))

private theorem cell157 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/4)≤a) (au : a≤(13/10)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (5/4) (13/10) (2/5) (7/10) (311/500) (6787/10000) 0 0 0 0 0 box157
    (by norm_num [box157] <;> exact al) (by norm_num [box157] <;> exact au) (by norm_num [box157] <;> exact gl) (by norm_num [box157] <;> exact gu) (by norm_num [box157] <;> exact jl) (by norm_num [box157] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price157))

private theorem cell158 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (2/5) (7/10) (61/100) (1341/2000) (17/20) (1773/2000) (2263/10000) (8307/5000) (14527/2500) box158
    (by norm_num [box158] <;> exact al) (by norm_num [box158] <;> exact au) (by norm_num [box158] <;> exact gl) (by norm_num [box158] <;> exact gu) (by norm_num [box158] <;> exact jl) (by norm_num [box158] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price158⟩))

private theorem cell159 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (2/5) (7/10) (151/250) (1319/2000) 0 0 0 0 0 box159
    (by norm_num [box159] <;> exact al) (by norm_num [box159] <;> exact au) (by norm_num [box159] <;> exact gl) (by norm_num [box159] <;> exact gu) (by norm_num [box159] <;> exact jl) (by norm_num [box159] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price159))

private theorem cell160 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(11/8)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (27/20) (11/8) (2/5) (7/10) (301/500) (1377/2000) (17/20) (8493/10000) (2041/10000) (8587/5000) (64429/10000) box160
    (by norm_num [box160] <;> exact al) (by norm_num [box160] <;> exact au) (by norm_num [box160] <;> exact gl) (by norm_num [box160] <;> exact gu) (by norm_num [box160] <;> exact jl) (by norm_num [box160] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price160⟩))

private theorem cell161 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/8)≤a) (au : a≤(7/5)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (11/8) (7/5) (2/5) (7/10) (593/1000) (677/1000) (17/20) (1709/2000) (259/1250) (17099/10000) (12693/2000) box161
    (by norm_num [box161] <;> exact al) (by norm_num [box161] <;> exact au) (by norm_num [box161] <;> exact gl) (by norm_num [box161] <;> exact gu) (by norm_num [box161] <;> exact jl) (by norm_num [box161] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price161⟩))

private theorem cell162 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (2/5)≤j) (ju : j≤(19/40)) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (2/5) (19/40) (587/1000) (801/1250) 0 0 0 0 0 box162
    (by norm_num [box162] <;> exact al) (by norm_num [box162] <;> exact au) (by norm_num [box162] <;> exact gl) (by norm_num [box162] <;> exact gu) (by norm_num [box162] <;> exact jl) (by norm_num [box162] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price162))

private theorem cell163 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (19/40)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (19/40) (11/20) (587/1000) (1659/2500) 0 0 0 0 0 box163
    (by norm_num [box163] <;> exact al) (by norm_num [box163] <;> exact au) (by norm_num [box163] <;> exact gl) (by norm_num [box163] <;> exact gu) (by norm_num [box163] <;> exact jl) (by norm_num [box163] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell164 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (11/20) (7/10) (587/1000) (6957/10000) 0 0 0 0 0 box164
    (by norm_num [box164] <;> exact al) (by norm_num [box164] <;> exact au) (by norm_num [box164] <;> exact gl) (by norm_num [box164] <;> exact gu) (by norm_num [box164] <;> exact jl) (by norm_num [box164] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell165 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (263/200)≤g) (gu : g≤(1543/1000)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (7/10) 1 (587/1000) (1309/2500) 0 0 0 0 0 box165
    (by norm_num [box165] <;> exact al) (by norm_num [box165] <;> exact au) (by norm_num [box165] <;> exact gl) (by norm_num [box165] <;> exact gu) (by norm_num [box165] <;> exact jl) (by norm_num [box165] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell166 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(19/20)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (1/2) (19/20) (2/5) (11/20) (187/250) (5743/10000) 0 0 0 0 0 box166
    (by norm_num [box166] <;> exact al) (by norm_num [box166] <;> exact au) (by norm_num [box166] <;> exact gl) (by norm_num [box166] <;> exact gu) (by norm_num [box166] <;> exact jl) (by norm_num [box166] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price166))

private theorem cell167 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(29/40)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1/2) (29/40) (11/20) (7/10) (21/25) (7077/10000) 0 0 0 0 0 box167
    (by norm_num [box167] <;> exact al) (by norm_num [box167] <;> exact au) (by norm_num [box167] <;> exact gl) (by norm_num [box167] <;> exact gu) (by norm_num [box167] <;> exact jl) (by norm_num [box167] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price167))

private theorem cell168 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/40)≤a) (au : a≤(781/1000)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (29/40) (781/1000) (11/20) (7/10) (409/500) (8551/10000) 0 0 0 0 0 box168
    (by norm_num [box168] <;> exact al) (by norm_num [box168] <;> exact au) (by norm_num [box168] <;> exact gl) (by norm_num [box168] <;> exact gu) (by norm_num [box168] <;> exact jl) (by norm_num [box168] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price168))

private theorem cell169 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (781/1000)≤a) (au : a≤(837/1000)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (781/1000) (837/1000) (11/20) (7/10) (159/200) (8453/10000) 0 0 0 0 0 box169
    (by norm_num [box169] <;> exact al) (by norm_num [box169] <;> exact au) (by norm_num [box169] <;> exact gl) (by norm_num [box169] <;> exact gu) (by norm_num [box169] <;> exact jl) (by norm_num [box169] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price169))

private theorem cell170 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (837/1000)≤a) (au : a≤(447/500)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (837/1000) (447/500) (11/20) (7/10) (771/1000) (4159/5000) 0 0 0 0 0 box170
    (by norm_num [box170] <;> exact al) (by norm_num [box170] <;> exact au) (by norm_num [box170] <;> exact gl) (by norm_num [box170] <;> exact gu) (by norm_num [box170] <;> exact jl) (by norm_num [box170] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell171 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (447/500)≤a) (au : a≤(19/20)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (447/500) (19/20) (11/20) (7/10) (187/250) (513/625) 0 0 0 0 0 box171
    (by norm_num [box171] <;> exact al) (by norm_num [box171] <;> exact au) (by norm_num [box171] <;> exact gl) (by norm_num [box171] <;> exact gu) (by norm_num [box171] <;> exact jl) (by norm_num [box171] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell172 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(19/20)) (gl : (443/250)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1/2) (19/20) (2/5) (7/10) (733/1000) (5693/10000) 0 0 0 0 0 box172
    (by norm_num [box172] <;> exact al) (by norm_num [box172] <;> exact au) (by norm_num [box172] <;> exact gl) (by norm_num [box172] <;> exact gu) (by norm_num [box172] <;> exact jl) (by norm_num [box172] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price172))

private theorem cell173 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(19/20)) (gl : (1543/1000)≤g) (gu : g≤2) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) (19/20) (7/10) 1 (733/1000) (23/40) 0 0 0 0 0 box173
    (by norm_num [box173] <;> exact al) (by norm_num [box173] <;> exact au) (by norm_num [box173] <;> exact gl) (by norm_num [box173] <;> exact gu) (by norm_num [box173] <;> exact jl) (by norm_num [box173] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell174 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤(1007/1000)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (19/20) (1007/1000) (2/5) (7/10) (731/1000) (7667/10000) 0 0 0 0 0 box174
    (by norm_num [box174] <;> exact al) (by norm_num [box174] <;> exact au) (by norm_num [box174] <;> exact gl) (by norm_num [box174] <;> exact gu) (by norm_num [box174] <;> exact jl) (by norm_num [box174] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price174))

private theorem cell175 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1007/1000)≤a) (au : a≤(1063/1000)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1007/1000) (1063/1000) (2/5) (7/10) (177/250) (7491/10000) 0 0 0 0 0 box175
    (by norm_num [box175] <;> exact al) (by norm_num [box175] <;> exact au) (by norm_num [box175] <;> exact gl) (by norm_num [box175] <;> exact gu) (by norm_num [box175] <;> exact jl) (by norm_num [box175] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price175))

private theorem cell176 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1063/1000)≤a) (au : a≤(1119/1000)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1063/1000) (1119/1000) (2/5) (7/10) (137/200) (7293/10000) 0 0 0 0 0 box176
    (by norm_num [box176] <;> exact al) (by norm_num [box176] <;> exact au) (by norm_num [box176] <;> exact gl) (by norm_num [box176] <;> exact gu) (by norm_num [box176] <;> exact jl) (by norm_num [box176] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price176))

private theorem cell177 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1119/1000)≤a) (au : a≤(47/40)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1119/1000) (47/40) (2/5) (7/10) (331/500) (443/625) 0 0 0 0 0 box177
    (by norm_num [box177] <;> exact al) (by norm_num [box177] <;> exact au) (by norm_num [box177] <;> exact gl) (by norm_num [box177] <;> exact gu) (by norm_num [box177] <;> exact jl) (by norm_num [box177] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price177))

private theorem cell178 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤(1063/1000)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (19/20) (1063/1000) (2/5) (7/10) (7/10) (1717/2500) 0 0 0 0 0 box178
    (by norm_num [box178] <;> exact al) (by norm_num [box178] <;> exact au) (by norm_num [box178] <;> exact gl) (by norm_num [box178] <;> exact gu) (by norm_num [box178] <;> exact jl) (by norm_num [box178] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price178))

private theorem cell179 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1063/1000)≤a) (au : a≤(1119/1000)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1063/1000) (1119/1000) (2/5) (7/10) (677/1000) (899/1250) 0 0 0 0 0 box179
    (by norm_num [box179] <;> exact al) (by norm_num [box179] <;> exact au) (by norm_num [box179] <;> exact gl) (by norm_num [box179] <;> exact gu) (by norm_num [box179] <;> exact jl) (by norm_num [box179] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price179))

private theorem cell180 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1119/1000)≤a) (au : a≤(47/40)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1119/1000) (47/40) (2/5) (7/10) (131/200) (6989/10000) 0 0 0 0 0 box180
    (by norm_num [box180] <;> exact al) (by norm_num [box180] <;> exact au) (by norm_num [box180] <;> exact gl) (by norm_num [box180] <;> exact gu) (by norm_num [box180] <;> exact jl) (by norm_num [box180] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price180))

private theorem cell181 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤(47/40)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (19/20) (47/40) (7/10) 1 (131/200) (3123/5000) 0 0 0 0 0 box181
    (by norm_num [box181] <;> exact al) (by norm_num [box181] <;> exact au) (by norm_num [box181] <;> exact gl) (by norm_num [box181] <;> exact gu) (by norm_num [box181] <;> exact jl) (by norm_num [box181] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell182 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(154/125)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (47/40) (154/125) (2/5) (11/20) (16/25) (1717/2500) 0 0 0 0 0 box182
    (by norm_num [box182] <;> exact al) (by norm_num [box182] <;> exact au) (by norm_num [box182] <;> exact gl) (by norm_num [box182] <;> exact gu) (by norm_num [box182] <;> exact jl) (by norm_num [box182] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price182))

private theorem cell183 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(154/125)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (47/40) (154/125) (2/5) (11/20) (317/500) (1693/2500) 0 0 0 0 0 box183
    (by norm_num [box183] <;> exact al) (by norm_num [box183] <;> exact au) (by norm_num [box183] <;> exact gl) (by norm_num [box183] <;> exact gu) (by norm_num [box183] <;> exact jl) (by norm_num [box183] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price183))

private theorem cell184 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(154/125)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (47/40) (154/125) (11/20) (7/10) (317/500) (181/250) 0 0 0 0 0 box184
    (by norm_num [box184] <;> exact al) (by norm_num [box184] <;> exact au) (by norm_num [box184] <;> exact gl) (by norm_num [box184] <;> exact gu) (by norm_num [box184] <;> exact jl) (by norm_num [box184] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell185 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (154/125)≤a) (au : a≤(161/125)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (154/125) (161/125) (2/5) (11/20) (619/1000) (6671/10000) 0 0 0 0 0 box185
    (by norm_num [box185] <;> exact al) (by norm_num [box185] <;> exact au) (by norm_num [box185] <;> exact gl) (by norm_num [box185] <;> exact gu) (by norm_num [box185] <;> exact jl) (by norm_num [box185] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price185))

private theorem cell186 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (154/125)≤a) (au : a≤(161/125)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (154/125) (161/125) (2/5) (11/20) (613/1000) (3289/5000) 0 0 0 0 0 box186
    (by norm_num [box186] <;> exact al) (by norm_num [box186] <;> exact au) (by norm_num [box186] <;> exact gl) (by norm_num [box186] <;> exact gu) (by norm_num [box186] <;> exact jl) (by norm_num [box186] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price186))

private theorem cell187 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (154/125)≤a) (au : a≤(161/125)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (154/125) (161/125) (11/20) (7/10) (613/1000) (703/1000) 0 0 0 0 0 box187
    (by norm_num [box187] <;> exact al) (by norm_num [box187] <;> exact au) (by norm_num [box187] <;> exact gl) (by norm_num [box187] <;> exact gu) (by norm_num [box187] <;> exact jl) (by norm_num [box187] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell188 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (161/125)≤a) (au : a≤(329/250)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (161/125) (329/250) (2/5) (11/20) (609/1000) (6839/10000) 0 0 0 0 0 box188
    (by norm_num [box188] <;> exact al) (by norm_num [box188] <;> exact au) (by norm_num [box188] <;> exact gl) (by norm_num [box188] <;> exact gu) (by norm_num [box188] <;> exact jl) (by norm_num [box188] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price188))

private theorem cell189 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (329/250)≤a) (au : a≤(168/125)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (329/250) (168/125) (2/5) (11/20) (3/5) (84/125) 0 0 0 0 0 box189
    (by norm_num [box189] <;> exact al) (by norm_num [box189] <;> exact au) (by norm_num [box189] <;> exact gl) (by norm_num [box189] <;> exact gu) (by norm_num [box189] <;> exact jl) (by norm_num [box189] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price189))

private theorem cell190 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (161/125)≤a) (au : a≤(168/125)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (161/125) (168/125) (2/5) (11/20) (297/500) (3189/5000) 0 0 0 0 0 box190
    (by norm_num [box190] <;> exact al) (by norm_num [box190] <;> exact au) (by norm_num [box190] <;> exact gl) (by norm_num [box190] <;> exact gu) (by norm_num [box190] <;> exact jl) (by norm_num [box190] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price190))

private theorem cell191 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (161/125)≤a) (au : a≤(168/125)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (161/125) (168/125) (11/20) (7/10) (297/500) (6803/10000) 0 0 0 0 0 box191
    (by norm_num [box191] <;> exact al) (by norm_num [box191] <;> exact au) (by norm_num [box191] <;> exact gl) (by norm_num [box191] <;> exact gu) (by norm_num [box191] <;> exact jl) (by norm_num [box191] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell192 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(343/250)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (168/125) (343/250) (2/5) (11/20) (59/100) (1651/2500) 0 0 0 0 0 box192
    (by norm_num [box192] <;> exact al) (by norm_num [box192] <;> exact au) (by norm_num [box192] <;> exact gl) (by norm_num [box192] <;> exact gu) (by norm_num [box192] <;> exact jl) (by norm_num [box192] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price192))

private theorem cell193 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (343/250)≤a) (au : a≤(7/5)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (343/250) (7/5) (2/5) (11/20) (581/1000) (6489/10000) 0 0 0 0 0 box193
    (by norm_num [box193] <;> exact al) (by norm_num [box193] <;> exact au) (by norm_num [box193] <;> exact gl) (by norm_num [box193] <;> exact gu) (by norm_num [box193] <;> exact jl) (by norm_num [box193] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price193))

private theorem cell194 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(7/5)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (168/125) (7/5) (2/5) (11/20) (23/40) (773/1250) 0 0 0 0 0 box194
    (by norm_num [box194] <;> exact al) (by norm_num [box194] <;> exact au) (by norm_num [box194] <;> exact gl) (by norm_num [box194] <;> exact gu) (by norm_num [box194] <;> exact jl) (by norm_num [box194] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price194))

private theorem cell195 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(7/5)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (168/125) (7/5) (11/20) (7/10) (23/40) (329/500) 0 0 0 0 0 box195
    (by norm_num [box195] <;> exact al) (by norm_num [box195] <;> exact au) (by norm_num [box195] <;> exact gl) (by norm_num [box195] <;> exact gu) (by norm_num [box195] <;> exact jl) (by norm_num [box195] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell196 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(7/5)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (47/40) (7/5) (7/10) 1 (23/40) (5743/10000) 0 0 0 0 0 box196
    (by norm_num [box196] <;> exact al) (by norm_num [box196] <;> exact au) (by norm_num [box196] <;> exact gl) (by norm_num [box196] <;> exact gu) (by norm_num [box196] <;> exact jl) (by norm_num [box196] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell197 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤(1007/1000)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (19/20) (1007/1000) (2/5) (7/10) (179/250) (3739/5000) 0 0 0 0 0 box197
    (by norm_num [box197] <;> exact al) (by norm_num [box197] <;> exact au) (by norm_num [box197] <;> exact gl) (by norm_num [box197] <;> exact gu) (by norm_num [box197] <;> exact jl) (by norm_num [box197] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price197))

private theorem cell198 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1007/1000)≤a) (au : a≤(1063/1000)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1007/1000) (1063/1000) (2/5) (7/10) (693/1000) (456/625) 0 0 0 0 0 box198
    (by norm_num [box198] <;> exact al) (by norm_num [box198] <;> exact au) (by norm_num [box198] <;> exact gl) (by norm_num [box198] <;> exact gu) (by norm_num [box198] <;> exact jl) (by norm_num [box198] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price198))

private theorem cell199 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1063/1000)≤a) (au : a≤(1119/1000)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1063/1000) (1119/1000) (2/5) (7/10) (671/1000) (3549/5000) 0 0 0 0 0 box199
    (by norm_num [box199] <;> exact al) (by norm_num [box199] <;> exact au) (by norm_num [box199] <;> exact gl) (by norm_num [box199] <;> exact gu) (by norm_num [box199] <;> exact jl) (by norm_num [box199] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price199))

private theorem cell200 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1119/1000)≤a) (au : a≤(47/40)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (1119/1000) (47/40) (2/5) (7/10) (649/1000) (431/625) 0 0 0 0 0 box200
    (by norm_num [box200] <;> exact al) (by norm_num [box200] <;> exact au) (by norm_num [box200] <;> exact gl) (by norm_num [box200] <;> exact gu) (by norm_num [box200] <;> exact jl) (by norm_num [box200] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price200))

private theorem cell201 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤(47/40)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (19/20) (47/40) (7/10) 1 (649/1000) (6193/10000) 0 0 0 0 0 box201
    (by norm_num [box201] <;> exact al) (by norm_num [box201] <;> exact au) (by norm_num [box201] <;> exact gl) (by norm_num [box201] <;> exact gu) (by norm_num [box201] <;> exact jl) (by norm_num [box201] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell202 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (19/20)≤a) (au : a≤(1063/1000)) (gl : (943/500)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (19/20) (1063/1000) (2/5) 1 (343/500) (6743/10000) 0 0 0 0 0 box202
    (by norm_num [box202] <;> exact al) (by norm_num [box202] <;> exact au) (by norm_num [box202] <;> exact gl) (by norm_num [box202] <;> exact gu) (by norm_num [box202] <;> exact jl) (by norm_num [box202] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price202))

private theorem cell203 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1063/1000)≤a) (au : a≤(1119/1000)) (gl : (943/500)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1063/1000) (1119/1000) (2/5) 1 (83/125) (701/1000) 0 0 0 0 0 box203
    (by norm_num [box203] <;> exact al) (by norm_num [box203] <;> exact au) (by norm_num [box203] <;> exact gl) (by norm_num [box203] <;> exact gu) (by norm_num [box203] <;> exact jl) (by norm_num [box203] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price203))

private theorem cell204 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1119/1000)≤a) (au : a≤(47/40)) (gl : (943/500)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1119/1000) (47/40) (2/5) 1 (321/500) (681/1000) 0 0 0 0 0 box204
    (by norm_num [box204] <;> exact al) (by norm_num [box204] <;> exact au) (by norm_num [box204] <;> exact gl) (by norm_num [box204] <;> exact gu) (by norm_num [box204] <;> exact jl) (by norm_num [box204] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price204))

private theorem cell205 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(154/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (47/40) (154/125) (2/5) (11/20) (621/1000) (6599/10000) 0 0 0 0 0 box205
    (by norm_num [box205] <;> exact al) (by norm_num [box205] <;> exact au) (by norm_num [box205] <;> exact gl) (by norm_num [box205] <;> exact gu) (by norm_num [box205] <;> exact jl) (by norm_num [box205] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price205))

private theorem cell206 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(154/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (47/40) (154/125) (11/20) (7/10) (621/1000) (6981/10000) 0 0 0 0 0 box206
    (by norm_num [box206] <;> exact al) (by norm_num [box206] <;> exact au) (by norm_num [box206] <;> exact gl) (by norm_num [box206] <;> exact gu) (by norm_num [box206] <;> exact jl) (by norm_num [box206] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price206))

private theorem cell207 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (47/40)≤a) (au : a≤(154/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (47/40) (154/125) (7/10) 1 (621/1000) (77/100) 0 0 0 0 0 box207
    (by norm_num [box207] <;> exact al) (by norm_num [box207] <;> exact au) (by norm_num [box207] <;> exact gl) (by norm_num [box207] <;> exact gu) (by norm_num [box207] <;> exact jl) (by norm_num [box207] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell208 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (154/125)≤a) (au : a≤(161/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (154/125) (161/125) (2/5) (11/20) (601/1000) (6409/10000) 0 0 0 0 0 box208
    (by norm_num [box208] <;> exact al) (by norm_num [box208] <;> exact au) (by norm_num [box208] <;> exact gl) (by norm_num [box208] <;> exact gu) (by norm_num [box208] <;> exact jl) (by norm_num [box208] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price208))

private theorem cell209 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (154/125)≤a) (au : a≤(161/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (154/125) (161/125) (11/20) (7/10) (601/1000) (6779/10000) 0 0 0 0 0 box209
    (by norm_num [box209] <;> exact al) (by norm_num [box209] <;> exact au) (by norm_num [box209] <;> exact gl) (by norm_num [box209] <;> exact gu) (by norm_num [box209] <;> exact jl) (by norm_num [box209] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price209))

private theorem cell210 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (154/125)≤a) (au : a≤(161/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (154/125) (161/125) (7/10) 1 (601/1000) (7463/10000) 0 0 0 0 0 box210
    (by norm_num [box210] <;> exact al) (by norm_num [box210] <;> exact au) (by norm_num [box210] <;> exact gl) (by norm_num [box210] <;> exact gu) (by norm_num [box210] <;> exact jl) (by norm_num [box210] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell211 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (161/125)≤a) (au : a≤(168/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (161/125) (168/125) (2/5) (11/20) (291/500) (1243/2000) 0 0 0 0 0 box211
    (by norm_num [box211] <;> exact al) (by norm_num [box211] <;> exact au) (by norm_num [box211] <;> exact gl) (by norm_num [box211] <;> exact gu) (by norm_num [box211] <;> exact jl) (by norm_num [box211] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price211))

private theorem cell212 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (161/125)≤a) (au : a≤(329/250)) (gl : (443/250)≤g) (gu : g≤2) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (161/125) (329/250) (11/20) (7/10) (74/125) (7027/10000) 0 0 0 0 0 box212
    (by norm_num [box212] <;> exact al) (by norm_num [box212] <;> exact au) (by norm_num [box212] <;> exact gl) (by norm_num [box212] <;> exact gu) (by norm_num [box212] <;> exact jl) (by norm_num [box212] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price212))

private theorem cell213 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (329/250)≤a) (au : a≤(168/125)) (gl : (443/250)≤g) (gu : g≤2) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (329/250) (168/125) (11/20) (7/10) (291/500) (1379/2000) 0 0 0 0 0 box213
    (by norm_num [box213] <;> exact al) (by norm_num [box213] <;> exact au) (by norm_num [box213] <;> exact gl) (by norm_num [box213] <;> exact gu) (by norm_num [box213] <;> exact jl) (by norm_num [box213] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price213))

private theorem cell214 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(7/5)) (gl : (443/250)≤g) (gu : g≤2) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (168/125) (7/5) (2/5) (11/20) (141/250) (6027/10000) 0 0 0 0 0 box214
    (by norm_num [box214] <;> exact al) (by norm_num [box214] <;> exact au) (by norm_num [box214] <;> exact gl) (by norm_num [box214] <;> exact gu) (by norm_num [box214] <;> exact jl) (by norm_num [box214] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price214))

private theorem cell215 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(7/5)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (11/20)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (168/125) (7/5) (11/20) (5/8) (569/1000) (404/625) 0 0 0 0 0 box215
    (by norm_num [box215] <;> exact al) (by norm_num [box215] <;> exact au) (by norm_num [box215] <;> exact gl) (by norm_num [box215] <;> exact gu) (by norm_num [box215] <;> exact jl) (by norm_num [box215] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price215))

private theorem cell216 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(7/5)) (gl : (943/500)≤g) (gu : g≤2) (jl : (11/20)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (168/125) (7/5) (11/20) (5/8) (141/250) (6359/10000) 0 0 0 0 0 box216
    (by norm_num [box216] <;> exact al) (by norm_num [box216] <;> exact au) (by norm_num [box216] <;> exact gl) (by norm_num [box216] <;> exact gu) (by norm_num [box216] <;> exact jl) (by norm_num [box216] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price216))

private theorem cell217 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (168/125)≤a) (au : a≤(7/5)) (gl : (443/250)≤g) (gu : g≤2) (jl : (5/8)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (168/125) (7/5) (5/8) (7/10) (141/250) (1647/2500) 0 0 0 0 0 box217
    (by norm_num [box217] <;> exact al) (by norm_num [box217] <;> exact au) (by norm_num [box217] <;> exact gl) (by norm_num [box217] <;> exact gu) (by norm_num [box217] <;> exact jl) (by norm_num [box217] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell218 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (161/125)≤a) (au : a≤(7/5)) (gl : (443/250)≤g) (gu : g≤2) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (161/125) (7/5) (7/10) 1 (141/250) (1253/2000) 0 0 0 0 0 box218
    (by norm_num [box218] <;> exact al) (by norm_num [box218] <;> exact au) (by norm_num [box218] <;> exact gl) (by norm_num [box218] <;> exact gu) (by norm_num [box218] <;> exact jl) (by norm_num [box218] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell219 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (543/500)≤g) (gu : g≤(1201/1000)) (jl : (1/4)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (1/4) 1 (573/1000) (287/500) (17/20) (1871/2500) (703/5000) (1617/1000) (1931/250) box219
    (by norm_num [box219] <;> exact al) (by norm_num [box219] <;> exact au) (by norm_num [box219] <;> exact gl) (by norm_num [box219] <;> exact gu) (by norm_num [box219] <;> exact jl) (by norm_num [box219] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price219⟩))

private theorem cell220 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (1201/1000)≤g) (gu : g≤(263/200)) (jl : (1/4)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (1/4) 1 (567/1000) (5677/10000) (17/20) (2037/2500) (1829/10000) (2063/1250) (4104/625) box220
    (by norm_num [box220] <;> exact al) (by norm_num [box220] <;> exact au) (by norm_num [box220] <;> exact gl) (by norm_num [box220] <;> exact gu) (by norm_num [box220] <;> exact jl) (by norm_num [box220] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price220⟩))

private theorem cell221 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (263/200)≤g) (gu : g≤(343/250)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (1/4) (5/8) (141/250) (2823/5000) (17/20) (533/625) (1031/5000) (4281/2500) (63773/10000) box221
    (by norm_num [box221] <;> exact al) (by norm_num [box221] <;> exact au) (by norm_num [box221] <;> exact gl) (by norm_num [box221] <;> exact gu) (by norm_num [box221] <;> exact jl) (by norm_num [box221] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price221⟩))

private theorem cell222 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (343/250)≤g) (gu : g≤(1429/1000)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (1/4) (5/8) (561/1000) (5617/10000) 0 0 0 0 0 box222
    (by norm_num [box222] <;> exact al) (by norm_num [box222] <;> exact au) (by norm_num [box222] <;> exact gl) (by norm_num [box222] <;> exact gu) (by norm_num [box222] <;> exact jl) (by norm_num [box222] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price222))

private theorem cell223 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (263/200)≤g) (gu : g≤(1429/1000)) (jl : (5/8)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (5/8) 1 (561/1000) (1593/2500) 0 0 0 0 0 box223
    (by norm_num [box223] <;> exact al) (by norm_num [box223] <;> exact au) (by norm_num [box223] <;> exact gl) (by norm_num [box223] <;> exact gu) (by norm_num [box223] <;> exact jl) (by norm_num [box223] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell224 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (1/4) (5/8) (57/100) (739/1250) 0 0 0 0 0 box224
    (by norm_num [box224] <;> exact al) (by norm_num [box224] <;> exact au) (by norm_num [box224] <;> exact gl) (by norm_num [box224] <;> exact gu) (by norm_num [box224] <;> exact jl) (by norm_num [box224] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price224))

private theorem cell225 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (1/4) (5/8) (111/200) (2877/5000) 0 0 0 0 0 box225
    (by norm_num [box225] <;> exact al) (by norm_num [box225] <;> exact au) (by norm_num [box225] <;> exact gl) (by norm_num [box225] <;> exact gu) (by norm_num [box225] <;> exact jl) (by norm_num [box225] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price225))

private theorem cell226 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (1429/1000)≤g) (gu : g≤(1543/1000)) (jl : (5/8)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (5/8) 1 (111/200) (391/625) 0 0 0 0 0 box226
    (by norm_num [box226] <;> exact al) (by norm_num [box226] <;> exact au) (by norm_num [box226] <;> exact gl) (by norm_num [box226] <;> exact gu) (by norm_num [box226] <;> exact jl) (by norm_num [box226] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell227 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (1/4) (5/8) (113/200) (2921/5000) 0 0 0 0 0 box227
    (by norm_num [box227] <;> exact al) (by norm_num [box227] <;> exact au) (by norm_num [box227] <;> exact gl) (by norm_num [box227] <;> exact gu) (by norm_num [box227] <;> exact jl) (by norm_num [box227] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price227))

private theorem cell228 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (1543/1000)≤g) (gu : g≤(829/500)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (1/4) (5/8) (549/1000) (5687/10000) 0 0 0 0 0 box228
    (by norm_num [box228] <;> exact al) (by norm_num [box228] <;> exact au) (by norm_num [box228] <;> exact gl) (by norm_num [box228] <;> exact gu) (by norm_num [box228] <;> exact jl) (by norm_num [box228] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price228))

private theorem cell229 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (829/500)≤g) (gu : g≤(343/200)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (1/4) (5/8) (281/500) (5809/10000) 0 0 0 0 0 box229
    (by norm_num [box229] <;> exact al) (by norm_num [box229] <;> exact au) (by norm_num [box229] <;> exact gl) (by norm_num [box229] <;> exact gu) (by norm_num [box229] <;> exact jl) (by norm_num [box229] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price229))

private theorem cell230 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (343/200)≤g) (gu : g≤(443/250)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (1/4) (5/8) (559/1000) (5777/10000) 0 0 0 0 0 box230
    (by norm_num [box230] <;> exact al) (by norm_num [box230] <;> exact au) (by norm_num [box230] <;> exact gl) (by norm_num [box230] <;> exact gu) (by norm_num [box230] <;> exact jl) (by norm_num [box230] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price230))

private theorem cell231 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (829/500)≤g) (gu : g≤(443/250)) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (1/4) (5/8) (68/125) (9/16) 0 0 0 0 0 box231
    (by norm_num [box231] <;> exact al) (by norm_num [box231] <;> exact au) (by norm_num [box231] <;> exact gl) (by norm_num [box231] <;> exact gu) (by norm_num [box231] <;> exact jl) (by norm_num [box231] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price231))

private theorem cell232 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (1543/1000)≤g) (gu : g≤(443/250)) (jl : (5/8)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (5/8) 1 (68/125) (3027/5000) 0 0 0 0 0 box232
    (by norm_num [box232] <;> exact al) (by norm_num [box232] <;> exact au) (by norm_num [box232] <;> exact gl) (by norm_num [box232] <;> exact gu) (by norm_num [box232] <;> exact jl) (by norm_num [box232] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell233 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (1/4) (2/5) (277/500) (1143/2000) (17/20) (1633/2000) (23/125) (1387/625) (6019/625) box233
    (by norm_num [box233] <;> exact al) (by norm_num [box233] <;> exact au) (by norm_num [box233] <;> exact gl) (by norm_num [box233] <;> exact gu) (by norm_num [box233] <;> exact jl) (by norm_num [box233] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price233⟩))

private theorem cell234 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (443/250)≤g) (gu : g≤(1829/1000)) (jl : (2/5)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (2/5) (5/8) (139/250) (601/1000) 0 0 0 0 0 box234
    (by norm_num [box234] <;> exact al) (by norm_num [box234] <;> exact au) (by norm_num [box234] <;> exact gl) (by norm_num [box234] <;> exact gu) (by norm_num [box234] <;> exact jl) (by norm_num [box234] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price234))

private theorem cell235 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (1829/1000)≤g) (gu : g≤(943/500)) (jl : (2/5)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (2/5) (5/8) (277/500) (5971/10000) 0 0 0 0 0 box235
    (by norm_num [box235] <;> exact al) (by norm_num [box235] <;> exact au) (by norm_num [box235] <;> exact gl) (by norm_num [box235] <;> exact gu) (by norm_num [box235] <;> exact jl) (by norm_num [box235] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price235))

private theorem cell236 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (5/8)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (5/8) 1 (277/500) (659/1000) 0 0 0 0 0 box236
    (by norm_num [box236] <;> exact al) (by norm_num [box236] <;> exact au) (by norm_num [box236] <;> exact gl) (by norm_num [box236] <;> exact gu) (by norm_num [box236] <;> exact jl) (by norm_num [box236] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell237 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (443/250)≤g) (gu : g≤(943/500)) (jl : (1/4)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (1/4) 1 (539/1000) (1391/2500) 0 0 0 0 0 box237
    (by norm_num [box237] <;> exact al) (by norm_num [box237] <;> exact au) (by norm_num [box237] <;> exact gl) (by norm_num [box237] <;> exact gu) (by norm_num [box237] <;> exact jl) (by norm_num [box237] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price237))

private theorem cell238 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (943/500)≤g) (gu : g≤2) (jl : (1/4)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (1/4) (5/8) (137/250) (2827/5000) 0 0 0 0 0 box238
    (by norm_num [box238] <;> exact al) (by norm_num [box238] <;> exact au) (by norm_num [box238] <;> exact gl) (by norm_num [box238] <;> exact gu) (by norm_num [box238] <;> exact jl) (by norm_num [box238] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price238))

private theorem cell239 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (943/500)≤g) (gu : g≤2) (jl : (5/8)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (5/8) 1 (137/250) (6453/10000) 0 0 0 0 0 box239
    (by norm_num [box239] <;> exact al) (by norm_num [box239] <;> exact au) (by norm_num [box239] <;> exact gl) (by norm_num [box239] <;> exact gu) (by norm_num [box239] <;> exact jl) (by norm_num [box239] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell240 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (943/500)≤g) (gu : g≤2) (jl : (1/4)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (1/4) 1 (267/500) (2753/5000) 0 0 0 0 0 box240
    (by norm_num [box240] <;> exact al) (by norm_num [box240] <;> exact au) (by norm_num [box240] <;> exact gl) (by norm_num [box240] <;> exact gu) (by norm_num [box240] <;> exact jl) (by norm_num [box240] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price240))

private theorem cell241 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(29/10)) (jl : 0≤j) (ju : j≤(23/100)) : CellResult a X g j :=
  ofCell s var joint (2/5) (3/2) 0 (23/100) (499/1000) (3849/10000) (17/20) (2733/5000) (417/5000) (6837/2500) (14988/625) box241
    (by norm_num [box241] <;> exact al) (by norm_num [box241] <;> exact au) (by norm_num [box241] <;> exact gl) (by norm_num [box241] <;> exact gu) (by norm_num [box241] <;> exact jl) (by norm_num [box241] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price241⟩))

private theorem cell242 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(29/10)) (jl : (23/100)≤j) (ju : j≤(1/4)) : CellResult a X g j :=
  ofCell s var joint (2/5) (3/2) (23/100) (1/4) (499/1000) (3857/10000) 0 0 0 0 0 box242
    (by norm_num [box242] <;> exact al) (by norm_num [box242] <;> exact au) (by norm_num [box242] <;> exact gl) (by norm_num [box242] <;> exact gu) (by norm_num [box242] <;> exact jl) (by norm_num [box242] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price242))

private theorem cell243 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(1/2)) (gl : 2≤g) (gu : g≤(29/10)) (jl : (1/4)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (2/5) (1/2) (1/4) 1 (87/100) (3989/5000) 0 0 0 0 0 box243
    (by norm_num [box243] <;> exact al) (by norm_num [box243] <;> exact au) (by norm_num [box243] <;> exact gl) (by norm_num [box243] <;> exact gu) (by norm_num [box243] <;> exact jl) (by norm_num [box243] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price243))

private theorem cell244 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(29/10)) (jl : (1/4)≤j) (ju : j≤(2/5)) : CellResult a X g j :=
  ofCell s var joint (1/2) (3/2) (1/4) (2/5) (499/1000) (157/400) 0 0 0 0 0 box244
    (by norm_num [box244] <;> exact al) (by norm_num [box244] <;> exact au) (by norm_num [box244] <;> exact gl) (by norm_num [box244] <;> exact gu) (by norm_num [box244] <;> exact jl) (by norm_num [box244] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price244))

private theorem cell245 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤1) (gl : 2≤g) (gu : g≤(49/20)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) 1 (2/5) 1 (687/1000) (5393/10000) 0 0 0 0 0 box245
    (by norm_num [box245] <;> exact al) (by norm_num [box245] <;> exact au) (by norm_num [box245] <;> exact gl) (by norm_num [box245] <;> exact gu) (by norm_num [box245] <;> exact jl) (by norm_num [box245] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price245))

private theorem cell246 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(11/10)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (11/10) (2/5) 1 (659/1000) (1649/2500) 0 0 0 0 0 box246
    (by norm_num [box246] <;> exact al) (by norm_num [box246] <;> exact au) (by norm_num [box246] <;> exact gl) (by norm_num [box246] <;> exact gu) (by norm_num [box246] <;> exact jl) (by norm_num [box246] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price246))

private theorem cell247 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/10)≤a) (au : a≤(6/5)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (11/10) (6/5) (2/5) (7/10) (621/1000) (6287/10000) 0 0 0 0 0 box247
    (by norm_num [box247] <;> exact al) (by norm_num [box247] <;> exact au) (by norm_num [box247] <;> exact gl) (by norm_num [box247] <;> exact gu) (by norm_num [box247] <;> exact jl) (by norm_num [box247] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price247))

private theorem cell248 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (11/10)≤a) (au : a≤(6/5)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (11/10) (6/5) (7/10) 1 (621/1000) (3407/5000) 0 0 0 0 0 box248
    (by norm_num [box248] <;> exact al) (by norm_num [box248] <;> exact au) (by norm_num [box248] <;> exact gl) (by norm_num [box248] <;> exact gu) (by norm_num [box248] <;> exact jl) (by norm_num [box248] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price248))

private theorem cell249 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (2/5) (11/20) (293/500) (1197/2000) 0 0 0 0 0 box249
    (by norm_num [box249] <;> exact al) (by norm_num [box249] <;> exact au) (by norm_num [box249] <;> exact gl) (by norm_num [box249] <;> exact gu) (by norm_num [box249] <;> exact jl) (by norm_num [box249] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price249))

private theorem cell250 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (11/20) (7/10) (293/500) (6209/10000) 0 0 0 0 0 box250
    (by norm_num [box250] <;> exact al) (by norm_num [box250] <;> exact au) (by norm_num [box250] <;> exact gl) (by norm_num [box250] <;> exact gu) (by norm_num [box250] <;> exact jl) (by norm_num [box250] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price250))

private theorem cell251 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(5/4)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (6/5) (5/4) (7/10) 1 (603/1000) (7351/10000) 0 0 0 0 0 box251
    (by norm_num [box251] <;> exact al) (by norm_num [box251] <;> exact au) (by norm_num [box251] <;> exact gl) (by norm_num [box251] <;> exact gu) (by norm_num [box251] <;> exact jl) (by norm_num [box251] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell252 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (5/4)≤a) (au : a≤(13/10)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (5/4) (13/10) (7/10) 1 (293/500) (57/80) 0 0 0 0 0 box252
    (by norm_num [box252] <;> exact al) (by norm_num [box252] <;> exact au) (by norm_num [box252] <;> exact gl) (by norm_num [box252] <;> exact gu) (by norm_num [box252] <;> exact jl) (by norm_num [box252] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell253 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (2/5) (11/20) (277/500) (5693/10000) 0 0 0 0 0 box253
    (by norm_num [box253] <;> exact al) (by norm_num [box253] <;> exact au) (by norm_num [box253] <;> exact gl) (by norm_num [box253] <;> exact gu) (by norm_num [box253] <;> exact jl) (by norm_num [box253] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price253))

private theorem cell254 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (11/20) (7/10) (57/100) (16/25) 0 0 0 0 0 box254
    (by norm_num [box254] <;> exact al) (by norm_num [box254] <;> exact au) (by norm_num [box254] <;> exact gl) (by norm_num [box254] <;> exact gu) (by norm_num [box254] <;> exact jl) (by norm_num [box254] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price254))

private theorem cell255 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (11/20)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (11/20) (7/10) (277/500) (3109/5000) 0 0 0 0 0 box255
    (by norm_num [box255] <;> exact al) (by norm_num [box255] <;> exact au) (by norm_num [box255] <;> exact gl) (by norm_num [box255] <;> exact gu) (by norm_num [box255] <;> exact jl) (by norm_num [box255] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price255))

private theorem cell256 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (7/10) 1 (57/100) (6899/10000) 0 0 0 0 0 box256
    (by norm_num [box256] <;> exact al) (by norm_num [box256] <;> exact au) (by norm_num [box256] <;> exact gl) (by norm_num [box256] <;> exact gu) (by norm_num [box256] <;> exact jl) (by norm_num [box256] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell257 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (7/10) 1 (277/500) (6679/10000) 0 0 0 0 0 box257
    (by norm_num [box257] <;> exact al) (by norm_num [box257] <;> exact au) (by norm_num [box257] <;> exact gl) (by norm_num [box257] <;> exact gu) (by norm_num [box257] <;> exact jl) (by norm_num [box257] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell258 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(6/5)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (6/5) (2/5) 1 (61/100) (2879/5000) 0 0 0 0 0 box258
    (by norm_num [box258] <;> exact al) (by norm_num [box258] <;> exact au) (by norm_num [box258] <;> exact gl) (by norm_num [box258] <;> exact gu) (by norm_num [box258] <;> exact jl) (by norm_num [box258] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price258))

private theorem cell259 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (6/5)≤a) (au : a≤(13/10)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (6/5) (13/10) (2/5) 1 (72/125) (5873/10000) 0 0 0 0 0 box259
    (by norm_num [box259] <;> exact al) (by norm_num [box259] <;> exact au) (by norm_num [box259] <;> exact gl) (by norm_num [box259] <;> exact gu) (by norm_num [box259] <;> exact jl) (by norm_num [box259] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price259))

private theorem cell260 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(7/5)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (13/10) (7/5) (2/5) (7/10) (68/125) (1117/2000) 0 0 0 0 0 box260
    (by norm_num [box260] <;> exact al) (by norm_num [box260] <;> exact au) (by norm_num [box260] <;> exact gl) (by norm_num [box260] <;> exact gu) (by norm_num [box260] <;> exact jl) (by norm_num [box260] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price260))

private theorem cell261 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (13/10)≤a) (au : a≤(27/20)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (13/10) (27/20) (7/10) 1 (14/25) (6621/10000) 0 0 0 0 0 box261
    (by norm_num [box261] <;> exact al) (by norm_num [box261] <;> exact au) (by norm_num [box261] <;> exact gl) (by norm_num [box261] <;> exact gu) (by norm_num [box261] <;> exact jl) (by norm_num [box261] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price261))

private theorem cell262 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (27/20)≤a) (au : a≤(7/5)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (27/20) (7/5) (7/10) 1 (68/125) (3211/5000) 0 0 0 0 0 box262
    (by norm_num [box262] <;> exact al) (by norm_num [box262] <;> exact au) (by norm_num [box262] <;> exact gl) (by norm_num [box262] <;> exact gu) (by norm_num [box262] <;> exact jl) (by norm_num [box262] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price262))

private theorem cell263 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (2/5)≤j) (ju : j≤(11/20)) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (2/5) (11/20) (131/250) (677/1250) 0 0 0 0 0 box263
    (by norm_num [box263] <;> exact al) (by norm_num [box263] <;> exact au) (by norm_num [box263] <;> exact gl) (by norm_num [box263] <;> exact gu) (by norm_num [box263] <;> exact jl) (by norm_num [box263] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price263))

private theorem cell264 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (11/20)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (11/20) (5/8) (539/1000) (3021/5000) 0 0 0 0 0 box264
    (by norm_num [box264] <;> exact al) (by norm_num [box264] <;> exact au) (by norm_num [box264] <;> exact gl) (by norm_num [box264] <;> exact gu) (by norm_num [box264] <;> exact jl) (by norm_num [box264] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price264))

private theorem cell265 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (5/8)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (5/8) (7/10) (539/1000) (3113/5000) 0 0 0 0 0 box265
    (by norm_num [box265] <;> exact al) (by norm_num [box265] <;> exact au) (by norm_num [box265] <;> exact gl) (by norm_num [box265] <;> exact gu) (by norm_num [box265] <;> exact jl) (by norm_num [box265] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price265))

private theorem cell266 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (11/20)≤j) (ju : j≤(5/8)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (11/20) (5/8) (131/250) (5871/10000) 0 0 0 0 0 box266
    (by norm_num [box266] <;> exact al) (by norm_num [box266] <;> exact au) (by norm_num [box266] <;> exact gl) (by norm_num [box266] <;> exact gu) (by norm_num [box266] <;> exact jl) (by norm_num [box266] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price266))

private theorem cell267 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(2113/1000)) (jl : (5/8)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (5/8) (7/10) (529/1000) (6143/10000) 0 0 0 0 0 box267
    (by norm_num [box267] <;> exact al) (by norm_num [box267] <;> exact au) (by norm_num [box267] <;> exact gl) (by norm_num [box267] <;> exact gu) (by norm_num [box267] <;> exact jl) (by norm_num [box267] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price267))

private theorem cell268 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (2113/1000)≤g) (gu : g≤(89/40)) (jl : (5/8)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (5/8) (7/10) (131/250) (6043/10000) 0 0 0 0 0 box268
    (by norm_num [box268] <;> exact al) (by norm_num [box268] <;> exact au) (by norm_num [box268] <;> exact gl) (by norm_num [box268] <;> exact gu) (by norm_num [box268] <;> exact jl) (by norm_num [box268] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price268))

private theorem cell269 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (7/10) 1 (539/1000) (3233/5000) 0 0 0 0 0 box269
    (by norm_num [box269] <;> exact al) (by norm_num [box269] <;> exact au) (by norm_num [box269] <;> exact gl) (by norm_num [box269] <;> exact gu) (by norm_num [box269] <;> exact jl) (by norm_num [box269] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell270 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : 2≤g) (gu : g≤(89/40)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (7/10) 1 (131/250) (6261/10000) 0 0 0 0 0 box270
    (by norm_num [box270] <;> exact al) (by norm_num [box270] <;> exact au) (by norm_num [box270] <;> exact gl) (by norm_num [box270] <;> exact gu) (by norm_num [box270] <;> exact jl) (by norm_num [box270] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell271 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (2/5) (7/10) (103/200) (5313/10000) 0 0 0 0 0 box271
    (by norm_num [box271] <;> exact al) (by norm_num [box271] <;> exact au) (by norm_num [box271] <;> exact gl) (by norm_num [box271] <;> exact gu) (by norm_num [box271] <;> exact jl) (by norm_num [box271] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price271))

private theorem cell272 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (7/10)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (7/10) 1 (529/1000) (6229/10000) 0 0 0 0 0 box272
    (by norm_num [box272] <;> exact al) (by norm_num [box272] <;> exact au) (by norm_num [box272] <;> exact gl) (by norm_num [box272] <;> exact gu) (by norm_num [box272] <;> exact jl) (by norm_num [box272] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price272))

private theorem cell273 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (7/10)≤j) (ju : j≤(31/40)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (7/10) (31/40) (103/200) (3021/5000) 0 0 0 0 0 box273
    (by norm_num [box273] <;> exact al) (by norm_num [box273] <;> exact au) (by norm_num [box273] <;> exact gl) (by norm_num [box273] <;> exact gu) (by norm_num [box273] <;> exact jl) (by norm_num [box273] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price273))

private theorem cell274 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (31/40)≤j) (ju : j≤(17/20)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (31/40) (17/20) (103/200) (6269/10000) 0 0 0 0 0 box274
    (by norm_num [box274] <;> exact al) (by norm_num [box274] <;> exact au) (by norm_num [box274] <;> exact gl) (by norm_num [box274] <;> exact gu) (by norm_num [box274] <;> exact jl) (by norm_num [box274] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell275 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (89/40)≤g) (gu : g≤(49/20)) (jl : (17/20)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (17/20) 1 (103/200) (3303/5000) 0 0 0 0 0 box275
    (by norm_num [box275] <;> exact al) (by norm_num [box275] <;> exact au) (by norm_num [box275] <;> exact gl) (by norm_num [box275] <;> exact gu) (by norm_num [box275] <;> exact jl) (by norm_num [box275] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell276 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (1/2)≤a) (au : a≤1) (gl : (49/20)≤g) (gu : g≤(29/10)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (1/2) 1 (2/5) 1 (133/200) (1061/2000) 0 0 0 0 0 box276
    (by norm_num [box276] <;> exact al) (by norm_num [box276] <;> exact au) (by norm_num [box276] <;> exact gl) (by norm_num [box276] <;> exact gu) (by norm_num [box276] <;> exact jl) (by norm_num [box276] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price276))

private theorem cell277 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : 1≤a) (au : a≤(7/5)) (gl : (49/20)≤g) (gu : g≤(29/10)) (jl : (2/5)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint 1 (7/5) (2/5) 1 (527/1000) (591/1250) 0 0 0 0 0 box277
    (by norm_num [box277] <;> exact al) (by norm_num [box277] <;> exact au) (by norm_num [box277] <;> exact gl) (by norm_num [box277] <;> exact gu) (by norm_num [box277] <;> exact jl) (by norm_num [box277] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price277))

private theorem cell278 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (49/20)≤g) (gu : g≤(29/10)) (jl : (2/5)≤j) (ju : j≤(7/10)) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (2/5) (7/10) (499/1000) (641/1250) 0 0 0 0 0 box278
    (by norm_num [box278] <;> exact al) (by norm_num [box278] <;> exact au) (by norm_num [box278] <;> exact gl) (by norm_num [box278] <;> exact gu) (by norm_num [box278] <;> exact jl) (by norm_num [box278] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price278))

private theorem cell279 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(29/20)) (gl : (49/20)≤g) (gu : g≤(29/10)) (jl : (7/10)≤j) (ju : j≤(17/20)) : CellResult a X g j :=
  ofCell s var joint (7/5) (29/20) (7/10) (17/20) (64/125) (5869/10000) 0 0 0 0 0 box279
    (by norm_num [box279] <;> exact al) (by norm_num [box279] <;> exact au) (by norm_num [box279] <;> exact gl) (by norm_num [box279] <;> exact gu) (by norm_num [box279] <;> exact jl) (by norm_num [box279] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price279))

private theorem cell280 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (29/20)≤a) (au : a≤(3/2)) (gl : (49/20)≤g) (gu : g≤(29/10)) (jl : (7/10)≤j) (ju : j≤(17/20)) : CellResult a X g j :=
  ofCell s var joint (29/20) (3/2) (7/10) (17/20) (499/1000) (5703/10000) 0 0 0 0 0 box280
    (by norm_num [box280] <;> exact al) (by norm_num [box280] <;> exact au) (by norm_num [box280] <;> exact gl) (by norm_num [box280] <;> exact gu) (by norm_num [box280] <;> exact jl) (by norm_num [box280] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price280))

private theorem cell281 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (7/5)≤a) (au : a≤(3/2)) (gl : (49/20)≤g) (gu : g≤(29/10)) (jl : (17/20)≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (7/5) (3/2) (17/20) 1 (499/1000) (5689/10000) 0 0 0 0 0 box281
    (by norm_num [box281] <;> exact al) (by norm_num [box281] <;> exact au) (by norm_num [box281] <;> exact gl) (by norm_num [box281] <;> exact gu) (by norm_num [box281] <;> exact jl) (by norm_num [box281] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

private theorem cell282 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(3/2)) (gl : (29/10)≤g) (gu : g≤(77/20)) (jl : 0≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (2/5) (3/2) 0 1 (469/1000) (3723/10000) 0 0 0 0 0 box282
    (by norm_num [box282] <;> exact al) (by norm_num [box282] <;> exact au) (by norm_num [box282] <;> exact gl) (by norm_num [box282] <;> exact gu) (by norm_num [box282] <;> exact jl) (by norm_num [box282] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price282))

private theorem cell283 {a X g j : ℝ} (s : Stats 299 a X g j) (var : VariableFloor 299 a X g) (joint : JointFloor a X g j)
    (al : (2/5)≤a) (au : a≤(3/2)) (gl : (77/20)≤g) (gu : g≤(24/5)) (jl : 0≤j) (ju : j≤1) : CellResult a X g j :=
  ofCell s var joint (2/5) (3/2) 0 1 (111/250) (3607/10000) 0 0 0 0 0 box283
    (by norm_num [box283] <;> exact al) (by norm_num [box283] <;> exact au) (by norm_num [box283] <;> exact gl) (by norm_num [box283] <;> exact gu) (by norm_num [box283] <;> exact jl) (by norm_num [box283] <;> exact ju)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price283))

theorem covers : Covers := by
  intro a X g j s var joint al au gl gu jl ju
  change CellResult a X g j
  norm_num at gl gu
  rcases le_total g ((29/10):ℝ) with split1|split1
  · rcases le_total g (2:ℝ) with split2|split2
    · rcases le_total g ((543/500):ℝ) with split3|split3
      · rcases le_total a ((7/5):ℝ) with split4|split4
        · rcases le_total j ((23/100):ℝ) with split5|split5
          · rcases le_total g ((629/1000):ℝ) with split6|split6
            · rcases le_total g ((2/5):ℝ) with split7|split7
              · rcases le_total a (1:ℝ) with split8|split8
                · rcases le_total a ((7/10):ℝ) with split9|split9
                  · exact cell1 s var joint al split9 gl split7 jl split5
                  · exact cell2 s var joint split9 split8 gl split7 jl split5
                · rcases le_total a ((6/5):ℝ) with split10|split10
                  · exact cell3 s var joint split8 split10 gl split7 jl split5
                  · exact cell4 s var joint split10 split4 gl split7 jl split5
              · rcases le_total a ((1/2):ℝ) with split11|split11
                · exact cell5 s var joint al split11 split7 split6 jl split5
                · rcases le_total j ((23/200):ℝ) with split12|split12
                  · exact cell6 s var joint split11 split4 split7 split6 jl split12
                  · rcases le_total a (1:ℝ) with split13|split13
                    · exact cell7 s var joint split11 split13 split7 split6 split12 split5
                    · rcases le_total a ((6/5):ℝ) with split14|split14
                      · exact cell8 s var joint split13 split14 split7 split6 split12 split5
                      · rcases le_total g ((103/200):ℝ) with split15|split15
                        · exact cell9 s var joint split14 split4 split7 split15 split12 split5
                        · exact cell10 s var joint split14 split4 split15 split6 split12 split5
            · rcases le_total g ((429/500):ℝ) with split16|split16
              · rcases le_total a ((1/2):ℝ) with split17|split17
                · exact cell11 s var joint al split17 split6 split16 jl split5
                · rcases le_total j ((23/200):ℝ) with split18|split18
                  · exact cell12 s var joint split17 split4 split6 split16 jl split18
                  · rcases le_total g ((93/125):ℝ) with split19|split19
                    · exact cell13 s var joint split17 split4 split6 split19 split18 split5
                    · exact cell14 s var joint split17 split4 split19 split16 split18 split5
              · exact cell15 s var joint al split4 split16 split3 jl split5
          · rcases le_total a ((1/2):ℝ) with split20|split20
            · rcases le_total j ((123/200):ℝ) with split21|split21
              · rcases le_total g ((629/1000):ℝ) with split22|split22
                · rcases le_total g ((2/5):ℝ) with split23|split23
                  · exact cell16 s var joint al split20 gl split23 split5 split21
                  · rcases le_total g ((103/200):ℝ) with split24|split24
                    · exact cell17 s var joint al split20 split23 split24 split5 split21
                    · exact cell18 s var joint al split20 split24 split22 split5 split21
                · rcases le_total g ((429/500):ℝ) with split25|split25
                  · rcases le_total g ((93/125):ℝ) with split26|split26
                    · exact cell19 s var joint al split20 split22 split26 split5 split21
                    · exact cell20 s var joint al split20 split26 split25 split5 split21
                  · rcases le_total g ((243/250):ℝ) with split27|split27
                    · rcases le_total g ((183/200):ℝ) with split28|split28
                      · exact cell21 s var joint al split20 split25 split28 split5 split21
                      · exact cell22 s var joint al split20 split28 split27 split5 split21
                    · rcases le_total j ((1/4):ℝ) with split29|split29
                      · exact cell23 s var joint al split20 split27 split3 split5 split29
                      · rcases le_total g ((1029/1000):ℝ) with split30|split30
                        · rcases le_total a ((9/20):ℝ) with split31|split31
                          · exact cell24 s var joint al split31 split27 split30 split29 split21
                          · exact cell25 s var joint split31 split20 split27 split30 split29 split21
                        · rcases le_total j ((2/5):ℝ) with split32|split32
                          · exact cell26 s var joint al split20 split30 split3 split29 split32
                          · rcases le_total j ((127/250):ℝ) with split33|split33
                            · rcases le_total g ((529/500):ℝ) with split34|split34
                              · rcases le_total a ((9/20):ℝ) with split35|split35
                                · exact cell27 s var joint al split35 split30 split34 split32 split33
                                · exact cell28 s var joint split35 split20 split30 split34 split32 split33
                              · rcases le_total a ((9/20):ℝ) with split36|split36
                                · rcases le_total a ((17/40):ℝ) with split37|split37
                                  · exact cell29 s var joint al split37 split34 split3 split32 split33
                                  · exact cell30 s var joint split37 split36 split34 split3 split32 split33
                                · exact cell31 s var joint split36 split20 split34 split3 split32 split33
                            · exact cell32 s var joint al split20 split30 split3 split33 split21
              · exact cell33 s var joint al split20 gl split3 split21 ju
            · rcases le_total g ((629/1000):ℝ) with split38|split38
              · rcases le_total a (1:ℝ) with split39|split39
                · rcases le_total g ((2/5):ℝ) with split40|split40
                  · exact cell34 s var joint split20 split39 gl split40 split5 ju
                  · rcases le_total g ((103/200):ℝ) with split41|split41
                    · exact cell35 s var joint split20 split39 split40 split41 split5 ju
                    · exact cell36 s var joint split20 split39 split41 split38 split5 ju
                · exact cell37 s var joint split39 split4 gl split38 split5 ju
              · rcases le_total a (1:ℝ) with split42|split42
                · rcases le_total g ((429/500):ℝ) with split43|split43
                  · rcases le_total a ((3/4):ℝ) with split44|split44
                    · exact cell38 s var joint split20 split44 split38 split43 split5 ju
                    · exact cell39 s var joint split44 split42 split38 split43 split5 ju
                  · rcases le_total a ((3/4):ℝ) with split45|split45
                    · rcases le_total g ((243/250):ℝ) with split46|split46
                      · exact cell40 s var joint split20 split45 split43 split46 split5 ju
                      · rcases le_total a ((5/8):ℝ) with split47|split47
                        · exact cell41 s var joint split20 split47 split46 split3 split5 ju
                        · exact cell42 s var joint split47 split45 split46 split3 split5 ju
                    · rcases le_total g ((243/250):ℝ) with split48|split48
                      · exact cell43 s var joint split45 split42 split43 split48 split5 ju
                      · exact cell44 s var joint split45 split42 split48 split3 split5 ju
                · rcases le_total g ((429/500):ℝ) with split49|split49
                  · rcases le_total g ((93/125):ℝ) with split50|split50
                    · rcases le_total a ((6/5):ℝ) with split51|split51
                      · exact cell45 s var joint split42 split51 split38 split50 split5 ju
                      · rcases le_total a ((13/10):ℝ) with split52|split52
                        · exact cell46 s var joint split51 split52 split38 split50 split5 ju
                        · exact cell47 s var joint split52 split4 split38 split50 split5 ju
                    · rcases le_total a ((6/5):ℝ) with split53|split53
                      · exact cell48 s var joint split42 split53 split50 split49 split5 ju
                      · rcases le_total a ((13/10):ℝ) with split54|split54
                        · exact cell49 s var joint split53 split54 split50 split49 split5 ju
                        · exact cell50 s var joint split54 split4 split50 split49 split5 ju
                  · rcases le_total j ((123/200):ℝ) with split55|split55
                    · rcases le_total j ((423/1000):ℝ) with split56|split56
                      · rcases le_total g ((243/250):ℝ) with split57|split57
                        · rcases le_total a ((6/5):ℝ) with split58|split58
                          · exact cell51 s var joint split42 split58 split49 split57 split5 split56
                          · rcases le_total a ((13/10):ℝ) with split59|split59
                            · exact cell52 s var joint split58 split59 split49 split57 split5 split56
                            · exact cell53 s var joint split59 split4 split49 split57 split5 split56
                        · rcases le_total a ((6/5):ℝ) with split60|split60
                          · exact cell54 s var joint split42 split60 split57 split3 split5 split56
                          · rcases le_total a ((13/10):ℝ) with split61|split61
                            · rcases le_total a ((5/4):ℝ) with split62|split62
                              · exact cell55 s var joint split60 split62 split57 split3 split5 split56
                              · exact cell56 s var joint split62 split61 split57 split3 split5 split56
                            · exact cell57 s var joint split61 split4 split57 split3 split5 split56
                      · exact cell58 s var joint split42 split4 split49 split3 split56 split55
                    · exact cell59 s var joint split42 split4 split49 split3 split55 ju
        · rcases le_total g ((629/1000):ℝ) with split63|split63
          · rcases le_total g ((2/5):ℝ) with split64|split64
            · exact cell60 s var joint split4 au gl split64 jl ju
            · exact cell61 s var joint split4 au split64 split63 jl ju
          · rcases le_total g ((429/500):ℝ) with split65|split65
            · exact cell62 s var joint split4 au split63 split65 jl ju
            · exact cell63 s var joint split4 au split65 split3 jl ju
      · rcases le_total j ((23/100):ℝ) with split66|split66
        · exact cell64 s var joint al au split3 split2 jl split66
        · rcases le_total j ((1/4):ℝ) with split67|split67
          · exact cell65 s var joint al au split3 split2 split66 split67
          · rcases le_total a ((1/2):ℝ) with split68|split68
            · rcases le_total j ((5/8):ℝ) with split69|split69
              · rcases le_total j ((2/5):ℝ) with split70|split70
                · exact cell66 s var joint al split68 split3 split2 split67 split70
                · rcases le_total j ((513/1000):ℝ) with split71|split71
                  · rcases le_total g ((1543/1000):ℝ) with split72|split72
                    · rcases le_total g ((7/5):ℝ) with split73|split73
                      · rcases le_total j ((457/1000):ℝ) with split74|split74
                        · exact cell67 s var joint al split68 split3 split73 split70 split74
                        · rcases le_total g ((1243/1000):ℝ) with split75|split75
                          · rcases le_total g ((233/200):ℝ) with split76|split76
                            · rcases le_total a ((9/20):ℝ) with split77|split77
                              · rcases le_total j ((97/200):ℝ) with split78|split78
                                · rcases le_total a ((17/40):ℝ) with split79|split79
                                  · rcases le_total a ((413/1000):ℝ) with split80|split80
                                    · rcases le_total g ((563/500):ℝ) with split81|split81
                                      · exact cell68 s var joint al split80 split3 split81 split74 split78
                                      · exact cell69 s var joint al split80 split81 split76 split74 split78
                                    · rcases le_total g ((563/500):ℝ) with split82|split82
                                      · exact cell70 s var joint split80 split79 split3 split82 split74 split78
                                      · exact cell71 s var joint split80 split79 split82 split76 split74 split78
                                  · rcases le_total a ((219/500):ℝ) with split83|split83
                                    · exact cell72 s var joint split79 split83 split3 split76 split74 split78
                                    · exact cell73 s var joint split83 split77 split3 split76 split74 split78
                                · exact cell74 s var joint al split77 split3 split76 split78 split71
                              · exact cell75 s var joint split77 split68 split3 split76 split74 split71
                            · rcases le_total a ((9/20):ℝ) with split84|split84
                              · exact cell76 s var joint al split84 split76 split75 split74 split71
                              · rcases le_total a ((19/40):ℝ) with split85|split85
                                · rcases le_total a ((463/1000):ℝ) with split86|split86
                                  · exact cell77 s var joint split84 split86 split76 split75 split74 split71
                                  · exact cell78 s var joint split86 split85 split76 split75 split74 split71
                                · exact cell79 s var joint split85 split68 split76 split75 split74 split71
                          · rcases le_total a ((9/20):ℝ) with split87|split87
                            · exact cell80 s var joint al split87 split75 split73 split74 split71
                            · rcases le_total a ((19/40):ℝ) with split88|split88
                              · exact cell81 s var joint split87 split88 split75 split73 split74 split71
                              · rcases le_total j ((97/200):ℝ) with split89|split89
                                · exact cell82 s var joint split88 split68 split75 split73 split74 split89
                                · rcases le_total a ((61/125):ℝ) with split90|split90
                                  · exact cell83 s var joint split88 split90 split75 split73 split89 split71
                                  · rcases le_total g ((661/500):ℝ) with split91|split91
                                    · exact cell84 s var joint split90 split68 split75 split91 split89 split71
                                    · exact cell85 s var joint split90 split68 split91 split73 split89 split71
                      · exact cell86 s var joint al split68 split73 split72 split70 split71
                    · exact cell87 s var joint al split68 split72 split2 split70 split71
                  · exact cell88 s var joint al split68 split3 split2 split71 split69
              · exact cell89 s var joint al split68 split3 split2 split69 ju
            · rcases le_total a ((7/5):ℝ) with split92|split92
              · rcases le_total j ((2/5):ℝ) with split93|split93
                · rcases le_total g ((1543/1000):ℝ) with split94|split94
                  · rcases le_total g ((7/5):ℝ) with split95|split95
                    · rcases le_total a ((19/20):ℝ) with split96|split96
                      · exact cell90 s var joint split68 split96 split3 split95 split67 split93
                      · rcases le_total a (1:ℝ) with split97|split97
                        · exact cell91 s var joint split96 split97 split3 split95 split67 split93
                        · rcases le_total j ((13/40):ℝ) with split98|split98
                          · exact cell92 s var joint split97 split92 split3 split95 split67 split98
                          · rcases le_total g ((1243/1000):ℝ) with split99|split99
                            · rcases le_total a ((6/5):ℝ) with split100|split100
                              · rcases le_total g ((233/200):ℝ) with split101|split101
                                · exact cell93 s var joint split97 split100 split3 split101 split98 split93
                                · exact cell94 s var joint split97 split100 split101 split99 split98 split93
                              · rcases le_total a ((13/10):ℝ) with split102|split102
                                · rcases le_total a ((5/4):ℝ) with split103|split103
                                  · exact cell95 s var joint split100 split103 split3 split99 split98 split93
                                  · exact cell96 s var joint split103 split102 split3 split99 split98 split93
                                · rcases le_total a ((27/20):ℝ) with split104|split104
                                  · exact cell97 s var joint split102 split104 split3 split99 split98 split93
                                  · exact cell98 s var joint split104 split92 split3 split99 split98 split93
                            · rcases le_total a ((6/5):ℝ) with split105|split105
                              · exact cell99 s var joint split97 split105 split99 split95 split98 split93
                              · rcases le_total a ((13/10):ℝ) with split106|split106
                                · exact cell100 s var joint split105 split106 split99 split95 split98 split93
                                · exact cell101 s var joint split106 split92 split99 split95 split98 split93
                    · exact cell102 s var joint split68 split92 split95 split94 split67 split93
                  · exact cell103 s var joint split68 split92 split94 split2 split67 split93
                · rcases le_total g ((1543/1000):ℝ) with split107|split107
                  · rcases le_total a (1:ℝ) with split108|split108
                    · rcases le_total a ((3/4):ℝ) with split109|split109
                      · rcases le_total j ((7/10):ℝ) with split110|split110
                        · rcases le_total g ((263/200):ℝ) with split111|split111
                          · rcases le_total j ((11/20):ℝ) with split112|split112
                            · rcases le_total g ((1201/1000):ℝ) with split113|split113
                              · rcases le_total a ((5/8):ℝ) with split114|split114
                                · exact cell104 s var joint split68 split114 split3 split113 split93 split112
                                · exact cell105 s var joint split114 split109 split3 split113 split93 split112
                              · rcases le_total a ((5/8):ℝ) with split115|split115
                                · rcases le_total g ((629/500):ℝ) with split116|split116
                                  · exact cell106 s var joint split68 split115 split113 split116 split93 split112
                                  · rcases le_total a ((563/1000):ℝ) with split117|split117
                                    · rcases le_total a ((133/250):ℝ) with split118|split118
                                      · exact cell107 s var joint split68 split118 split116 split111 split93 split112
                                      · exact cell108 s var joint split118 split117 split116 split111 split93 split112
                                    · exact cell109 s var joint split117 split115 split116 split111 split93 split112
                                · exact cell110 s var joint split115 split109 split113 split111 split93 split112
                            · exact cell111 s var joint split68 split109 split3 split111 split112 split110
                          · rcases le_total a ((5/8):ℝ) with split119|split119
                            · rcases le_total j ((11/20):ℝ) with split120|split120
                              · rcases le_total j ((19/40):ℝ) with split121|split121
                                · exact cell112 s var joint split68 split119 split111 split107 split93 split121
                                · rcases le_total g ((1429/1000):ℝ) with split122|split122
                                  · rcases le_total a ((563/1000):ℝ) with split123|split123
                                    · rcases le_total a ((133/250):ℝ) with split124|split124
                                      · exact cell113 s var joint split68 split124 split111 split122 split121 split120
                                      · exact cell114 s var joint split124 split123 split111 split122 split121 split120
                                    · rcases le_total a ((297/500):ℝ) with split125|split125
                                      · exact cell115 s var joint split123 split125 split111 split122 split121 split120
                                      · exact cell116 s var joint split125 split119 split111 split122 split121 split120
                                  · exact cell117 s var joint split68 split119 split122 split107 split121 split120
                              · exact cell118 s var joint split68 split119 split111 split107 split120 split110
                            · rcases le_total g ((1429/1000):ℝ) with split126|split126
                              · rcases le_total a ((86/125):ℝ) with split127|split127
                                · exact cell119 s var joint split119 split127 split111 split126 split93 split110
                                · exact cell120 s var joint split127 split109 split111 split126 split93 split110
                              · rcases le_total g ((743/500):ℝ) with split128|split128
                                · exact cell121 s var joint split119 split109 split126 split128 split93 split110
                                · exact cell122 s var joint split119 split109 split128 split107 split93 split110
                        · exact cell123 s var joint split68 split109 split3 split107 split110 ju
                      · rcases le_total g ((263/200):ℝ) with split129|split129
                        · rcases le_total a ((7/8):ℝ) with split130|split130
                          · exact cell124 s var joint split109 split130 split3 split129 split93 ju
                          · rcases le_total a ((469/500):ℝ) with split131|split131
                            · exact cell125 s var joint split130 split131 split3 split129 split93 ju
                            · exact cell126 s var joint split131 split108 split3 split129 split93 ju
                        · rcases le_total j ((7/10):ℝ) with split132|split132
                          · rcases le_total g ((1429/1000):ℝ) with split133|split133
                            · rcases le_total a ((7/8):ℝ) with split134|split134
                              · exact cell127 s var joint split109 split134 split129 split133 split93 split132
                              · exact cell128 s var joint split134 split108 split129 split133 split93 split132
                            · rcases le_total a ((7/8):ℝ) with split135|split135
                              · exact cell129 s var joint split109 split135 split133 split107 split93 split132
                              · exact cell130 s var joint split135 split108 split133 split107 split93 split132
                          · exact cell131 s var joint split109 split108 split129 split107 split132 ju
                    · rcases le_total g ((263/200):ℝ) with split136|split136
                      · rcases le_total j ((7/10):ℝ) with split137|split137
                        · rcases le_total j ((11/20):ℝ) with split138|split138
                          · rcases le_total g ((1201/1000):ℝ) with split139|split139
                            · rcases le_total j ((19/40):ℝ) with split140|split140
                              · rcases le_total a ((6/5):ℝ) with split141|split141
                                · rcases le_total a ((11/10):ℝ) with split142|split142
                                  · exact cell132 s var joint split108 split142 split3 split139 split93 split140
                                  · exact cell133 s var joint split142 split141 split3 split139 split93 split140
                                · rcases le_total a ((13/10):ℝ) with split143|split143
                                  · exact cell134 s var joint split141 split143 split3 split139 split93 split140
                                  · exact cell135 s var joint split143 split92 split3 split139 split93 split140
                              · exact cell136 s var joint split108 split92 split3 split139 split140 split138
                            · rcases le_total a ((6/5):ℝ) with split144|split144
                              · rcases le_total a ((11/10):ℝ) with split145|split145
                                · exact cell137 s var joint split108 split145 split139 split136 split93 split138
                                · exact cell138 s var joint split145 split144 split139 split136 split93 split138
                              · rcases le_total a ((13/10):ℝ) with split146|split146
                                · rcases le_total a ((5/4):ℝ) with split147|split147
                                  · exact cell139 s var joint split144 split147 split139 split136 split93 split138
                                  · exact cell140 s var joint split147 split146 split139 split136 split93 split138
                                · rcases le_total a ((27/20):ℝ) with split148|split148
                                  · exact cell141 s var joint split146 split148 split139 split136 split93 split138
                                  · exact cell142 s var joint split148 split92 split139 split136 split93 split138
                          · exact cell143 s var joint split108 split92 split3 split136 split138 split137
                        · exact cell144 s var joint split108 split92 split3 split136 split137 ju
                      · rcases le_total j ((7/10):ℝ) with split149|split149
                        · rcases le_total a ((6/5):ℝ) with split150|split150
                          · rcases le_total j ((11/20):ℝ) with split151|split151
                            · rcases le_total g ((1429/1000):ℝ) with split152|split152
                              · rcases le_total a ((11/10):ℝ) with split153|split153
                                · rcases le_total a ((21/20):ℝ) with split154|split154
                                  · exact cell145 s var joint split108 split154 split136 split152 split93 split151
                                  · exact cell146 s var joint split154 split153 split136 split152 split93 split151
                                · rcases le_total a ((23/20):ℝ) with split155|split155
                                  · exact cell147 s var joint split153 split155 split136 split152 split93 split151
                                  · exact cell148 s var joint split155 split150 split136 split152 split93 split151
                              · rcases le_total a ((11/10):ℝ) with split156|split156
                                · rcases le_total a ((21/20):ℝ) with split157|split157
                                  · exact cell149 s var joint split108 split157 split152 split107 split93 split151
                                  · exact cell150 s var joint split157 split156 split152 split107 split93 split151
                                · rcases le_total a ((23/20):ℝ) with split158|split158
                                  · exact cell151 s var joint split156 split158 split152 split107 split93 split151
                                  · exact cell152 s var joint split158 split150 split152 split107 split93 split151
                            · exact cell153 s var joint split108 split150 split136 split107 split151 split149
                          · rcases le_total a ((13/10):ℝ) with split159|split159
                            · rcases le_total a ((5/4):ℝ) with split160|split160
                              · rcases le_total a ((49/40):ℝ) with split161|split161
                                · exact cell154 s var joint split150 split161 split136 split107 split93 split149
                                · exact cell155 s var joint split161 split160 split136 split107 split93 split149
                              · rcases le_total g ((1429/1000):ℝ) with split162|split162
                                · exact cell156 s var joint split160 split159 split136 split162 split93 split149
                                · exact cell157 s var joint split160 split159 split162 split107 split93 split149
                            · rcases le_total a ((27/20):ℝ) with split163|split163
                              · rcases le_total g ((1429/1000):ℝ) with split164|split164
                                · exact cell158 s var joint split159 split163 split136 split164 split93 split149
                                · exact cell159 s var joint split159 split163 split164 split107 split93 split149
                              · rcases le_total g ((1429/1000):ℝ) with split165|split165
                                · rcases le_total a ((11/8):ℝ) with split166|split166
                                  · exact cell160 s var joint split163 split166 split136 split165 split93 split149
                                  · exact cell161 s var joint split166 split92 split136 split165 split93 split149
                                · rcases le_total j ((11/20):ℝ) with split167|split167
                                  · rcases le_total j ((19/40):ℝ) with split168|split168
                                    · exact cell162 s var joint split163 split92 split165 split107 split93 split168
                                    · exact cell163 s var joint split163 split92 split165 split107 split168 split167
                                  · exact cell164 s var joint split163 split92 split165 split107 split167 split149
                        · exact cell165 s var joint split108 split92 split136 split107 split149 ju
                  · rcases le_total a ((19/20):ℝ) with split169|split169
                    · rcases le_total j ((7/10):ℝ) with split170|split170
                      · rcases le_total g ((443/250):ℝ) with split171|split171
                        · rcases le_total j ((11/20):ℝ) with split172|split172
                          · exact cell166 s var joint split68 split169 split107 split171 split93 split172
                          · rcases le_total a ((29/40):ℝ) with split173|split173
                            · exact cell167 s var joint split68 split173 split107 split171 split172 split170
                            · rcases le_total a ((837/1000):ℝ) with split174|split174
                              · rcases le_total a ((781/1000):ℝ) with split175|split175
                                · exact cell168 s var joint split173 split175 split107 split171 split172 split170
                                · exact cell169 s var joint split175 split174 split107 split171 split172 split170
                              · rcases le_total a ((447/500):ℝ) with split176|split176
                                · exact cell170 s var joint split174 split176 split107 split171 split172 split170
                                · exact cell171 s var joint split176 split169 split107 split171 split172 split170
                        · exact cell172 s var joint split68 split169 split171 split2 split93 split170
                      · exact cell173 s var joint split68 split169 split107 split2 split170 ju
                    · rcases le_total g ((443/250):ℝ) with split177|split177
                      · rcases le_total a ((47/40):ℝ) with split178|split178
                        · rcases le_total j ((7/10):ℝ) with split179|split179
                          · rcases le_total g ((829/500):ℝ) with split180|split180
                            · rcases le_total a ((1063/1000):ℝ) with split181|split181
                              · rcases le_total a ((1007/1000):ℝ) with split182|split182
                                · exact cell174 s var joint split169 split182 split107 split180 split93 split179
                                · exact cell175 s var joint split182 split181 split107 split180 split93 split179
                              · rcases le_total a ((1119/1000):ℝ) with split183|split183
                                · exact cell176 s var joint split181 split183 split107 split180 split93 split179
                                · exact cell177 s var joint split183 split178 split107 split180 split93 split179
                            · rcases le_total a ((1063/1000):ℝ) with split184|split184
                              · exact cell178 s var joint split169 split184 split180 split177 split93 split179
                              · rcases le_total a ((1119/1000):ℝ) with split185|split185
                                · exact cell179 s var joint split184 split185 split180 split177 split93 split179
                                · exact cell180 s var joint split185 split178 split180 split177 split93 split179
                          · exact cell181 s var joint split169 split178 split107 split177 split179 ju
                        · rcases le_total j ((7/10):ℝ) with split186|split186
                          · rcases le_total a ((161/125):ℝ) with split187|split187
                            · rcases le_total a ((154/125):ℝ) with split188|split188
                              · rcases le_total j ((11/20):ℝ) with split189|split189
                                · rcases le_total g ((829/500):ℝ) with split190|split190
                                  · exact cell182 s var joint split178 split188 split107 split190 split93 split189
                                  · exact cell183 s var joint split178 split188 split190 split177 split93 split189
                                · exact cell184 s var joint split178 split188 split107 split177 split189 split186
                              · rcases le_total j ((11/20):ℝ) with split191|split191
                                · rcases le_total g ((829/500):ℝ) with split192|split192
                                  · exact cell185 s var joint split188 split187 split107 split192 split93 split191
                                  · exact cell186 s var joint split188 split187 split192 split177 split93 split191
                                · exact cell187 s var joint split188 split187 split107 split177 split191 split186
                            · rcases le_total a ((168/125):ℝ) with split193|split193
                              · rcases le_total j ((11/20):ℝ) with split194|split194
                                · rcases le_total g ((829/500):ℝ) with split195|split195
                                  · rcases le_total a ((329/250):ℝ) with split196|split196
                                    · exact cell188 s var joint split187 split196 split107 split195 split93 split194
                                    · exact cell189 s var joint split196 split193 split107 split195 split93 split194
                                  · exact cell190 s var joint split187 split193 split195 split177 split93 split194
                                · exact cell191 s var joint split187 split193 split107 split177 split194 split186
                              · rcases le_total j ((11/20):ℝ) with split197|split197
                                · rcases le_total g ((829/500):ℝ) with split198|split198
                                  · rcases le_total a ((343/250):ℝ) with split199|split199
                                    · exact cell192 s var joint split193 split199 split107 split198 split93 split197
                                    · exact cell193 s var joint split199 split92 split107 split198 split93 split197
                                  · exact cell194 s var joint split193 split92 split198 split177 split93 split197
                                · exact cell195 s var joint split193 split92 split107 split177 split197 split186
                          · exact cell196 s var joint split178 split92 split107 split177 split186 ju
                      · rcases le_total a ((47/40):ℝ) with split200|split200
                        · rcases le_total g ((943/500):ℝ) with split201|split201
                          · rcases le_total j ((7/10):ℝ) with split202|split202
                            · rcases le_total a ((1063/1000):ℝ) with split203|split203
                              · rcases le_total a ((1007/1000):ℝ) with split204|split204
                                · exact cell197 s var joint split169 split204 split177 split201 split93 split202
                                · exact cell198 s var joint split204 split203 split177 split201 split93 split202
                              · rcases le_total a ((1119/1000):ℝ) with split205|split205
                                · exact cell199 s var joint split203 split205 split177 split201 split93 split202
                                · exact cell200 s var joint split205 split200 split177 split201 split93 split202
                            · exact cell201 s var joint split169 split200 split177 split201 split202 ju
                          · rcases le_total a ((1063/1000):ℝ) with split206|split206
                            · exact cell202 s var joint split169 split206 split201 split2 split93 ju
                            · rcases le_total a ((1119/1000):ℝ) with split207|split207
                              · exact cell203 s var joint split206 split207 split201 split2 split93 ju
                              · exact cell204 s var joint split207 split200 split201 split2 split93 ju
                        · rcases le_total a ((161/125):ℝ) with split208|split208
                          · rcases le_total a ((154/125):ℝ) with split209|split209
                            · rcases le_total j ((7/10):ℝ) with split210|split210
                              · rcases le_total j ((11/20):ℝ) with split211|split211
                                · exact cell205 s var joint split200 split209 split177 split2 split93 split211
                                · exact cell206 s var joint split200 split209 split177 split2 split211 split210
                              · exact cell207 s var joint split200 split209 split177 split2 split210 ju
                            · rcases le_total j ((7/10):ℝ) with split212|split212
                              · rcases le_total j ((11/20):ℝ) with split213|split213
                                · exact cell208 s var joint split209 split208 split177 split2 split93 split213
                                · exact cell209 s var joint split209 split208 split177 split2 split213 split212
                              · exact cell210 s var joint split209 split208 split177 split2 split212 ju
                          · rcases le_total j ((7/10):ℝ) with split214|split214
                            · rcases le_total a ((168/125):ℝ) with split215|split215
                              · rcases le_total j ((11/20):ℝ) with split216|split216
                                · exact cell211 s var joint split208 split215 split177 split2 split93 split216
                                · rcases le_total a ((329/250):ℝ) with split217|split217
                                  · exact cell212 s var joint split208 split217 split177 split2 split216 split214
                                  · exact cell213 s var joint split217 split215 split177 split2 split216 split214
                              · rcases le_total j ((11/20):ℝ) with split218|split218
                                · exact cell214 s var joint split215 split92 split177 split2 split93 split218
                                · rcases le_total j ((5/8):ℝ) with split219|split219
                                  · rcases le_total g ((943/500):ℝ) with split220|split220
                                    · exact cell215 s var joint split215 split92 split177 split220 split218 split219
                                    · exact cell216 s var joint split215 split92 split220 split2 split218 split219
                                  · exact cell217 s var joint split215 split92 split177 split2 split219 split214
                            · exact cell218 s var joint split208 split92 split177 split2 split214 ju
              · rcases le_total g ((1543/1000):ℝ) with split221|split221
                · rcases le_total g ((263/200):ℝ) with split222|split222
                  · rcases le_total g ((1201/1000):ℝ) with split223|split223
                    · exact cell219 s var joint split92 au split3 split223 split67 ju
                    · exact cell220 s var joint split92 au split223 split222 split67 ju
                  · rcases le_total g ((1429/1000):ℝ) with split224|split224
                    · rcases le_total j ((5/8):ℝ) with split225|split225
                      · rcases le_total g ((343/250):ℝ) with split226|split226
                        · exact cell221 s var joint split92 au split222 split226 split67 split225
                        · exact cell222 s var joint split92 au split226 split224 split67 split225
                      · exact cell223 s var joint split92 au split222 split224 split225 ju
                    · rcases le_total j ((5/8):ℝ) with split227|split227
                      · rcases le_total a ((29/20):ℝ) with split228|split228
                        · exact cell224 s var joint split92 split228 split224 split221 split67 split227
                        · exact cell225 s var joint split228 au split224 split221 split67 split227
                      · exact cell226 s var joint split92 au split224 split221 split227 ju
                · rcases le_total g ((443/250):ℝ) with split229|split229
                  · rcases le_total j ((5/8):ℝ) with split230|split230
                    · rcases le_total g ((829/500):ℝ) with split231|split231
                      · rcases le_total a ((29/20):ℝ) with split232|split232
                        · exact cell227 s var joint split92 split232 split221 split231 split67 split230
                        · exact cell228 s var joint split232 au split221 split231 split67 split230
                      · rcases le_total a ((29/20):ℝ) with split233|split233
                        · rcases le_total g ((343/200):ℝ) with split234|split234
                          · exact cell229 s var joint split92 split233 split231 split234 split67 split230
                          · exact cell230 s var joint split92 split233 split234 split229 split67 split230
                        · exact cell231 s var joint split233 au split231 split229 split67 split230
                    · exact cell232 s var joint split92 au split221 split229 split230 ju
                  · rcases le_total g ((943/500):ℝ) with split235|split235
                    · rcases le_total a ((29/20):ℝ) with split236|split236
                      · rcases le_total j ((5/8):ℝ) with split237|split237
                        · rcases le_total j ((2/5):ℝ) with split238|split238
                          · exact cell233 s var joint split92 split236 split229 split235 split67 split238
                          · rcases le_total g ((1829/1000):ℝ) with split239|split239
                            · exact cell234 s var joint split92 split236 split229 split239 split238 split237
                            · exact cell235 s var joint split92 split236 split239 split235 split238 split237
                        · exact cell236 s var joint split92 split236 split229 split235 split237 ju
                      · exact cell237 s var joint split236 au split229 split235 split67 ju
                    · rcases le_total a ((29/20):ℝ) with split240|split240
                      · rcases le_total j ((5/8):ℝ) with split241|split241
                        · exact cell238 s var joint split92 split240 split235 split2 split67 split241
                        · exact cell239 s var joint split92 split240 split235 split2 split241 ju
                      · exact cell240 s var joint split240 au split235 split2 split67 ju
    · rcases le_total j ((23/100):ℝ) with split242|split242
      · exact cell241 s var joint al au split2 split1 jl split242
      · rcases le_total j ((1/4):ℝ) with split243|split243
        · exact cell242 s var joint al au split2 split1 split242 split243
        · rcases le_total a ((1/2):ℝ) with split244|split244
          · exact cell243 s var joint al split244 split2 split1 split243 ju
          · rcases le_total j ((2/5):ℝ) with split245|split245
            · exact cell244 s var joint split244 au split2 split1 split243 split245
            · rcases le_total g ((49/20):ℝ) with split246|split246
              · rcases le_total a (1:ℝ) with split247|split247
                · exact cell245 s var joint split244 split247 split2 split246 split245 ju
                · rcases le_total a ((7/5):ℝ) with split248|split248
                  · rcases le_total g ((89/40):ℝ) with split249|split249
                    · rcases le_total a ((6/5):ℝ) with split250|split250
                      · rcases le_total a ((11/10):ℝ) with split251|split251
                        · exact cell246 s var joint split247 split251 split2 split249 split245 ju
                        · rcases le_total j ((7/10):ℝ) with split252|split252
                          · exact cell247 s var joint split251 split250 split2 split249 split245 split252
                          · exact cell248 s var joint split251 split250 split2 split249 split252 ju
                      · rcases le_total a ((13/10):ℝ) with split253|split253
                        · rcases le_total j ((7/10):ℝ) with split254|split254
                          · rcases le_total j ((11/20):ℝ) with split255|split255
                            · exact cell249 s var joint split250 split253 split2 split249 split245 split255
                            · exact cell250 s var joint split250 split253 split2 split249 split255 split254
                          · rcases le_total a ((5/4):ℝ) with split256|split256
                            · exact cell251 s var joint split250 split256 split2 split249 split254 ju
                            · exact cell252 s var joint split256 split253 split2 split249 split254 ju
                        · rcases le_total j ((7/10):ℝ) with split257|split257
                          · rcases le_total j ((11/20):ℝ) with split258|split258
                            · exact cell253 s var joint split253 split248 split2 split249 split245 split258
                            · rcases le_total a ((27/20):ℝ) with split259|split259
                              · exact cell254 s var joint split253 split259 split2 split249 split258 split257
                              · exact cell255 s var joint split259 split248 split2 split249 split258 split257
                          · rcases le_total a ((27/20):ℝ) with split260|split260
                            · exact cell256 s var joint split253 split260 split2 split249 split257 ju
                            · exact cell257 s var joint split260 split248 split2 split249 split257 ju
                    · rcases le_total a ((6/5):ℝ) with split261|split261
                      · exact cell258 s var joint split247 split261 split249 split246 split245 ju
                      · rcases le_total a ((13/10):ℝ) with split262|split262
                        · exact cell259 s var joint split261 split262 split249 split246 split245 ju
                        · rcases le_total j ((7/10):ℝ) with split263|split263
                          · exact cell260 s var joint split262 split248 split249 split246 split245 split263
                          · rcases le_total a ((27/20):ℝ) with split264|split264
                            · exact cell261 s var joint split262 split264 split249 split246 split263 ju
                            · exact cell262 s var joint split264 split248 split249 split246 split263 ju
                  · rcases le_total g ((89/40):ℝ) with split265|split265
                    · rcases le_total j ((7/10):ℝ) with split266|split266
                      · rcases le_total j ((11/20):ℝ) with split267|split267
                        · exact cell263 s var joint split248 au split2 split265 split245 split267
                        · rcases le_total a ((29/20):ℝ) with split268|split268
                          · rcases le_total j ((5/8):ℝ) with split269|split269
                            · exact cell264 s var joint split248 split268 split2 split265 split267 split269
                            · exact cell265 s var joint split248 split268 split2 split265 split269 split266
                          · rcases le_total j ((5/8):ℝ) with split270|split270
                            · exact cell266 s var joint split268 au split2 split265 split267 split270
                            · rcases le_total g ((2113/1000):ℝ) with split271|split271
                              · exact cell267 s var joint split268 au split2 split271 split270 split266
                              · exact cell268 s var joint split268 au split271 split265 split270 split266
                      · rcases le_total a ((29/20):ℝ) with split272|split272
                        · exact cell269 s var joint split248 split272 split2 split265 split266 ju
                        · exact cell270 s var joint split272 au split2 split265 split266 ju
                    · rcases le_total j ((7/10):ℝ) with split273|split273
                      · exact cell271 s var joint split248 au split265 split246 split245 split273
                      · rcases le_total a ((29/20):ℝ) with split274|split274
                        · exact cell272 s var joint split248 split274 split265 split246 split273 ju
                        · rcases le_total j ((17/20):ℝ) with split275|split275
                          · rcases le_total j ((31/40):ℝ) with split276|split276
                            · exact cell273 s var joint split274 au split265 split246 split273 split276
                            · exact cell274 s var joint split274 au split265 split246 split276 split275
                          · exact cell275 s var joint split274 au split265 split246 split275 ju
              · rcases le_total a (1:ℝ) with split277|split277
                · exact cell276 s var joint split244 split277 split246 split1 split245 ju
                · rcases le_total a ((7/5):ℝ) with split278|split278
                  · exact cell277 s var joint split277 split278 split246 split1 split245 ju
                  · rcases le_total j ((7/10):ℝ) with split279|split279
                    · exact cell278 s var joint split278 au split246 split1 split245 split279
                    · rcases le_total j ((17/20):ℝ) with split280|split280
                      · rcases le_total a ((29/20):ℝ) with split281|split281
                        · exact cell279 s var joint split278 split281 split246 split1 split279 split280
                        · exact cell280 s var joint split281 au split246 split1 split279 split280
                      · exact cell281 s var joint split278 au split246 split1 split280 ju
  · rcases le_total g ((77/20):ℝ) with split282|split282
    · exact cell282 s var joint al au split1 split282 jl ju
    · exact cell283 s var joint al au split282 gu jl ju
end Borcea.ScaledDrift.Interior300

namespace Borcea
open BorceaVariance

theorem EndpointViolation.moderate_two_fifths_to_three_halves {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2/5≤a) (hA : a≤3/2)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  have hlo : 1/100≤(mean (reciprocalFamily a ζ)).re := by
    by_contra! h
    have out := v.hundredth_radius_gt_six_from300 hm ζ hζ h.le
    linarith only [out,hA]
  exact ScaledDrift.Interior300.physical hm ScaledDrift.Interior300.covers v ζ hζ ha hA hlo scale

end Borcea
