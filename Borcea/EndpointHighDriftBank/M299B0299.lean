import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3870 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3870k8 : fixed f3870 64 8=326256290561 :=
  step (rfl : fixed f3870 64 0=0) (by decide +kernel : part f3870 64 0 8=326256290561)

private theorem p3870k16 : fixed f3870 64 16=2661848985346 :=
  step p3870k8 (by decide +kernel : part f3870 64 8 8=2335592694785)

private theorem p3870k24 : fixed f3870 64 24=5651253203107 :=
  step p3870k16 (by decide +kernel : part f3870 64 16 8=2989404217761)

private theorem p3870k32 : fixed f3870 64 32=7773475020910 :=
  step p3870k24 (by decide +kernel : part f3870 64 24 8=2122221817803)

private theorem p3870k40 : fixed f3870 64 40=9960532741147 :=
  step p3870k32 (by decide +kernel : part f3870 64 32 8=2187057720237)

private theorem p3870k48 : fixed f3870 64 48=13008164854011 :=
  step p3870k40 (by decide +kernel : part f3870 64 40 8=3047632112864)

private theorem p3870k53 : fixed f3870 64 53=17795416187484 :=
  step p3870k48 (by decide +kernel : part f3870 64 48 5=4787251333473)

theorem n3870 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,53,0,(3/4),(913/10000),0,1⟩ :=
  of_fixed p3870k53 (by decide +kernel)

private def f3871 : Frame := frame ((⟨⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3871k8 : fixed f3871 32 8=159254219503 :=
  step (rfl : fixed f3871 32 0=0) (by decide +kernel : part f3871 32 0 8=159254219503)

private theorem p3871k16 : fixed f3871 32 16=404081594278 :=
  step p3871k8 (by decide +kernel : part f3871 32 8 8=244827374775)

private theorem p3871k24 : fixed f3871 32 24=658929344609 :=
  step p3871k16 (by decide +kernel : part f3871 32 16 8=254847750331)

private theorem p3871k27 : fixed f3871 32 27=1079582512221 :=
  step p3871k24 (by decide +kernel : part f3871 32 24 3=420653167612)

theorem n3871 : priced ⟨⟨⟨(78907/100000),(339/400)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,27,0,(3/4),(493/5000),0,1⟩ :=
  of_fixed p3871k27 (by decide +kernel)

private def f3872 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(5/8)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3872k8 : fixed f3872 32 8=142967757343 :=
  step (rfl : fixed f3872 32 0=0) (by decide +kernel : part f3872 32 0 8=142967757343)

private theorem p3872k16 : fixed f3872 32 16=291928535400 :=
  step p3872k8 (by decide +kernel : part f3872 32 8 8=148960778057)

private theorem p3872k24 : fixed f3872 32 24=332188737872 :=
  step p3872k16 (by decide +kernel : part f3872 32 16 8=40260202472)

private theorem p3872k27 : fixed f3872 32 27=529320364559 :=
  step p3872k24 (by decide +kernel : part f3872 32 24 3=197131626687)

theorem n3872 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(5/8)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,27,0,(83/100),(913/10000),0,1⟩ :=
  of_fixed p3872k27 (by decide +kernel)

private def f3873 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3873k8 : fixed f3873 32 8=139688857662 :=
  step (rfl : fixed f3873 32 0=0) (by decide +kernel : part f3873 32 0 8=139688857662)

private theorem p3873k16 : fixed f3873 32 16=298980931587 :=
  step p3873k8 (by decide +kernel : part f3873 32 8 8=159292073925)

private theorem p3873k24 : fixed f3873 32 24=419115076011 :=
  step p3873k16 (by decide +kernel : part f3873 32 16 8=120134144424)

private theorem p3873k27 : fixed f3873 32 27=631678897909 :=
  step p3873k24 (by decide +kernel : part f3873 32 24 3=212563821898)

theorem n3873 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,27,0,(83/100),(913/10000),0,1⟩ :=
  of_fixed p3873k27 (by decide +kernel)

private def f3874 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3874k8 : fixed f3874 64 8=308093679821 :=
  step (rfl : fixed f3874 64 0=0) (by decide +kernel : part f3874 64 0 8=308093679821)

private theorem p3874k16 : fixed f3874 64 16=2156581412800 :=
  step p3874k8 (by decide +kernel : part f3874 64 8 8=1848487732979)

private theorem p3874k24 : fixed f3874 64 24=3908251435859 :=
  step p3874k16 (by decide +kernel : part f3874 64 16 8=1751670023059)

private theorem p3874k32 : fixed f3874 64 32=4782047872334 :=
  step p3874k24 (by decide +kernel : part f3874 64 24 8=873796436475)

private theorem p3874k40 : fixed f3874 64 40=5506765110671 :=
  step p3874k32 (by decide +kernel : part f3874 64 32 8=724717238337)

private theorem p3874k48 : fixed f3874 64 48=6618746771557 :=
  step p3874k40 (by decide +kernel : part f3874 64 40 8=1111981660886)

private theorem p3874k55 : fixed f3874 64 55=10863534154288 :=
  step p3874k48 (by decide +kernel : part f3874 64 48 7=4244787382731)

theorem n3874 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,55,0,(909/1000),(1141/10000),0,1⟩ :=
  of_fixed p3874k55 (by decide +kernel)

private def f3877 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3877k8 : fixed f3877 64 8=321630571332 :=
  step (rfl : fixed f3877 64 0=0) (by decide +kernel : part f3877 64 0 8=321630571332)

private theorem p3877k16 : fixed f3877 64 16=2524660556126 :=
  step p3877k8 (by decide +kernel : part f3877 64 8 8=2203029984794)

private theorem p3877k24 : fixed f3877 64 24=5139113942332 :=
  step p3877k16 (by decide +kernel : part f3877 64 16 8=2614453386206)

private theorem p3877k32 : fixed f3877 64 32=6833606955049 :=
  step p3877k24 (by decide +kernel : part f3877 64 24 8=1694493012717)

private theorem p3877k40 : fixed f3877 64 40=8468486581762 :=
  step p3877k32 (by decide +kernel : part f3877 64 32 8=1634879626713)

private theorem p3877k48 : fixed f3877 64 48=10313837777395 :=
  step p3877k40 (by decide +kernel : part f3877 64 40 8=1845351195633)

private theorem p3877k53 : fixed f3877 64 53=13177141648911 :=
  step p3877k48 (by decide +kernel : part f3877 64 48 5=2863303871516)

theorem n3877 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,53,0,(491/500),(23/200),0,1⟩ :=
  of_fixed p3877k53 (by decide +kernel)

end Borcea.HighDrift.Light.L299
