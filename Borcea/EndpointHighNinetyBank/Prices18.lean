import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f563 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f563_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f563 := by decide +kernel

private theorem p563k8 : fixed f563 64 8=331133246853 :=
  step (rfl : fixed f563 64 0=0) (by decide +kernel : part f563 64 0 8=331133246853)

private theorem p563k16 : fixed f563 64 16=2790265937441 :=
  step p563k8 (by decide +kernel : part f563 64 8 8=2459132690588)

private theorem p563k24 : fixed f563 64 24=5984985195779 :=
  step p563k16 (by decide +kernel : part f563 64 16 8=3194719258338)

private theorem p563k32 : fixed f563 64 32=7974572293116 :=
  step p563k24 (by decide +kernel : part f563 64 24 8=1989587097337)

private theorem p563k40 : fixed f563 64 40=9186238618910 :=
  step p563k32 (by decide +kernel : part f563 64 32 8=1211666325794)

private theorem p563k48 : fixed f563 64 48=10877163834167 :=
  step p563k40 (by decide +kernel : part f563 64 40 8=1690925215257)

private theorem p563k56 : fixed f563 64 56=25794269847216 :=
  step p563k48 (by decide +kernel : part f563 64 48 8=14917106013049)

theorem n563 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 56=25794269847216 := f563_eq ▸ p563k56

private def f565 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1780694201) 31250000), (Rat.mk' (439591) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f565_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f565 := by decide +kernel

private theorem p565k8 : fixed f565 128 8=387880940884 :=
  step (rfl : fixed f565 128 0=0) (by decide +kernel : part f565 128 0 8=387880940884)

private theorem p565k16 : fixed f565 128 16=5185857705540 :=
  step p565k8 (by decide +kernel : part f565 128 8 8=4797976764656)

private theorem p565k24 : fixed f565 128 24=19684059094017 :=
  step p565k16 (by decide +kernel : part f565 128 16 8=14498201388477)

private theorem p565k32 : fixed f565 128 32=42915147810872 :=
  step p565k24 (by decide +kernel : part f565 128 24 8=23231088716855)

private theorem p565k40 : fixed f565 128 40=68521790354987 :=
  step p565k32 (by decide +kernel : part f565 128 32 8=25606642544115)

private theorem p565k48 : fixed f565 128 48=90776441077544 :=
  step p565k40 (by decide +kernel : part f565 128 40 8=22254650722557)

private theorem p565k56 : fixed f565 128 56=107627471902235 :=
  step p565k48 (by decide +kernel : part f565 128 48 8=16851030824691)

private theorem p565k64 : fixed f565 128 64=119792710648465 :=
  step p565k56 (by decide +kernel : part f565 128 56 8=12165238746230)

private theorem p565k72 : fixed f565 128 72=128965715551630 :=
  step p565k64 (by decide +kernel : part f565 128 64 8=9173004903165)

private theorem p565k80 : fixed f565 128 80=136930045393284 :=
  step p565k72 (by decide +kernel : part f565 128 72 8=7964329841654)

private theorem p565k88 : fixed f565 128 88=145791847810385 :=
  step p565k80 (by decide +kernel : part f565 128 80 8=8861802417101)

private theorem p565k96 : fixed f565 128 96=160023446805584 :=
  step p565k88 (by decide +kernel : part f565 128 88 8=14231598995199)

private theorem p565k104 : fixed f565 128 104=197685182552526 :=
  step p565k96 (by decide +kernel : part f565 128 96 8=37661735746942)

private theorem p565k112 : fixed f565 128 112=346042802856251 :=
  step p565k104 (by decide +kernel : part f565 128 104 8=148357620303725)

private theorem p565k113 : fixed f565 128 113=382262972052251 :=
  step p565k112 (by decide +kernel : part f565 128 112 1=36220169196000)

theorem n565 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 128 113=382262972052251 := f565_eq ▸ p565k113

private def f566 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (32508706529) 500000000), (Rat.mk' (199) 2), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f566_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f566 := by decide +kernel

private theorem p566k8 : fixed f566 64 8=321260731364 :=
  step (rfl : fixed f566 64 0=0) (by decide +kernel : part f566 64 0 8=321260731364)

private theorem p566k16 : fixed f566 64 16=2489951936163 :=
  step p566k8 (by decide +kernel : part f566 64 8 8=2168691204799)

private theorem p566k24 : fixed f566 64 24=4875203649292 :=
  step p566k16 (by decide +kernel : part f566 64 16 8=2385251713129)

private theorem p566k32 : fixed f566 64 32=6076726205927 :=
  step p566k24 (by decide +kernel : part f566 64 24 8=1201522556635)

private theorem p566k40 : fixed f566 64 40=6679759898791 :=
  step p566k32 (by decide +kernel : part f566 64 32 8=603033692864)

private theorem p566k48 : fixed f566 64 48=7474846218568 :=
  step p566k40 (by decide +kernel : part f566 64 40 8=795086319777)

private theorem p566k56 : fixed f566 64 56=16406002870166 :=
  step p566k48 (by decide +kernel : part f566 64 48 8=8931156651598)

private theorem p566k57 : fixed f566 64 57=20787634913696 :=
  step p566k56 (by decide +kernel : part f566 64 56 1=4381632043530)

theorem n566 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 64 57=20787634913696 := f566_eq ▸ p566k57

private def f569 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f569_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f569 := by decide +kernel

private theorem p569k8 : fixed f569 64 8=343264376929 :=
  step (rfl : fixed f569 64 0=0) (by decide +kernel : part f569 64 0 8=343264376929)

private theorem p569k16 : fixed f569 64 16=3194554157214 :=
  step p569k8 (by decide +kernel : part f569 64 8 8=2851289780285)

private theorem p569k24 : fixed f569 64 24=7634333099416 :=
  step p569k16 (by decide +kernel : part f569 64 16 8=4439778942202)

private theorem p569k32 : fixed f569 64 32=10976408127913 :=
  step p569k24 (by decide +kernel : part f569 64 24 8=3342075028497)

private theorem p569k40 : fixed f569 64 40=13160999328263 :=
  step p569k32 (by decide +kernel : part f569 64 32 8=2184591200350)

private theorem p569k48 : fixed f569 64 48=15494061366266 :=
  step p569k40 (by decide +kernel : part f569 64 40 8=2333062038003)

private theorem p569k56 : fixed f569 64 56=24732424927339 :=
  step p569k48 (by decide +kernel : part f569 64 48 8=9238363561073)

theorem n569 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 56=24732424927339 := f569_eq ▸ p569k56

private def f571 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f571_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f571 := by decide +kernel

private theorem p571k8 : fixed f571 32 8=213192535231 :=
  step (rfl : fixed f571 32 0=0) (by decide +kernel : part f571 32 0 8=213192535231)

private theorem p571k16 : fixed f571 32 16=762078521147 :=
  step p571k8 (by decide +kernel : part f571 32 8 8=548885985916)

private theorem p571k24 : fixed f571 32 24=1108583759692 :=
  step p571k16 (by decide +kernel : part f571 32 16 8=346505238545)

private theorem p571k28 : fixed f571 32 28=1857001898551 :=
  step p571k24 (by decide +kernel : part f571 32 24 4=748418138859)

theorem n571 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 32 28=1857001898551 := f571_eq ▸ p571k28

private def f573 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f573_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f573 := by decide +kernel

private theorem p573k8 : fixed f573 32 8=213192535231 :=
  step (rfl : fixed f573 32 0=0) (by decide +kernel : part f573 32 0 8=213192535231)

private theorem p573k16 : fixed f573 32 16=762078521147 :=
  step p573k8 (by decide +kernel : part f573 32 8 8=548885985916)

private theorem p573k24 : fixed f573 32 24=1108583759692 :=
  step p573k16 (by decide +kernel : part f573 32 16 8=346505238545)

private theorem p573k28 : fixed f573 32 28=1857001898551 :=
  step p573k24 (by decide +kernel : part f573 32 24 4=748418138859)

theorem n573 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 32 28=1857001898551 := f573_eq ▸ p573k28

private def f575 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f575_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f575 := by decide +kernel

private theorem p575k8 : fixed f575 32 8=213192535231 :=
  step (rfl : fixed f575 32 0=0) (by decide +kernel : part f575 32 0 8=213192535231)

private theorem p575k16 : fixed f575 32 16=762078521147 :=
  step p575k8 (by decide +kernel : part f575 32 8 8=548885985916)

private theorem p575k24 : fixed f575 32 24=1108583759692 :=
  step p575k16 (by decide +kernel : part f575 32 16 8=346505238545)

private theorem p575k28 : fixed f575 32 28=1857001898551 :=
  step p575k24 (by decide +kernel : part f575 32 24 4=748418138859)

theorem n575 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 32 28=1857001898551 := f575_eq ▸ p575k28

private def f576 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f576_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f576 := by decide +kernel

private theorem p576k8 : fixed f576 64 8=343264376929 :=
  step (rfl : fixed f576 64 0=0) (by decide +kernel : part f576 64 0 8=343264376929)

private theorem p576k16 : fixed f576 64 16=3194554157214 :=
  step p576k8 (by decide +kernel : part f576 64 8 8=2851289780285)

private theorem p576k24 : fixed f576 64 24=7634333099416 :=
  step p576k16 (by decide +kernel : part f576 64 16 8=4439778942202)

private theorem p576k32 : fixed f576 64 32=10976408127913 :=
  step p576k24 (by decide +kernel : part f576 64 24 8=3342075028497)

private theorem p576k40 : fixed f576 64 40=13160999328263 :=
  step p576k32 (by decide +kernel : part f576 64 32 8=2184591200350)

private theorem p576k48 : fixed f576 64 48=15494061366266 :=
  step p576k40 (by decide +kernel : part f576 64 40 8=2333062038003)

private theorem p576k56 : fixed f576 64 56=24732424927339 :=
  step p576k48 (by decide +kernel : part f576 64 48 8=9238363561073)

theorem n576 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 64 56=24732424927339 := f576_eq ▸ p576k56

private def f578 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f578_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f578 := by decide +kernel

private theorem p578k8 : fixed f578 16 8=35322812124 :=
  step (rfl : fixed f578 16 0=0) (by decide +kernel : part f578 16 0 8=35322812124)

private theorem p578k14 : fixed f578 16 14=68248437737 :=
  step p578k8 (by decide +kernel : part f578 16 8 6=32925625613)

theorem n578 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 16 14=68248437737 := f578_eq ▸ p578k14

private def f580 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f580_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f580 := by decide +kernel

private theorem p580k8 : fixed f580 16 8=35322812124 :=
  step (rfl : fixed f580 16 0=0) (by decide +kernel : part f580 16 0 8=35322812124)

private theorem p580k14 : fixed f580 16 14=68248437737 :=
  step p580k8 (by decide +kernel : part f580 16 8 6=32925625613)

theorem n580 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 16 14=68248437737 := f580_eq ▸ p580k14

private def f581 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f581_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0=f581 := by decide +kernel

private theorem p581k8 : fixed f581 64 8=323212069829 :=
  step (rfl : fixed f581 64 0=0) (by decide +kernel : part f581 64 0 8=323212069829)

private theorem p581k16 : fixed f581 64 16=2538001658591 :=
  step p581k8 (by decide +kernel : part f581 64 8 8=2214789588762)

private theorem p581k24 : fixed f581 64 24=4998346877949 :=
  step p581k16 (by decide +kernel : part f581 64 16 8=2460345219358)

private theorem p581k32 : fixed f581 64 32=6194705703863 :=
  step p581k24 (by decide +kernel : part f581 64 24 8=1196358825914)

private theorem p581k40 : fixed f581 64 40=6706793586806 :=
  step p581k32 (by decide +kernel : part f581 64 32 8=512087882943)

private theorem p581k48 : fixed f581 64 48=7148837069522 :=
  step p581k40 (by decide +kernel : part f581 64 40 8=442043482716)

private theorem p581k56 : fixed f581 64 56=9571275447506 :=
  step p581k48 (by decide +kernel : part f581 64 48 8=2422438377984)

private theorem p581k59 : fixed f581 64 59=17364939662696 :=
  step p581k56 (by decide +kernel : part f581 64 56 3=7793664215190)

theorem n581 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0) 64 59=17364939662696 := f581_eq ▸ p581k59

private def f583 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (755573) 20000), (Rat.mk' (2985) 32), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f583_eq : frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f583 := by decide +kernel

private theorem p583k8 : fixed f583 16 8=59578059472 :=
  step (rfl : fixed f583 16 0=0) (by decide +kernel : part f583 16 0 8=59578059472)

private theorem p583k12 : fixed f583 16 12=86138909382 :=
  step p583k8 (by decide +kernel : part f583 16 8 4=26560849910)

theorem n583 : fixed (frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 16 12=86138909382 := f583_eq ▸ p583k12

private def f585 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (323817) 8000), (Rat.mk' (6169) 64), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f585_eq : frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f585 := by decide +kernel

private theorem p585k8 : fixed f585 16 8=53102203511 :=
  step (rfl : fixed f585 16 0=0) (by decide +kernel : part f585 16 0 8=53102203511)

private theorem p585k14 : fixed f585 16 14=99048846758 :=
  step p585k8 (by decide +kernel : part f585 16 8 6=45946643247)

theorem n585 : fixed (frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 16 14=99048846758 := f585_eq ▸ p585k14

private def f588 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (3346109) 80000), (Rat.mk' (48158) 625), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f588_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f588 := by decide +kernel

private theorem p588k8 : fixed f588 32 8=201639283146 :=
  step (rfl : fixed f588 32 0=0) (by decide +kernel : part f588 32 0 8=201639283146)

private theorem p588k16 : fixed f588 32 16=639600133387 :=
  step p588k8 (by decide +kernel : part f588 32 8 8=437960850241)

private theorem p588k24 : fixed f588 32 24=810145729464 :=
  step p588k16 (by decide +kernel : part f588 32 16 8=170545596077)

private theorem p588k30 : fixed f588 32 30=1556963176572 :=
  step p588k24 (by decide +kernel : part f588 32 24 6=746817447108)

theorem n588 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 32 30=1556963176572 := f588_eq ▸ p588k30

private def f589 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (3346109) 80000), (Rat.mk' (48158) 625), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f589_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ : Slab).box) 0=f589 := by decide +kernel

private theorem p589k8 : fixed f589 64 8=338142171115 :=
  step (rfl : fixed f589 64 0=0) (by decide +kernel : part f589 64 0 8=338142171115)

private theorem p589k16 : fixed f589 64 16=3006769782263 :=
  step p589k8 (by decide +kernel : part f589 64 8 8=2668627611148)

private theorem p589k24 : fixed f589 64 24=6763873275119 :=
  step p589k16 (by decide +kernel : part f589 64 16 8=3757103492856)

private theorem p589k32 : fixed f589 64 32=9169993845627 :=
  step p589k24 (by decide +kernel : part f589 64 24 8=2406120570508)

private theorem p589k40 : fixed f589 64 40=10412671885220 :=
  step p589k32 (by decide +kernel : part f589 64 32 8=1242678039593)

private theorem p589k48 : fixed f589 64 48=11366728179864 :=
  step p589k40 (by decide +kernel : part f589 64 40 8=954056294644)

private theorem p589k56 : fixed f589 64 56=13769778392422 :=
  step p589k48 (by decide +kernel : part f589 64 48 8=2403050212558)

private theorem p589k60 : fixed f589 64 60=20254583814112 :=
  step p589k56 (by decide +kernel : part f589 64 56 4=6484805421690)

theorem n589 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,0⟩ : Slab).box) 0) 64 60=20254583814112 := f589_eq ▸ p589k60

private def f590 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1121549) 20000), (Rat.mk' (199) 2), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f590_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f590 := by decide +kernel

private theorem p590k8 : fixed f590 64 8=316821765815 :=
  step (rfl : fixed f590 64 0=0) (by decide +kernel : part f590 64 0 8=316821765815)

private theorem p590k16 : fixed f590 64 16=2348742394873 :=
  step p590k8 (by decide +kernel : part f590 64 8 8=2031920629058)

private theorem p590k24 : fixed f590 64 24=4329064480236 :=
  step p590k16 (by decide +kernel : part f590 64 16 8=1980322085363)

private theorem p590k32 : fixed f590 64 32=5107608256421 :=
  step p590k24 (by decide +kernel : part f590 64 24 8=778543776185)

private theorem p590k40 : fixed f590 64 40=5351016009657 :=
  step p590k32 (by decide +kernel : part f590 64 32 8=243407753236)

private theorem p590k48 : fixed f590 64 48=5485047718542 :=
  step p590k40 (by decide +kernel : part f590 64 40 8=134031708885)

private theorem p590k56 : fixed f590 64 56=5876415587862 :=
  step p590k48 (by decide +kernel : part f590 64 48 8=391367869320)

private theorem p590k61 : fixed f590 64 61=9004942514024 :=
  step p590k56 (by decide +kernel : part f590 64 56 5=3128526926162)

theorem n590 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 61=9004942514024 := f590_eq ▸ p590k61

end Borcea.HighDrift.Light.Ninety299
