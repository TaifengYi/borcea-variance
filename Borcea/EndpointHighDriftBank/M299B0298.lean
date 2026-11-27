import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3857 : Frame := frame ((⟨⟨⟨(491/800),(64297/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (31/40)

private theorem p3857k8 : fixed f3857 64 8=337493694221 :=
  step (rfl : fixed f3857 64 0=0) (by decide +kernel : part f3857 64 0 8=337493694221)

private theorem p3857k16 : fixed f3857 64 16=3025234820020 :=
  step p3857k8 (by decide +kernel : part f3857 64 8 8=2687741125799)

private theorem p3857k24 : fixed f3857 64 24=7137108733580 :=
  step p3857k16 (by decide +kernel : part f3857 64 16 8=4111873913560)

private theorem p3857k32 : fixed f3857 64 32=10705935937034 :=
  step p3857k24 (by decide +kernel : part f3857 64 24 8=3568827203454)

private theorem p3857k40 : fixed f3857 64 40=14795830395299 :=
  step p3857k32 (by decide +kernel : part f3857 64 32 8=4089894458265)

private theorem p3857k48 : fixed f3857 64 48=18937543537739 :=
  step p3857k40 (by decide +kernel : part f3857 64 40 8=4141713142440)

private theorem p3857k51 : fixed f3857 64 51=21634654782355 :=
  step p3857k48 (by decide +kernel : part f3857 64 48 3=2697111244616)

theorem n3857 : priced ⟨⟨⟨(491/800),(64297/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,51,(31/40),(411/500),(921/10000),0,1⟩ :=
  of_fixed p3857k51 (by decide +kernel)

private def f3858 : Frame := frame ((⟨⟨⟨(64297/100000),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (3/4)

private theorem p3858k8 : fixed f3858 64 8=335750869262 :=
  step (rfl : fixed f3858 64 0=0) (by decide +kernel : part f3858 64 0 8=335750869262)

private theorem p3858k16 : fixed f3858 64 16=2966115661930 :=
  step p3858k8 (by decide +kernel : part f3858 64 8 8=2630364792668)

private theorem p3858k24 : fixed f3858 64 24=6881826586351 :=
  step p3858k16 (by decide +kernel : part f3858 64 16 8=3915710924421)

private theorem p3858k32 : fixed f3858 64 32=10178848539176 :=
  step p3858k24 (by decide +kernel : part f3858 64 24 8=3297021952825)

private theorem p3858k40 : fixed f3858 64 40=13900447131441 :=
  step p3858k32 (by decide +kernel : part f3858 64 32 8=3721598592265)

private theorem p3858k48 : fixed f3858 64 48=17909785478132 :=
  step p3858k40 (by decide +kernel : part f3858 64 40 8=4009338346691)

private theorem p3858k52 : fixed f3858 64 52=21893307891884 :=
  step p3858k48 (by decide +kernel : part f3858 64 48 4=3983522413752)

theorem n3858 : priced ⟨⟨⟨(64297/100000),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,52,(3/4),(411/500),(113/1250),0,1⟩ :=
  of_fixed p3858k52 (by decide +kernel)

private def f3859 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (3/4)

private theorem p3859k8 : fixed f3859 32 8=171483671311 :=
  step (rfl : fixed f3859 32 0=0) (by decide +kernel : part f3859 32 0 8=171483671311)

private theorem p3859k16 : fixed f3859 32 16=483004164237 :=
  step p3859k8 (by decide +kernel : part f3859 32 8 8=311520492926)

private theorem p3859k24 : fixed f3859 32 24=752810017630 :=
  step p3859k16 (by decide +kernel : part f3859 32 16 8=269805853393)

private theorem p3859k26 : fixed f3859 32 26=906782963834 :=
  step p3859k24 (by decide +kernel : part f3859 32 24 2=153972946204)

theorem n3859 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,26,(3/4),(411/500),(863/10000),0,1⟩ :=
  of_fixed p3859k26 (by decide +kernel)

private def f3860 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (29/40)

private theorem p3860k8 : fixed f3860 32 8=184454593138 :=
  step (rfl : fixed f3860 32 0=0) (by decide +kernel : part f3860 32 0 8=184454593138)

private theorem p3860k16 : fixed f3860 32 16=532167735092 :=
  step p3860k8 (by decide +kernel : part f3860 32 8 8=347713141954)

private theorem p3860k24 : fixed f3860 32 24=745210007172 :=
  step p3860k16 (by decide +kernel : part f3860 32 16 8=213042272080)

private theorem p3860k26 : fixed f3860 32 26=984407476436 :=
  step p3860k24 (by decide +kernel : part f3860 32 24 2=239197469264)

theorem n3860 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,26,(29/40),(909/1000),(403/5000),0,1⟩ :=
  of_fixed p3860k26 (by decide +kernel)

private def f3863 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3863k8 : fixed f3863 128 8=389890959212 :=
  step (rfl : fixed f3863 128 0=0) (by decide +kernel : part f3863 128 0 8=389890959212)

private theorem p3863k16 : fixed f3863 128 16=5301723822294 :=
  step p3863k8 (by decide +kernel : part f3863 128 8 8=4911832863082)

private theorem p3863k24 : fixed f3863 128 24=20701359603305 :=
  step p3863k16 (by decide +kernel : part f3863 128 16 8=15399635781011)

private theorem p3863k32 : fixed f3863 128 32=46910755402099 :=
  step p3863k24 (by decide +kernel : part f3863 128 24 8=26209395798794)

private theorem p3863k40 : fixed f3863 128 40=78515874235334 :=
  step p3863k32 (by decide +kernel : part f3863 128 32 8=31605118833235)

private theorem p3863k48 : fixed f3863 128 48=109720029739709 :=
  step p3863k40 (by decide +kernel : part f3863 128 40 8=31204155504375)

private theorem p3863k56 : fixed f3863 128 56=137886921706632 :=
  step p3863k48 (by decide +kernel : part f3863 128 48 8=28166891966923)

private theorem p3863k64 : fixed f3863 128 64=163660513445229 :=
  step p3863k56 (by decide +kernel : part f3863 128 56 8=25773591738597)

private theorem p3863k72 : fixed f3863 128 72=190274523972802 :=
  step p3863k64 (by decide +kernel : part f3863 128 64 8=26614010527573)

private theorem p3863k80 : fixed f3863 128 80=225137213472475 :=
  step p3863k72 (by decide +kernel : part f3863 128 72 8=34862689499673)

private theorem p3863k88 : fixed f3863 128 88=258574216016083 :=
  step p3863k80 (by decide +kernel : part f3863 128 80 8=33437002543608)

private theorem p3863k96 : fixed f3863 128 96=297831467467233 :=
  step p3863k88 (by decide +kernel : part f3863 128 88 8=39257251451150)

private theorem p3863k104 : fixed f3863 128 104=370657404445204 :=
  step p3863k96 (by decide +kernel : part f3863 128 96 8=72825936977971)

theorem n3863 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,128,104,0,(83/100),(21/250),0,1⟩ :=
  of_fixed p3863k104 (by decide +kernel)

private def f3864 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3864k8 : fixed f3864 32 8=162702701810 :=
  step (rfl : fixed f3864 32 0=0) (by decide +kernel : part f3864 32 0 8=162702701810)

private theorem p3864k16 : fixed f3864 32 16=424788951768 :=
  step p3864k8 (by decide +kernel : part f3864 32 8 8=262086249958)

private theorem p3864k24 : fixed f3864 32 24=646868426266 :=
  step p3864k16 (by decide +kernel : part f3864 32 16 8=222079474498)

private theorem p3864k26 : fixed f3864 32 26=788859003928 :=
  step p3864k24 (by decide +kernel : part f3864 32 24 2=141990577662)

theorem n3864 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(1/2),(5/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,26,0,(83/100),(21/250),0,1⟩ :=
  of_fixed p3864k26 (by decide +kernel)

private def f3865 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3865k8 : fixed f3865 64 8=321664154390 :=
  step (rfl : fixed f3865 64 0=0) (by decide +kernel : part f3865 64 0 8=321664154390)

private theorem p3865k16 : fixed f3865 64 16=2525609760736 :=
  step p3865k8 (by decide +kernel : part f3865 64 8 8=2203945606346)

private theorem p3865k24 : fixed f3865 64 24=5142561346884 :=
  step p3865k16 (by decide +kernel : part f3865 64 16 8=2616951586148)

private theorem p3865k32 : fixed f3865 64 32=6839753862655 :=
  step p3865k24 (by decide +kernel : part f3865 64 24 8=1697192515771)

private theorem p3865k40 : fixed f3865 64 40=8477881998981 :=
  step p3865k32 (by decide +kernel : part f3865 64 32 8=1638128136326)

private theorem p3865k48 : fixed f3865 64 48=10327384473116 :=
  step p3865k40 (by decide +kernel : part f3865 64 40 8=1849502474135)

private theorem p3865k53 : fixed f3865 64 53=13196739467961 :=
  step p3865k48 (by decide +kernel : part f3865 64 48 5=2869354994845)

theorem n3865 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(5/8),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,53,0,(909/1000),(21/200),0,1⟩ :=
  of_fixed p3865k53 (by decide +kernel)

end Borcea.HighDrift.Light.L299
