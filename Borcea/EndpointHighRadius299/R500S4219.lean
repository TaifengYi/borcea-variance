import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.R500

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4219 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (20681531) 80000), (Rat.mk' (4605363) 5120), (Rat.mk' (3) 4), (Rat.mk' (23) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4219_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4219 := by decide +kernel

private theorem p4219k8 : fixed f4219 64 8=95296740433 :=
  step (rfl : fixed f4219 64 0=0) (by decide +kernel : part f4219 64 0 8=95296740433)

private theorem p4219k16 : fixed f4219 64 16=125457086872 :=
  step p4219k8 (by decide +kernel : part f4219 64 8 8=30160346439)

private theorem p4219k24 : fixed f4219 64 24=125486851584 :=
  step p4219k16 (by decide +kernel : part f4219 64 16 8=29764712)

private theorem p4219k32 : fixed f4219 64 32=125488285184 :=
  step p4219k24 (by decide +kernel : part f4219 64 24 8=1433600)

private theorem p4219k40 : fixed f4219 64 40=125492188416 :=
  step p4219k32 (by decide +kernel : part f4219 64 32 8=3903232)

private theorem p4219k48 : fixed f4219 64 48=125506944125 :=
  step p4219k40 (by decide +kernel : part f4219 64 40 8=14755709)

private theorem p4219k56 : fixed f4219 64 56=217078694652 :=
  step p4219k48 (by decide +kernel : part f4219 64 48 8=91571750527)

private theorem p4219k59 : fixed f4219 64 59=1118804495922 :=
  step p4219k56 (by decide +kernel : part f4219 64 56 3=901725801270)

theorem n4219 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,1,(1643/10000),0,1⟩ :=
  of_cached_fixed f4219_eq p4219k59 (by decide +kernel)

private def f4220 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (459001179) 1280000), (Rat.mk' (1525107) 1280), (Rat.mk' (3) 4), (Rat.mk' (23) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4220_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4220 := by decide +kernel

private theorem p4220k8 : fixed f4220 32 8=6085094368 :=
  step (rfl : fixed f4220 32 0=0) (by decide +kernel : part f4220 32 0 8=6085094368)

private theorem p4220k16 : fixed f4220 32 16=6085254223 :=
  step p4220k8 (by decide +kernel : part f4220 32 8 8=159855)

private theorem p4220k24 : fixed f4220 32 24=6113097579 :=
  step p4220k16 (by decide +kernel : part f4220 32 16 8=27843356)

private theorem p4220k30 : fixed f4220 32 30=94091407224 :=
  step p4220k24 (by decide +kernel : part f4220 32 24 6=87978309645)

theorem n4220 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(387/2000),0,1⟩ :=
  of_cached_fixed f4220_eq p4220k30 (by decide +kernel)

private def f4224 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (62044593) 160000), (Rat.mk' (10745847) 10240), (Rat.mk' (3) 4), (Rat.mk' (19) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4224_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4224 := by decide +kernel

private theorem p4224k8 : fixed f4224 16 8=683547339 :=
  step (rfl : fixed f4224 16 0=0) (by decide +kernel : part f4224 16 0 8=683547339)

private theorem p4224k15 : fixed f4224 16 15=8824314359 :=
  step p4224k8 (by decide +kernel : part f4224 16 8 7=8140767020)

theorem n4224 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(493/2000),0,1⟩ :=
  of_cached_fixed f4224_eq p4224k15 (by decide +kernel)

private def f4225 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (144770717) 320000), (Rat.mk' (1535121) 1280), (Rat.mk' (3) 4), (Rat.mk' (19) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4225_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(7/8),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4225 := by decide +kernel

private theorem p4225k8 : fixed f4225 128 8=203604070889 :=
  step (rfl : fixed f4225 128 0=0) (by decide +kernel : part f4225 128 0 8=203604070889)

private theorem p4225k16 : fixed f4225 128 16=557150390621 :=
  step p4225k8 (by decide +kernel : part f4225 128 8 8=353546319732)

private theorem p4225k24 : fixed f4225 128 24=580906694228 :=
  step p4225k16 (by decide +kernel : part f4225 128 16 8=23756303607)

private theorem p4225k32 : fixed f4225 128 32=581011468924 :=
  step p4225k24 (by decide +kernel : part f4225 128 24 8=104774696)

private theorem p4225k40 : fixed f4225 128 40=581014491772 :=
  step p4225k32 (by decide +kernel : part f4225 128 32 8=3022848)

private theorem p4225k48 : fixed f4225 128 48=581019988604 :=
  step p4225k40 (by decide +kernel : part f4225 128 40 8=5496832)

private theorem p4225k56 : fixed f4225 128 56=581029040764 :=
  step p4225k48 (by decide +kernel : part f4225 128 48 8=9052160)

private theorem p4225k64 : fixed f4225 128 64=581042926204 :=
  step p4225k56 (by decide +kernel : part f4225 128 56 8=13885440)

private theorem p4225k72 : fixed f4225 128 72=581063119484 :=
  step p4225k64 (by decide +kernel : part f4225 128 64 8=20193280)

private theorem p4225k80 : fixed f4225 128 80=581105377916 :=
  step p4225k72 (by decide +kernel : part f4225 128 72 8=42258432)

private theorem p4225k88 : fixed f4225 128 88=581162406524 :=
  step p4225k80 (by decide +kernel : part f4225 128 80 8=57028608)

private theorem p4225k96 : fixed f4225 128 96=581237301884 :=
  step p4225k88 (by decide +kernel : part f4225 128 88 8=74895360)

private theorem p4225k104 : fixed f4225 128 104=581333455484 :=
  step p4225k96 (by decide +kernel : part f4225 128 96 8=96153600)

private theorem p4225k112 : fixed f4225 128 112=582277638575 :=
  step p4225k104 (by decide +kernel : part f4225 128 104 8=944183091)

private theorem p4225k120 : fixed f4225 128 120=965901117857 :=
  step p4225k112 (by decide +kernel : part f4225 128 112 8=383623479282)

private theorem p4225k124 : fixed f4225 128 124=24517065731654 :=
  step p4225k120 (by decide +kernel : part f4225 128 120 4=23551164613797)

theorem n4225 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(7/8),1⟩,⟨(3/4),(19/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,124,0,1,(719/2500),0,1⟩ :=
  of_cached_fixed f4225_eq p4225k124 (by decide +kernel)

private def f4229 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 320000), (Rat.mk' (30375) 16), (Rat.mk' (3) 4), (Rat.mk' (23) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4229_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4229 := by decide +kernel

private theorem p4229k8 : fixed f4229 64 8=39167770095 :=
  step (rfl : fixed f4229 64 0=0) (by decide +kernel : part f4229 64 0 8=39167770095)

private theorem p4229k16 : fixed f4229 64 16=40741010217 :=
  step p4229k8 (by decide +kernel : part f4229 64 8 8=1573240122)

private theorem p4229k24 : fixed f4229 64 24=40741542697 :=
  step p4229k16 (by decide +kernel : part f4229 64 16 8=532480)

private theorem p4229k32 : fixed f4229 64 32=40743214873 :=
  step p4229k24 (by decide +kernel : part f4229 64 24 8=1672176)

private theorem p4229k40 : fixed f4229 64 40=40751296039 :=
  step p4229k32 (by decide +kernel : part f4229 64 32 8=8081166)

private theorem p4229k48 : fixed f4229 64 48=40812854698 :=
  step p4229k40 (by decide +kernel : part f4229 64 40 8=61558659)

private theorem p4229k56 : fixed f4229 64 56=42733553296 :=
  step p4229k48 (by decide +kernel : part f4229 64 48 8=1920698598)

private theorem p4229k61 : fixed f4229 64 61=1191385185406 :=
  step p4229k56 (by decide +kernel : part f4229 64 56 5=1148651632110)

theorem n4229 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),(23/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(557/2500),0,1⟩ :=
  of_cached_fixed f4229_eq p4229k61 (by decide +kernel)

end Borcea.HighDrift.Light.R500
