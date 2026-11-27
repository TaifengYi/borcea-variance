import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3878 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3878k8 : fixed f3878 32 8=123817995273 :=
  step (rfl : fixed f3878 32 0=0) (by decide +kernel : part f3878 32 0 8=123817995273)

private theorem p3878k16 : fixed f3878 32 16=231546735020 :=
  step p3878k8 (by decide +kernel : part f3878 32 8 8=107728739747)

private theorem p3878k24 : fixed f3878 32 24=290558281071 :=
  step p3878k16 (by decide +kernel : part f3878 32 16 8=59011546051)

private theorem p3878k28 : fixed f3878 32 28=559611663089 :=
  step p3878k24 (by decide +kernel : part f3878 32 24 4=269053382018)

theorem n3878 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,28,0,(491/500),(1369/10000),0,1⟩ :=
  of_fixed p3878k28 (by decide +kernel)

private def f3881 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3881k8 : fixed f3881 32 8=150310276173 :=
  step (rfl : fixed f3881 32 0=0) (by decide +kernel : part f3881 32 0 8=150310276173)

private theorem p3881k16 : fixed f3881 32 16=352260483269 :=
  step p3881k8 (by decide +kernel : part f3881 32 8 8=201950207096)

private theorem p3881k24 : fixed f3881 32 24=491689598945 :=
  step p3881k16 (by decide +kernel : part f3881 32 16 8=139429115676)

private theorem p3881k27 : fixed f3881 32 27=684919069478 :=
  step p3881k24 (by decide +kernel : part f3881 32 24 3=193229470533)

theorem n3881 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,27,0,1,(671/5000),0,1⟩ :=
  of_fixed p3881k27 (by decide +kernel)

private def f3882 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3882k8 : fixed f3882 32 8=103495762689 :=
  step (rfl : fixed f3882 32 0=0) (by decide +kernel : part f3882 32 0 8=103495762689)

private theorem p3882k16 : fixed f3882 32 16=164088077456 :=
  step p3882k8 (by decide +kernel : part f3882 32 8 8=60592314767)

private theorem p3882k24 : fixed f3882 32 24=183846104752 :=
  step p3882k16 (by decide +kernel : part f3882 32 16 8=19758027296)

private theorem p3882k28 : fixed f3882 32 28=293756891276 :=
  step p3882k24 (by decide +kernel : part f3882 32 24 4=109910786524)

theorem n3882 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,28,0,1,(799/5000),0,1⟩ :=
  of_fixed p3882k28 (by decide +kernel)

private def f3885 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3885k8 : fixed f3885 128 8=378808391757 :=
  step (rfl : fixed f3885 128 0=0) (by decide +kernel : part f3885 128 0 8=378808391757)

private theorem p3885k16 : fixed f3885 128 16=4697354811914 :=
  step p3885k8 (by decide +kernel : part f3885 128 8 8=4318546420157)

private theorem p3885k24 : fixed f3885 128 24=15950259591474 :=
  step p3885k16 (by decide +kernel : part f3885 128 16 8=11252904779560)

private theorem p3885k32 : fixed f3885 128 32=30664225442207 :=
  step p3885k24 (by decide +kernel : part f3885 128 24 8=14713965850733)

private theorem p3885k40 : fixed f3885 128 40=43494735038964 :=
  step p3885k32 (by decide +kernel : part f3885 128 32 8=12830509596757)

private theorem p3885k48 : fixed f3885 128 48=52340333920578 :=
  step p3885k40 (by decide +kernel : part f3885 128 40 8=8845598881614)

private theorem p3885k56 : fixed f3885 128 56=57906662435344 :=
  step p3885k48 (by decide +kernel : part f3885 128 48 8=5566328514766)

private theorem p3885k64 : fixed f3885 128 64=61602500686689 :=
  step p3885k56 (by decide +kernel : part f3885 128 56 8=3695838251345)

private theorem p3885k72 : fixed f3885 128 72=64636098404834 :=
  step p3885k64 (by decide +kernel : part f3885 128 64 8=3033597718145)

private theorem p3885k80 : fixed f3885 128 80=68318365170325 :=
  step p3885k72 (by decide +kernel : part f3885 128 72 8=3682266765491)

private theorem p3885k88 : fixed f3885 128 88=71178002747109 :=
  step p3885k80 (by decide +kernel : part f3885 128 80 8=2859637576784)

private theorem p3885k96 : fixed f3885 128 96=74088790327530 :=
  step p3885k88 (by decide +kernel : part f3885 128 88 8=2910787580421)

private theorem p3885k104 : fixed f3885 128 104=80334954288127 :=
  step p3885k96 (by decide +kernel : part f3885 128 96 8=6246163960597)

private theorem p3885k112 : fixed f3885 128 112=106720536790941 :=
  step p3885k104 (by decide +kernel : part f3885 128 104 8=26385582502814)

private theorem p3885k114 : fixed f3885 128 114=126427458961336 :=
  step p3885k112 (by decide +kernel : part f3885 128 112 2=19706922170395)

theorem n3885 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,114,0,1,(719/5000),0,1⟩ :=
  of_fixed p3885k114 (by decide +kernel)

private def f3886 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3886k8 : fixed f3886 32 8=94907641036 :=
  step (rfl : fixed f3886 32 0=0) (by decide +kernel : part f3886 32 0 8=94907641036)

private theorem p3886k16 : fixed f3886 32 16=140868676244 :=
  step p3886k8 (by decide +kernel : part f3886 32 8 8=45961035208)

private theorem p3886k24 : fixed f3886 32 24=152308861685 :=
  step p3886k16 (by decide +kernel : part f3886 32 16 8=11440185441)

private theorem p3886k29 : fixed f3886 32 29=383508944295 :=
  step p3886k24 (by decide +kernel : part f3886 32 24 5=231200082610)

theorem n3886 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,29,0,1,(107/625),0,1⟩ :=
  of_fixed p3886k29 (by decide +kernel)

private def f3892 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3892k8 : fixed f3892 128 8=377735786429 :=
  step (rfl : fixed f3892 128 0=0) (by decide +kernel : part f3892 128 0 8=377735786429)

private theorem p3892k16 : fixed f3892 128 16=4642650367238 :=
  step p3892k8 (by decide +kernel : part f3892 128 8 8=4264914580809)

private theorem p3892k24 : fixed f3892 128 24=15558621545232 :=
  step p3892k16 (by decide +kernel : part f3892 128 16 8=10915971177994)

private theorem p3892k32 : fixed f3892 128 32=29470726846678 :=
  step p3892k24 (by decide +kernel : part f3892 128 24 8=13912105301446)

private theorem p3892k40 : fixed f3892 128 40=41221999962184 :=
  step p3892k32 (by decide +kernel : part f3892 128 32 8=11751273115506)

private theorem p3892k48 : fixed f3892 128 48=49038938787754 :=
  step p3892k40 (by decide +kernel : part f3892 128 40 8=7816938825570)

private theorem p3892k56 : fixed f3892 128 56=53780257143020 :=
  step p3892k48 (by decide +kernel : part f3892 128 48 8=4741318355266)

private theorem p3892k64 : fixed f3892 128 64=56822624037574 :=
  step p3892k56 (by decide +kernel : part f3892 128 56 8=3042366894554)

private theorem p3892k72 : fixed f3892 128 72=59253328434233 :=
  step p3892k64 (by decide +kernel : part f3892 128 64 8=2430704396659)

private theorem p3892k80 : fixed f3892 128 80=62161677916784 :=
  step p3892k72 (by decide +kernel : part f3892 128 72 8=2908349482551)

private theorem p3892k88 : fixed f3892 128 88=64004459316012 :=
  step p3892k80 (by decide +kernel : part f3892 128 80 8=1842781399228)

private theorem p3892k96 : fixed f3892 128 96=65684545776089 :=
  step p3892k88 (by decide +kernel : part f3892 128 88 8=1680086460077)

private theorem p3892k104 : fixed f3892 128 104=69333491966243 :=
  step p3892k96 (by decide +kernel : part f3892 128 96 8=3648946190154)

private theorem p3892k112 : fixed f3892 128 112=85600309896072 :=
  step p3892k104 (by decide +kernel : part f3892 128 104 8=16266817929829)

private theorem p3892k119 : fixed f3892 128 119=207719476285312 :=
  step p3892k112 (by decide +kernel : part f3892 128 112 7=122119166389240)

theorem n3892 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,128,119,0,(949/1000),(827/2500),0,1⟩ :=
  of_fixed p3892k119 (by decide +kernel)

end Borcea.HighDrift.Light.L299
