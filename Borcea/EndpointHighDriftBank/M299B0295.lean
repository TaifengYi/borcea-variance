import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3815 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3815k8 : fixed f3815 64 8=288697182116 :=
  step (rfl : fixed f3815 64 0=0) (by decide +kernel : part f3815 64 0 8=288697182116)

private theorem p3815k16 : fixed f3815 64 16=1714170796248 :=
  step p3815k8 (by decide +kernel : part f3815 64 8 8=1425473614132)

private theorem p3815k24 : fixed f3815 64 24=2676035596549 :=
  step p3815k16 (by decide +kernel : part f3815 64 16 8=961864800301)

private theorem p3815k32 : fixed f3815 64 32=2991194339721 :=
  step p3815k24 (by decide +kernel : part f3815 64 24 8=315158743172)

private theorem p3815k40 : fixed f3815 64 40=3182935148630 :=
  step p3815k32 (by decide +kernel : part f3815 64 32 8=191740808909)

private theorem p3815k48 : fixed f3815 64 48=3281540212288 :=
  step p3815k40 (by decide +kernel : part f3815 64 40 8=98605063658)

private theorem p3815k56 : fixed f3815 64 56=3915450204618 :=
  step p3815k48 (by decide +kernel : part f3815 64 48 8=633909992330)

private theorem p3815k59 : fixed f3815 64 59=7180150587743 :=
  step p3815k56 (by decide +kernel : part f3815 64 56 3=3264700383125)

theorem n3815 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.radial,64,59,0,1,(153/625),0,1⟩ :=
  of_fixed p3815k59 (by decide +kernel)

private def f3817 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3817k8 : fixed f3817 64 8=288697182116 :=
  step (rfl : fixed f3817 64 0=0) (by decide +kernel : part f3817 64 0 8=288697182116)

private theorem p3817k16 : fixed f3817 64 16=1714170796248 :=
  step p3817k8 (by decide +kernel : part f3817 64 8 8=1425473614132)

private theorem p3817k24 : fixed f3817 64 24=2676035596549 :=
  step p3817k16 (by decide +kernel : part f3817 64 16 8=961864800301)

private theorem p3817k32 : fixed f3817 64 32=2991194339721 :=
  step p3817k24 (by decide +kernel : part f3817 64 24 8=315158743172)

private theorem p3817k40 : fixed f3817 64 40=3182935148630 :=
  step p3817k32 (by decide +kernel : part f3817 64 32 8=191740808909)

private theorem p3817k48 : fixed f3817 64 48=3281540212288 :=
  step p3817k40 (by decide +kernel : part f3817 64 40 8=98605063658)

private theorem p3817k56 : fixed f3817 64 56=3915450204618 :=
  step p3817k48 (by decide +kernel : part f3817 64 48 8=633909992330)

private theorem p3817k59 : fixed f3817 64 59=7180150587743 :=
  step p3817k56 (by decide +kernel : part f3817 64 56 3=3264700383125)

theorem n3817 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.radial,64,59,0,1,(1199/5000),0,1⟩ :=
  of_fixed p3817k59 (by decide +kernel)

private def f3818 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3818k8 : fixed f3818 128 8=374172811938 :=
  step (rfl : fixed f3818 128 0=0) (by decide +kernel : part f3818 128 0 8=374172811938)

private theorem p3818k16 : fixed f3818 128 16=4463871370122 :=
  step p3818k8 (by decide +kernel : part f3818 128 8 8=4089698558184)

private theorem p3818k24 : fixed f3818 128 24=14320910493106 :=
  step p3818k16 (by decide +kernel : part f3818 128 16 8=9857039122984)

private theorem p3818k32 : fixed f3818 128 32=25849292050377 :=
  step p3818k24 (by decide +kernel : part f3818 128 24 8=11528381557271)

private theorem p3818k40 : fixed f3818 128 40=34606287966968 :=
  step p3818k32 (by decide +kernel : part f3818 128 32 8=8756995916591)

private theorem p3818k48 : fixed f3818 128 48=39780851730582 :=
  step p3818k40 (by decide +kernel : part f3818 128 40 8=5174563763614)

private theorem p3818k56 : fixed f3818 128 56=42564059397889 :=
  step p3818k48 (by decide +kernel : part f3818 128 48 8=2783207667307)

private theorem p3818k64 : fixed f3818 128 64=44166143667888 :=
  step p3818k56 (by decide +kernel : part f3818 128 56 8=1602084269999)

private theorem p3818k72 : fixed f3818 128 72=45347077800304 :=
  step p3818k64 (by decide +kernel : part f3818 128 64 8=1180934132416)

private theorem p3818k80 : fixed f3818 128 80=46715502712484 :=
  step p3818k72 (by decide +kernel : part f3818 128 72 8=1368424912180)

private theorem p3818k88 : fixed f3818 128 88=47366913274750 :=
  step p3818k80 (by decide +kernel : part f3818 128 80 8=651410562266)

private theorem p3818k96 : fixed f3818 128 96=47859643903036 :=
  step p3818k88 (by decide +kernel : part f3818 128 88 8=492730628286)

private theorem p3818k104 : fixed f3818 128 104=48987766838347 :=
  step p3818k96 (by decide +kernel : part f3818 128 96 8=1128122935311)

private theorem p3818k112 : fixed f3818 128 112=54909372483604 :=
  step p3818k104 (by decide +kernel : part f3818 128 104 8=5921605645257)

private theorem p3818k119 : fixed f3818 128 119=112598345349727 :=
  step p3818k112 (by decide +kernel : part f3818 128 112 7=57688972866123)

theorem n3818 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,4,0⟩ ⟨.radial,128,119,0,1,(683/5000),0,1⟩ :=
  of_fixed p3818k119 (by decide +kernel)

private def f3821 : Frame := frame ((⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (4/5)

private theorem p3821k8 : fixed f3821 64 8=361533543228 :=
  step (rfl : fixed f3821 64 0=0) (by decide +kernel : part f3821 64 0 8=361533543228)

private theorem p3821k16 : fixed f3821 64 16=3909787378783 :=
  step p3821k8 (by decide +kernel : part f3821 64 8 8=3548253835555)

private theorem p3821k24 : fixed f3821 64 24=11247694930635 :=
  step p3821k16 (by decide +kernel : part f3821 64 16 8=7337907551852)

private theorem p3821k32 : fixed f3821 64 32=19022233328711 :=
  step p3821k24 (by decide +kernel : part f3821 64 24 8=7774538398076)

private theorem p3821k40 : fixed f3821 64 40=25735021210957 :=
  step p3821k32 (by decide +kernel : part f3821 64 32 8=6712787882246)

private theorem p3821k47 : fixed f3821 64 47=31943692072240 :=
  step p3821k40 (by decide +kernel : part f3821 64 40 7=6208670861283)

theorem n3821 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,47,(4/5),1,(607/10000),0,1⟩ :=
  of_fixed p3821k47 (by decide +kernel)

private def f3822 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (29/40)

private theorem p3822k8 : fixed f3822 32 8=213603194297 :=
  step (rfl : fixed f3822 32 0=0) (by decide +kernel : part f3822 32 0 8=213603194297)

private theorem p3822k16 : fixed f3822 32 16=750171140005 :=
  step p3822k8 (by decide +kernel : part f3822 32 8 8=536567945708)

private theorem p3822k24 : fixed f3822 32 24=1021325759581 :=
  step p3822k16 (by decide +kernel : part f3822 32 16 8=271154619576)

private theorem p3822k25 : fixed f3822 32 25=1066925613419 :=
  step p3822k24 (by decide +kernel : part f3822 32 24 1=45599853838)

theorem n3822 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,25,(29/40),1,(163/2500),0,1⟩ :=
  of_fixed p3822k25 (by decide +kernel)

private def f3825 : Frame := frame ((⟨⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3825k8 : fixed f3825 32 8=236606463699 :=
  step (rfl : fixed f3825 32 0=0) (by decide +kernel : part f3825 32 0 8=236606463699)

private theorem p3825k16 : fixed f3825 32 16=1008451118471 :=
  step p3825k8 (by decide +kernel : part f3825 32 8 8=771844654772)

private theorem p3825k24 : fixed f3825 32 24=1571353325705 :=
  step p3825k16 (by decide +kernel : part f3825 32 16 8=562902207234)

theorem n3825 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,24,0,1,(89/1250),0,1⟩ :=
  of_fixed p3825k24 (by decide +kernel)

end Borcea.HighDrift.Light.L299
