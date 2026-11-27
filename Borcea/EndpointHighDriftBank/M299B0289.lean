import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3740 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3740k8 : fixed f3740 64 8=303743444436 :=
  step (rfl : fixed f3740 64 0=0) (by decide +kernel : part f3740 64 0 8=303743444436)

private theorem p3740k16 : fixed f3740 64 16=2026799950186 :=
  step p3740k8 (by decide +kernel : part f3740 64 8 8=1723056505750)

private theorem p3740k24 : fixed f3740 64 24=3423070003326 :=
  step p3740k16 (by decide +kernel : part f3740 64 16 8=1396270053140)

private theorem p3740k32 : fixed f3740 64 32=3897736210615 :=
  step p3740k24 (by decide +kernel : part f3740 64 24 8=474666207289)

private theorem p3740k40 : fixed f3740 64 40=4063936014836 :=
  step p3740k32 (by decide +kernel : part f3740 64 32 8=166199804221)

private theorem p3740k48 : fixed f3740 64 48=4263369524321 :=
  step p3740k40 (by decide +kernel : part f3740 64 40 8=199433509485)

private theorem p3740k56 : fixed f3740 64 56=8347661888535 :=
  step p3740k48 (by decide +kernel : part f3740 64 48 8=4084292364214)

private theorem p3740k58 : fixed f3740 64 58=15006281249555 :=
  step p3740k56 (by decide +kernel : part f3740 64 56 2=6658619361020)

theorem n3740 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(637/5000),0,1⟩ :=
  of_fixed p3740k58 (by decide +kernel)

private def f3741 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3741k8 : fixed f3741 128 8=384939549813 :=
  step (rfl : fixed f3741 128 0=0) (by decide +kernel : part f3741 128 0 8=384939549813)

private theorem p3741k16 : fixed f3741 128 16=5025069106757 :=
  step p3741k8 (by decide +kernel : part f3741 128 8 8=4640129556944)

private theorem p3741k24 : fixed f3741 128 24=18430737696097 :=
  step p3741k16 (by decide +kernel : part f3741 128 16 8=13405668589340)

private theorem p3741k32 : fixed f3741 128 32=38733323669252 :=
  step p3741k24 (by decide +kernel : part f3741 128 24 8=20302585973155)

private theorem p3741k40 : fixed f3741 128 40=59931585381274 :=
  step p3741k32 (by decide +kernel : part f3741 128 32 8=21198261712022)

private theorem p3741k48 : fixed f3741 128 48=77755649933195 :=
  step p3741k40 (by decide +kernel : part f3741 128 40 8=17824064551921)

private theorem p3741k56 : fixed f3741 128 56=91420947675552 :=
  step p3741k48 (by decide +kernel : part f3741 128 48 8=13665297742357)

private theorem p3741k64 : fixed f3741 128 64=102197200397705 :=
  step p3741k56 (by decide +kernel : part f3741 128 56 8=10776252722153)

private theorem p3741k72 : fixed f3741 128 72=112133547455904 :=
  step p3741k64 (by decide +kernel : part f3741 128 64 8=9936347058199)

private theorem p3741k80 : fixed f3741 128 80=124376575375973 :=
  step p3741k72 (by decide +kernel : part f3741 128 72 8=12243027920069)

private theorem p3741k88 : fixed f3741 128 88=131253862692626 :=
  step p3741k80 (by decide +kernel : part f3741 128 80 8=6877287316653)

private theorem p3741k96 : fixed f3741 128 96=137177869553349 :=
  step p3741k88 (by decide +kernel : part f3741 128 88 8=5924006860723)

private theorem p3741k104 : fixed f3741 128 104=148772445033606 :=
  step p3741k96 (by decide +kernel : part f3741 128 96 8=11594575480257)

private theorem p3741k112 : fixed f3741 128 112=189242760516813 :=
  step p3741k104 (by decide +kernel : part f3741 128 104 8=40470315483207)

private theorem p3741k116 : fixed f3741 128 116=260127337258589 :=
  step p3741k112 (by decide +kernel : part f3741 128 112 4=70884576741776)

theorem n3741 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,116,0,1,(1203/10000),0,1⟩ :=
  of_fixed p3741k116 (by decide +kernel)

private def f3744 : Frame := frame ((⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3744k8 : fixed f3744 128 8=383336941096 :=
  step (rfl : fixed f3744 128 0=0) (by decide +kernel : part f3744 128 0 8=383336941096)

private theorem p3744k16 : fixed f3744 128 16=4937709729455 :=
  step p3744k8 (by decide +kernel : part f3744 128 8 8=4554372788359)

private theorem p3744k24 : fixed f3744 128 24=17747342773538 :=
  step p3744k16 (by decide +kernel : part f3744 128 16 8=12809633044083)

private theorem p3744k32 : fixed f3744 128 32=36420572625282 :=
  step p3744k24 (by decide +kernel : part f3744 128 24 8=18673229851744)

private theorem p3744k40 : fixed f3744 128 40=55025310425971 :=
  step p3744k32 (by decide +kernel : part f3744 128 32 8=18604737800689)

private theorem p3744k48 : fixed f3744 128 48=69880432909804 :=
  step p3744k40 (by decide +kernel : part f3744 128 40 8=14855122483833)

private theorem p3744k56 : fixed f3744 128 56=80696733251118 :=
  step p3744k48 (by decide +kernel : part f3744 128 48 8=10816300341314)

private theorem p3744k64 : fixed f3744 128 64=88848767988548 :=
  step p3744k56 (by decide +kernel : part f3744 128 56 8=8152034737430)

private theorem p3744k72 : fixed f3744 128 72=96133734445927 :=
  step p3744k64 (by decide +kernel : part f3744 128 64 8=7284966457379)

private theorem p3744k80 : fixed f3744 128 80=105097390951942 :=
  step p3744k72 (by decide +kernel : part f3744 128 72 8=8963656506015)

private theorem p3744k88 : fixed f3744 128 88=110215368296219 :=
  step p3744k80 (by decide +kernel : part f3744 128 80 8=5117977344277)

private theorem p3744k96 : fixed f3744 128 96=114694027554687 :=
  step p3744k88 (by decide +kernel : part f3744 128 88 8=4478659258468)

private theorem p3744k104 : fixed f3744 128 104=123666343063863 :=
  step p3744k96 (by decide +kernel : part f3744 128 96 8=8972315509176)

private theorem p3744k112 : fixed f3744 128 112=156731798435628 :=
  step p3744k104 (by decide +kernel : part f3744 128 104 8=33065455371765)

private theorem p3744k116 : fixed f3744 128 116=217811391818895 :=
  step p3744k112 (by decide +kernel : part f3744 128 112 4=61079593383267)

theorem n3744 : priced ⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,116,0,1,(84/625),0,1⟩ :=
  of_fixed p3744k116 (by decide +kernel)

private def f3745 : Frame := frame ((⟨⟨⟨(29227/50000),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3745k8 : fixed f3745 64 8=307961699423 :=
  step (rfl : fixed f3745 64 0=0) (by decide +kernel : part f3745 64 0 8=307961699423)

private theorem p3745k16 : fixed f3745 64 16=2154690917575 :=
  step p3745k8 (by decide +kernel : part f3745 64 8 8=1846729218152)

private theorem p3745k24 : fixed f3745 64 24=3898916260455 :=
  step p3745k16 (by decide +kernel : part f3745 64 16 8=1744225342880)

private theorem p3745k32 : fixed f3745 64 32=4757416037043 :=
  step p3745k24 (by decide +kernel : part f3745 64 24 8=858499776588)

private theorem p3745k40 : fixed f3745 64 40=5440800351859 :=
  step p3745k32 (by decide +kernel : part f3745 64 32 8=683384314816)

private theorem p3745k48 : fixed f3745 64 48=5889478367890 :=
  step p3745k40 (by decide +kernel : part f3745 64 40 8=448678016031)

private theorem p3745k56 : fixed f3745 64 56=8161264816661 :=
  step p3745k48 (by decide +kernel : part f3745 64 48 8=2271786448771)

private theorem p3745k59 : fixed f3745 64 59=16155598772516 :=
  step p3745k56 (by decide +kernel : part f3745 64 56 3=7994333955855)

theorem n3745 : priced ⟨⟨⟨(29227/50000),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,1,(283/2000),0,1⟩ :=
  of_fixed p3745k59 (by decide +kernel)

private def f3746 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3746k8 : fixed f3746 64 8=303031031415 :=
  step (rfl : fixed f3746 64 0=0) (by decide +kernel : part f3746 64 0 8=303031031415)

private theorem p3746k16 : fixed f3746 64 16=2033271728874 :=
  step p3746k8 (by decide +kernel : part f3746 64 8 8=1730240697459)

private theorem p3746k24 : fixed f3746 64 24=3535355806103 :=
  step p3746k16 (by decide +kernel : part f3746 64 16 8=1502084077229)

private theorem p3746k32 : fixed f3746 64 32=4203599994024 :=
  step p3746k24 (by decide +kernel : part f3746 64 24 8=668244187921)

private theorem p3746k40 : fixed f3746 64 40=4701563791505 :=
  step p3746k32 (by decide +kernel : part f3746 64 32 8=497963797481)

private theorem p3746k48 : fixed f3746 64 48=5009013298449 :=
  step p3746k40 (by decide +kernel : part f3746 64 40 8=307449506944)

private theorem p3746k56 : fixed f3746 64 56=6659946120815 :=
  step p3746k48 (by decide +kernel : part f3746 64 48 8=1650932822366)

private theorem p3746k58 : fixed f3746 64 58=9501798225145 :=
  step p3746k56 (by decide +kernel : part f3746 64 56 2=2841852104330)

theorem n3746 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(84/625),0,1⟩ :=
  of_fixed p3746k58 (by decide +kernel)

private def f3748 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3748k8 : fixed f3748 64 8=310708938861 :=
  step (rfl : fixed f3748 64 0=0) (by decide +kernel : part f3748 64 0 8=310708938861)

private theorem p3748k16 : fixed f3748 64 16=2225500398782 :=
  step p3748k8 (by decide +kernel : part f3748 64 8 8=1914791459921)

private theorem p3748k24 : fixed f3748 64 24=4119674454794 :=
  step p3748k16 (by decide +kernel : part f3748 64 16 8=1894174056012)

private theorem p3748k32 : fixed f3748 64 32=5102811981296 :=
  step p3748k24 (by decide +kernel : part f3748 64 24 8=983137526502)

private theorem p3748k40 : fixed f3748 64 40=5907130050640 :=
  step p3748k32 (by decide +kernel : part f3748 64 32 8=804318069344)

private theorem p3748k48 : fixed f3748 64 48=6345066186545 :=
  step p3748k40 (by decide +kernel : part f3748 64 40 8=437936135905)

private theorem p3748k56 : fixed f3748 64 56=8422712879074 :=
  step p3748k48 (by decide +kernel : part f3748 64 48 8=2077646692529)

private theorem p3748k58 : fixed f3748 64 58=11700568224824 :=
  step p3748k56 (by decide +kernel : part f3748 64 56 2=3277855345750)

theorem n3748 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1203/10000),0,1⟩ :=
  of_fixed p3748k58 (by decide +kernel)

private def f3749 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3749k8 : fixed f3749 32 8=122886198429 :=
  step (rfl : fixed f3749 32 0=0) (by decide +kernel : part f3749 32 0 8=122886198429)

private theorem p3749k16 : fixed f3749 32 16=227680783721 :=
  step p3749k8 (by decide +kernel : part f3749 32 8 8=104794585292)

private theorem p3749k24 : fixed f3749 32 24=259751889211 :=
  step p3749k16 (by decide +kernel : part f3749 32 16 8=32071105490)

private theorem p3749k29 : fixed f3749 32 29=513304710250 :=
  step p3749k24 (by decide +kernel : part f3749 32 24 5=253552821039)

theorem n3749 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,29,0,1,(84/625),0,1⟩ :=
  of_fixed p3749k29 (by decide +kernel)

end Borcea.HighDrift.Light.L299
