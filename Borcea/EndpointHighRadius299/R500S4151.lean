import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.R500

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4151 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (459001179) 1280000), (Rat.mk' (1525107) 1280), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4151_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4151 := by decide +kernel

private theorem p4151k8 : fixed f4151 32 8=24183425955 :=
  step (rfl : fixed f4151 32 0=0) (by decide +kernel : part f4151 32 0 8=24183425955)

private theorem p4151k16 : fixed f4151 32 16=24578915163 :=
  step p4151k8 (by decide +kernel : part f4151 32 8 8=395489208)

private theorem p4151k24 : fixed f4151 32 24=24618215994 :=
  step p4151k16 (by decide +kernel : part f4151 32 16 8=39300831)

private theorem p4151k30 : fixed f4151 32 30=112596525639 :=
  step p4151k24 (by decide +kernel : part f4151 32 24 6=87978309645)

theorem n4151 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,(909/1000),(387/2000),0,1⟩ :=
  of_cached_fixed f4151_eq p4151k30 (by decide +kernel)

private def f4153 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (62044593) 160000), (Rat.mk' (3558583) 2560), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4153_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4153 := by decide +kernel

private theorem p4153k8 : fixed f4153 32 8=20988150066 :=
  step (rfl : fixed f4153 32 0=0) (by decide +kernel : part f4153 32 0 8=20988150066)

private theorem p4153k16 : fixed f4153 32 16=21203094225 :=
  step p4153k8 (by decide +kernel : part f4153 32 8 8=214944159)

private theorem p4153k24 : fixed f4153 32 24=21216359276 :=
  step p4153k16 (by decide +kernel : part f4153 32 16 8=13265051)

private theorem p4153k30 : fixed f4153 32 30=74340571622 :=
  step p4153k24 (by decide +kernel : part f4153 32 24 6=53124212346)

theorem n4153 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,(491/500),(493/2000),0,1⟩ :=
  of_cached_fixed f4153_eq p4153k30 (by decide +kernel)

private def f4155 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (144770717) 320000), (Rat.mk' (1525107) 1024), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4155_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4155 := by decide +kernel

private theorem p4155k8 : fixed f4155 16 8=1741936162 :=
  step (rfl : fixed f4155 16 0=0) (by decide +kernel : part f4155 16 0 8=1741936162)

private theorem p4155k15 : fixed f4155 16 15=7075167374 :=
  step p4155k8 (by decide +kernel : part f4155 16 8 7=5333231212)

theorem n4155 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(719/2500),0,1⟩ :=
  of_cached_fixed f4155_eq p4155k15 (by decide +kernel)

private def f4157 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (62044593) 128000), (Rat.mk' (1535121) 1280), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4157_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4157 := by decide +kernel

private theorem p4157k8 : fixed f4157 64 8=112979626638 :=
  step (rfl : fixed f4157 64 0=0) (by decide +kernel : part f4157 64 0 8=112979626638)

private theorem p4157k16 : fixed f4157 64 16=167170179608 :=
  step p4157k8 (by decide +kernel : part f4157 64 8 8=54190552970)

private theorem p4157k24 : fixed f4157 64 24=167427128712 :=
  step p4157k16 (by decide +kernel : part f4157 64 16 8=256949104)

private theorem p4157k32 : fixed f4157 64 32=167428562312 :=
  step p4157k24 (by decide +kernel : part f4157 64 24 8=1433600)

private theorem p4157k40 : fixed f4157 64 40=167432465544 :=
  step p4157k32 (by decide +kernel : part f4157 64 32 8=3903232)

private theorem p4157k48 : fixed f4157 64 48=167440710792 :=
  step p4157k40 (by decide +kernel : part f4157 64 40 8=8245248)

private theorem p4157k56 : fixed f4157 64 56=167492620167 :=
  step p4157k48 (by decide +kernel : part f4157 64 48 8=51909375)

private theorem p4157k62 : fixed f4157 64 62=2006863975230 :=
  step p4157k56 (by decide +kernel : part f4157 64 56 6=1839371355063)

theorem n4157 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(1541/5000),0,1⟩ :=
  of_cached_fixed f4157_eq p4157k62 (by decide +kernel)

private def f4158 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (1377003537) 2048000), (Rat.mk' (508369) 320), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4158_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4158 := by decide +kernel

private theorem p4158k8 : fixed f4158 128 8=250837035700 :=
  step (rfl : fixed f4158 128 0=0) (by decide +kernel : part f4158 128 0 8=250837035700)

private theorem p4158k16 : fixed f4158 128 16=1027554980140 :=
  step p4158k8 (by decide +kernel : part f4158 128 8 8=776717944440)

private theorem p4158k24 : fixed f4158 128 24=1204831470271 :=
  step p4158k16 (by decide +kernel : part f4158 128 16 8=177276490131)

private theorem p4158k32 : fixed f4158 128 32=1211170723097 :=
  step p4158k24 (by decide +kernel : part f4158 128 24 8=6339252826)

private theorem p4158k40 : fixed f4158 128 40=1211230282820 :=
  step p4158k32 (by decide +kernel : part f4158 128 32 8=59559723)

private theorem p4158k48 : fixed f4158 128 48=1211235779652 :=
  step p4158k40 (by decide +kernel : part f4158 128 40 8=5496832)

private theorem p4158k56 : fixed f4158 128 56=1211244831812 :=
  step p4158k48 (by decide +kernel : part f4158 128 48 8=9052160)

private theorem p4158k64 : fixed f4158 128 64=1211258717252 :=
  step p4158k56 (by decide +kernel : part f4158 128 56 8=13885440)

private theorem p4158k72 : fixed f4158 128 72=1211285633267 :=
  step p4158k64 (by decide +kernel : part f4158 128 64 8=26916015)

private theorem p4158k80 : fixed f4158 128 80=1211327891699 :=
  step p4158k72 (by decide +kernel : part f4158 128 72 8=42258432)

private theorem p4158k88 : fixed f4158 128 88=1211384920307 :=
  step p4158k80 (by decide +kernel : part f4158 128 80 8=57028608)

private theorem p4158k96 : fixed f4158 128 96=1211459815667 :=
  step p4158k88 (by decide +kernel : part f4158 128 88 8=74895360)

private theorem p4158k104 : fixed f4158 128 104=1211555969267 :=
  step p4158k96 (by decide +kernel : part f4158 128 96 8=96153600)

private theorem p4158k112 : fixed f4158 128 112=1211677067507 :=
  step p4158k104 (by decide +kernel : part f4158 128 104 8=121098240)

private theorem p4158k120 : fixed f4158 128 120=1224087845564 :=
  step p4158k112 (by decide +kernel : part f4158 128 112 8=12410778057)

private theorem p4158k125 : fixed f4158 128 125=18021432869696 :=
  step p4158k120 (by decide +kernel : part f4158 128 120 5=16797345024132)

theorem n4158 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(15/16),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,1,(3629/10000),0,1⟩ :=
  of_cached_fixed f4158_eq p4158k125 (by decide +kernel)

private def f4160 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 320000), (Rat.mk' (30375) 16), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4160_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4160 := by decide +kernel

private theorem p4160k8 : fixed f4160 64 8=116395158475 :=
  step (rfl : fixed f4160 64 0=0) (by decide +kernel : part f4160 64 0 8=116395158475)

private theorem p4160k16 : fixed f4160 64 16=175848258611 :=
  step p4160k8 (by decide +kernel : part f4160 64 8 8=59453100136)

private theorem p4160k24 : fixed f4160 64 24=176183865405 :=
  step p4160k16 (by decide +kernel : part f4160 64 16 8=335606794)

private theorem p4160k32 : fixed f4160 64 32=176185655279 :=
  step p4160k24 (by decide +kernel : part f4160 64 24 8=1789874)

private theorem p4160k40 : fixed f4160 64 40=176193736445 :=
  step p4160k32 (by decide +kernel : part f4160 64 32 8=8081166)

private theorem p4160k48 : fixed f4160 64 48=176255295104 :=
  step p4160k40 (by decide +kernel : part f4160 64 40 8=61558659)

private theorem p4160k56 : fixed f4160 64 56=178175993702 :=
  step p4160k48 (by decide +kernel : part f4160 64 48 8=1920698598)

private theorem p4160k61 : fixed f4160 64 61=1326827625812 :=
  step p4160k56 (by decide +kernel : part f4160 64 56 5=1148651632110)

theorem n4160 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,(909/1000),(557/2500),0,1⟩ :=
  of_cached_fixed f4160_eq p4160k61 (by decide +kernel)

private def f4162 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 640000), (Rat.mk' (70875) 32), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4162_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4162 := by decide +kernel

private theorem p4162k8 : fixed f4162 64 8=69122077429 :=
  step (rfl : fixed f4162 64 0=0) (by decide +kernel : part f4162 64 0 8=69122077429)

private theorem p4162k16 : fixed f4162 64 16=80612905853 :=
  step p4162k8 (by decide +kernel : part f4162 64 8 8=11490828424)

private theorem p4162k24 : fixed f4162 64 24=80615910773 :=
  step p4162k16 (by decide +kernel : part f4162 64 16 8=3004920)

private theorem p4162k32 : fixed f4162 64 32=80617582949 :=
  step p4162k24 (by decide +kernel : part f4162 64 24 8=1672176)

private theorem p4162k40 : fixed f4162 64 40=80622281510 :=
  step p4162k32 (by decide +kernel : part f4162 64 32 8=4698561)

private theorem p4162k48 : fixed f4162 64 48=80630526758 :=
  step p4162k40 (by decide +kernel : part f4162 64 40 8=8245248)

private theorem p4162k56 : fixed f4162 64 56=80646156611 :=
  step p4162k48 (by decide +kernel : part f4162 64 48 8=15629853)

private theorem p4162k61 : fixed f4162 64 61=140363670917 :=
  step p4162k56 (by decide +kernel : part f4162 64 56 5=59717514306)

theorem n4162 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,(491/500),(1671/5000),0,1⟩ :=
  of_cached_fixed f4162_eq p4162k61 (by decide +kernel)

private def f4164 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (1064016317) 1280000), (Rat.mk' (151875) 64), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4164_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4164 := by decide +kernel

private theorem p4164k8 : fixed f4164 32 8=5482234272 :=
  step (rfl : fixed f4164 32 0=0) (by decide +kernel : part f4164 32 0 8=5482234272)

private theorem p4164k16 : fixed f4164 32 16=5482404108 :=
  step p4164k8 (by decide +kernel : part f4164 32 8 8=169836)

private theorem p4164k24 : fixed f4164 32 24=5483202828 :=
  step p4164k16 (by decide +kernel : part f4164 32 16 8=798720)

private theorem p4164k31 : fixed f4164 32 31=59224838490 :=
  step p4164k24 (by decide +kernel : part f4164 32 24 7=53741635662)

theorem n4164 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,31,0,1,(3899/10000),0,1⟩ :=
  of_cached_fixed f4164_eq p4164k31 (by decide +kernel)

private def f4166 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 512000), (Rat.mk' (313875) 128), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4166_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4166 := by decide +kernel

private theorem p4166k8 : fixed f4166 32 8=4879935396 :=
  step (rfl : fixed f4166 32 0=0) (by decide +kernel : part f4166 32 0 8=4879935396)

private theorem p4166k16 : fixed f4166 32 16=4880080582 :=
  step p4166k8 (by decide +kernel : part f4166 32 8 8=145186)

private theorem p4166k24 : fixed f4166 32 24=4880879302 :=
  step p4166k16 (by decide +kernel : part f4166 32 16 8=798720)

private theorem p4166k31 : fixed f4166 32 31=38775578860 :=
  step p4166k24 (by decide +kernel : part f4166 32 24 7=33894699558)

theorem n4166 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,31,0,1,(4177/10000),0,1⟩ :=
  of_cached_fixed f4166_eq p4166k31 (by decide +kernel)

private def f4168 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (4712072261) 5120000), (Rat.mk' (3986739) 1600), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4168_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4168 := by decide +kernel

private theorem p4168k8 : fixed f4168 128 8=211293286442 :=
  step (rfl : fixed f4168 128 0=0) (by decide +kernel : part f4168 128 0 8=211293286442)

private theorem p4168k16 : fixed f4168 128 16=619863931999 :=
  step p4168k8 (by decide +kernel : part f4168 128 8 8=408570645557)

private theorem p4168k24 : fixed f4168 128 24=656034066498 :=
  step p4168k16 (by decide +kernel : part f4168 128 16 8=36170134499)

private theorem p4168k32 : fixed f4168 128 32=656324979103 :=
  step p4168k24 (by decide +kernel : part f4168 128 24 8=290912605)

private theorem p4168k40 : fixed f4168 128 40=656328139296 :=
  step p4168k32 (by decide +kernel : part f4168 128 32 8=3160193)

private theorem p4168k48 : fixed f4168 128 48=656333636128 :=
  step p4168k40 (by decide +kernel : part f4168 128 40 8=5496832)

private theorem p4168k56 : fixed f4168 128 56=656342688288 :=
  step p4168k48 (by decide +kernel : part f4168 128 48 8=9052160)

private theorem p4168k64 : fixed f4168 128 64=656360390944 :=
  step p4168k56 (by decide +kernel : part f4168 128 56 8=17702656)

private theorem p4168k72 : fixed f4168 128 72=656390680864 :=
  step p4168k64 (by decide +kernel : part f4168 128 64 8=30289920)

private theorem p4168k80 : fixed f4168 128 80=656432939296 :=
  step p4168k72 (by decide +kernel : part f4168 128 72 8=42258432)

private theorem p4168k88 : fixed f4168 128 88=656489967904 :=
  step p4168k80 (by decide +kernel : part f4168 128 80 8=57028608)

private theorem p4168k96 : fixed f4168 128 96=656564863264 :=
  step p4168k88 (by decide +kernel : part f4168 128 88 8=74895360)

private theorem p4168k104 : fixed f4168 128 104=656661016864 :=
  step p4168k96 (by decide +kernel : part f4168 128 96 8=96153600)

private theorem p4168k112 : fixed f4168 128 112=656782115104 :=
  step p4168k104 (by decide +kernel : part f4168 128 104 8=121098240)

private theorem p4168k120 : fixed f4168 128 120=658274552098 :=
  step p4168k112 (by decide +kernel : part f4168 128 112 8=1492436994)

private theorem p4168k125 : fixed f4168 128 125=7199925905542 :=
  step p4168k120 (by decide +kernel : part f4168 128 120 5=6541651353444)

theorem n4168 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,125,0,1,(1079/2500),0,1⟩ :=
  of_cached_fixed f4168_eq p4168k125 (by decide +kernel)

private def f4174 : Frame := ⟨(Rat.mk' (1613) 800), (Rat.mk' (7481402729489) 8000000000), (Rat.mk' (18212383) 12800), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4174_eq : frame ((⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(2/5)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4174 := by decide +kernel

private theorem p4174k8 : fixed f4174 128 8=209021859357 :=
  step (rfl : fixed f4174 128 0=0) (by decide +kernel : part f4174 128 0 8=209021859357)

private theorem p4174k16 : fixed f4174 128 16=602010569577 :=
  step p4174k8 (by decide +kernel : part f4174 128 8 8=392988710220)

private theorem p4174k24 : fixed f4174 128 24=634806725558 :=
  step p4174k16 (by decide +kernel : part f4174 128 16 8=32796155981)

private theorem p4174k32 : fixed f4174 128 32=635046689997 :=
  step p4174k24 (by decide +kernel : part f4174 128 24 8=239964439)

private theorem p4174k40 : fixed f4174 128 40=635049850190 :=
  step p4174k32 (by decide +kernel : part f4174 128 32 8=3160193)

private theorem p4174k48 : fixed f4174 128 48=635055347022 :=
  step p4174k40 (by decide +kernel : part f4174 128 40 8=5496832)

private theorem p4174k56 : fixed f4174 128 56=635064399182 :=
  step p4174k48 (by decide +kernel : part f4174 128 48 8=9052160)

private theorem p4174k64 : fixed f4174 128 64=635079308877 :=
  step p4174k56 (by decide +kernel : part f4174 128 56 8=14909695)

private theorem p4174k72 : fixed f4174 128 72=635109598797 :=
  step p4174k64 (by decide +kernel : part f4174 128 64 8=30289920)

private theorem p4174k80 : fixed f4174 128 80=635151857229 :=
  step p4174k72 (by decide +kernel : part f4174 128 72 8=42258432)

private theorem p4174k88 : fixed f4174 128 88=635208885837 :=
  step p4174k80 (by decide +kernel : part f4174 128 80 8=57028608)

private theorem p4174k96 : fixed f4174 128 96=635283781197 :=
  step p4174k88 (by decide +kernel : part f4174 128 88 8=74895360)

private theorem p4174k104 : fixed f4174 128 104=635379934797 :=
  step p4174k96 (by decide +kernel : part f4174 128 96 8=96153600)

private theorem p4174k112 : fixed f4174 128 112=635501033037 :=
  step p4174k104 (by decide +kernel : part f4174 128 104 8=121098240)

private theorem p4174k120 : fixed f4174 128 120=635957211180 :=
  step p4174k112 (by decide +kernel : part f4174 128 112 8=456178143)

private theorem p4174k125 : fixed f4174 128 125=4224099039402 :=
  step p4174k120 (by decide +kernel : part f4174 128 120 5=3588141828222)

theorem n4174 : priced ⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(2/5)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,(179/200),(2193/5000),0,1⟩ :=
  of_cached_fixed f4174_eq p4174k125 (by decide +kernel)

private def f4175 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (38288884054889) 32000000000), (Rat.mk' (14175) 8), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4175_eq : frame ((⟨⟨⟨(1613/800),(9/4)⟩,⟨(49219/50000),1⟩,⟨(7/20),(2/5)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4175 := by decide +kernel

private theorem p4175k8 : fixed f4175 64 8=30175344208 :=
  step (rfl : fixed f4175 64 0=0) (by decide +kernel : part f4175 64 0 8=30175344208)

private theorem p4175k16 : fixed f4175 64 16=30793599730 :=
  step p4175k8 (by decide +kernel : part f4175 64 8 8=618255522)

private theorem p4175k24 : fixed f4175 64 24=30794132210 :=
  step p4175k16 (by decide +kernel : part f4175 64 16 8=532480)

private theorem p4175k32 : fixed f4175 64 32=30795804386 :=
  step p4175k24 (by decide +kernel : part f4175 64 24 8=1672176)

private theorem p4175k40 : fixed f4175 64 40=30800338658 :=
  step p4175k32 (by decide +kernel : part f4175 64 32 8=4534272)

private theorem p4175k48 : fixed f4175 64 48=30808583906 :=
  step p4175k40 (by decide +kernel : part f4175 64 40 8=8245248)

private theorem p4175k56 : fixed f4175 64 56=30822162146 :=
  step p4175k48 (by decide +kernel : part f4175 64 48 8=13578240)

private theorem p4175k63 : fixed f4175 64 63=1702654265273 :=
  step p4175k56 (by decide +kernel : part f4175 64 56 7=1671832103127)

theorem n4175 : priced ⟨⟨⟨(1613/800),(9/4)⟩,⟨(49219/50000),1⟩,⟨(7/20),(2/5)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,63,0,(179/200),(4961/10000),0,1⟩ :=
  of_cached_fixed f4175_eq p4175k63 (by decide +kernel)

private def f4177 : Frame := ⟨(Rat.mk' (1613) 800), (Rat.mk' (7481402729489) 8000000000), (Rat.mk' (18212383) 12800), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4177_eq : frame ((⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(2/5),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4177 := by decide +kernel

private theorem p4177k8 : fixed f4177 128 8=190836437275 :=
  step (rfl : fixed f4177 128 0=0) (by decide +kernel : part f4177 128 0 8=190836437275)

private theorem p4177k16 : fixed f4177 128 16=474274140798 :=
  step p4177k8 (by decide +kernel : part f4177 128 8 8=283437703523)

private theorem p4177k24 : fixed f4177 128 24=488319098104 :=
  step p4177k16 (by decide +kernel : part f4177 128 16 8=14044957306)

private theorem p4177k32 : fixed f4177 128 32=488362393596 :=
  step p4177k24 (by decide +kernel : part f4177 128 24 8=43295492)

private theorem p4177k40 : fixed f4177 128 40=488365416444 :=
  step p4177k32 (by decide +kernel : part f4177 128 32 8=3022848)

private theorem p4177k48 : fixed f4177 128 48=488370913276 :=
  step p4177k40 (by decide +kernel : part f4177 128 40 8=5496832)

private theorem p4177k56 : fixed f4177 128 56=488379965436 :=
  step p4177k48 (by decide +kernel : part f4177 128 48 8=9052160)

private theorem p4177k64 : fixed f4177 128 64=488394875131 :=
  step p4177k56 (by decide +kernel : part f4177 128 56 8=14909695)

private theorem p4177k72 : fixed f4177 128 72=488425165051 :=
  step p4177k64 (by decide +kernel : part f4177 128 64 8=30289920)

private theorem p4177k80 : fixed f4177 128 80=488467423483 :=
  step p4177k72 (by decide +kernel : part f4177 128 72 8=42258432)

private theorem p4177k88 : fixed f4177 128 88=488524452091 :=
  step p4177k80 (by decide +kernel : part f4177 128 80 8=57028608)

private theorem p4177k96 : fixed f4177 128 96=488599347451 :=
  step p4177k88 (by decide +kernel : part f4177 128 88 8=74895360)

private theorem p4177k104 : fixed f4177 128 104=488695501051 :=
  step p4177k96 (by decide +kernel : part f4177 128 96 8=96153600)

private theorem p4177k112 : fixed f4177 128 112=488816599291 :=
  step p4177k104 (by decide +kernel : part f4177 128 104 8=121098240)

private theorem p4177k120 : fixed f4177 128 120=489272777434 :=
  step p4177k112 (by decide +kernel : part f4177 128 112 8=456178143)

private theorem p4177k125 : fixed f4177 128 125=4077414605656 :=
  step p4177k120 (by decide +kernel : part f4177 128 120 5=3588141828222)

theorem n4177 : priced ⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(2/5),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,(949/1000),(2193/5000),0,1⟩ :=
  of_cached_fixed f4177_eq p4177k125 (by decide +kernel)

private def f4178 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (38288884054889) 32000000000), (Rat.mk' (14175) 8), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4178_eq : frame ((⟨⟨⟨(1613/800),(9/4)⟩,⟨(49219/50000),1⟩,⟨(2/5),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4178 := by decide +kernel

private theorem p4178k8 : fixed f4178 64 8=23892439196 :=
  step (rfl : fixed f4178 64 0=0) (by decide +kernel : part f4178 64 0 8=23892439196)

private theorem p4178k16 : fixed f4178 64 16=24119749299 :=
  step p4178k8 (by decide +kernel : part f4178 64 8 8=227310103)

private theorem p4178k24 : fixed f4178 64 24=24120281779 :=
  step p4178k16 (by decide +kernel : part f4178 64 16 8=532480)

private theorem p4178k32 : fixed f4178 64 32=24121953955 :=
  step p4178k24 (by decide +kernel : part f4178 64 24 8=1672176)

private theorem p4178k40 : fixed f4178 64 40=24126488227 :=
  step p4178k32 (by decide +kernel : part f4178 64 32 8=4534272)

private theorem p4178k48 : fixed f4178 64 48=24134733475 :=
  step p4178k40 (by decide +kernel : part f4178 64 40 8=8245248)

private theorem p4178k56 : fixed f4178 64 56=24148311715 :=
  step p4178k48 (by decide +kernel : part f4178 64 48 8=13578240)

private theorem p4178k63 : fixed f4178 64 63=1695980414842 :=
  step p4178k56 (by decide +kernel : part f4178 64 56 7=1671832103127)

theorem n4178 : priced ⟨⟨⟨(1613/800),(9/4)⟩,⟨(49219/50000),1⟩,⟨(2/5),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,63,0,(949/1000),(4961/10000),0,1⟩ :=
  of_cached_fixed f4178_eq p4178k63 (by decide +kernel)

private def f4179 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (175149896677) 160000000), (Rat.mk' (2025) 1), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4179_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4179 := by decide +kernel

private theorem p4179k8 : fixed f4179 128 8=187739897734 :=
  step (rfl : fixed f4179 128 0=0) (by decide +kernel : part f4179 128 0 8=187739897734)

private theorem p4179k16 : fixed f4179 128 16=456107617375 :=
  step p4179k8 (by decide +kernel : part f4179 128 8 8=268367719641)

private theorem p4179k24 : fixed f4179 128 24=468469092796 :=
  step p4179k16 (by decide +kernel : part f4179 128 16 8=12361475421)

private theorem p4179k32 : fixed f4179 128 32=468504445945 :=
  step p4179k24 (by decide +kernel : part f4179 128 24 8=35353149)

private theorem p4179k40 : fixed f4179 128 40=468507468793 :=
  step p4179k32 (by decide +kernel : part f4179 128 32 8=3022848)

private theorem p4179k48 : fixed f4179 128 48=468512965625 :=
  step p4179k40 (by decide +kernel : part f4179 128 40 8=5496832)

private theorem p4179k56 : fixed f4179 128 56=468522017785 :=
  step p4179k48 (by decide +kernel : part f4179 128 48 8=9052160)

private theorem p4179k64 : fixed f4179 128 64=468539720441 :=
  step p4179k56 (by decide +kernel : part f4179 128 56 8=17702656)

private theorem p4179k72 : fixed f4179 128 72=468570010361 :=
  step p4179k64 (by decide +kernel : part f4179 128 64 8=30289920)

private theorem p4179k80 : fixed f4179 128 80=468612268793 :=
  step p4179k72 (by decide +kernel : part f4179 128 72 8=42258432)

private theorem p4179k88 : fixed f4179 128 88=468669297401 :=
  step p4179k80 (by decide +kernel : part f4179 128 80 8=57028608)

private theorem p4179k96 : fixed f4179 128 96=468744192761 :=
  step p4179k88 (by decide +kernel : part f4179 128 88 8=74895360)

private theorem p4179k104 : fixed f4179 128 104=468840346361 :=
  step p4179k96 (by decide +kernel : part f4179 128 96 8=96153600)

private theorem p4179k112 : fixed f4179 128 112=468961444601 :=
  step p4179k104 (by decide +kernel : part f4179 128 104 8=121098240)

private theorem p4179k120 : fixed f4179 128 120=469172903504 :=
  step p4179k112 (by decide +kernel : part f4179 128 112 8=211458903)

private theorem p4179k126 : fixed f4179 128 126=20302974086489 :=
  step p4179k120 (by decide +kernel : part f4179 128 120 6=19833801182985)

theorem n4179 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,126,0,(949/1000),(2193/5000),0,1⟩ :=
  of_cached_fixed f4179_eq p4179k126 (by decide +kernel)

end Borcea.HighDrift.Light.R500
