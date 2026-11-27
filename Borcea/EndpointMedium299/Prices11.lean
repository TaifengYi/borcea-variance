import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2133 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (9533223) 78125), (Rat.mk' (19425779883) 100000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2133_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7559/10000)=f2133 := by decide +kernel

private theorem p2133k8 : fixed f2133 64 8=332417138076 :=
  step (rfl : fixed f2133 64 0=0) (by decide +kernel : part f2133 64 0 8=332417138076)

private theorem p2133k16 : fixed f2133 64 16=2902568678141 :=
  step p2133k8 (by decide +kernel : part f2133 64 8 8=2570151540065)

private theorem p2133k24 : fixed f2133 64 24=6861522140202 :=
  step p2133k16 (by decide +kernel : part f2133 64 16 8=3958953462061)

private theorem p2133k32 : fixed f2133 64 32=10681660132640 :=
  step p2133k24 (by decide +kernel : part f2133 64 24 8=3820137992438)

private theorem p2133k40 : fixed f2133 64 40=12923637399711 :=
  step p2133k32 (by decide +kernel : part f2133 64 32 8=2241977267071)

private theorem p2133k48 : fixed f2133 64 48=13161456523741 :=
  step p2133k40 (by decide +kernel : part f2133 64 40 8=237819124030)

private theorem p2133k54 : fixed f2133 64 54=13807908887500 :=
  step p2133k48 (by decide +kernel : part f2133 64 48 6=646452363759)

theorem n2133 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7559/10000)) 64 54=13807908887500 := f2133_eq ▸ p2133k54

private def f2134 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (407204811) 3906250), (Rat.mk' (19425779883) 100000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2134_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3601/5000)=f2134 := by decide +kernel

private theorem p2134k8 : fixed f2134 128 8=387243967206 :=
  step (rfl : fixed f2134 128 0=0) (by decide +kernel : part f2134 128 0 8=387243967206)

private theorem p2134k16 : fixed f2134 128 16=5156865946613 :=
  step p2134k8 (by decide +kernel : part f2134 128 8 8=4769621979407)

private theorem p2134k24 : fixed f2134 128 24=19569357076042 :=
  step p2134k16 (by decide +kernel : part f2134 128 16 8=14412491129429)

private theorem p2134k32 : fixed f2134 128 32=43140374308196 :=
  step p2134k24 (by decide +kernel : part f2134 128 24 8=23571017232154)

private theorem p2134k40 : fixed f2134 128 40=70900887946633 :=
  step p2134k32 (by decide +kernel : part f2134 128 32 8=27760513638437)

private theorem p2134k48 : fixed f2134 128 48=98842379681194 :=
  step p2134k40 (by decide +kernel : part f2134 128 40 8=27941491734561)

private theorem p2134k56 : fixed f2134 128 56=126625156320691 :=
  step p2134k48 (by decide +kernel : part f2134 128 48 8=27782776639497)

private theorem p2134k64 : fixed f2134 128 64=158227500344353 :=
  step p2134k56 (by decide +kernel : part f2134 128 56 8=31602344023662)

private theorem p2134k72 : fixed f2134 128 72=198023206863186 :=
  step p2134k64 (by decide +kernel : part f2134 128 64 8=39795706518833)

private theorem p2134k80 : fixed f2134 128 80=213834219411020 :=
  step p2134k72 (by decide +kernel : part f2134 128 72 8=15811012547834)

private theorem p2134k88 : fixed f2134 128 88=217899819013935 :=
  step p2134k80 (by decide +kernel : part f2134 128 80 8=4065599602915)

private theorem p2134k96 : fixed f2134 128 96=222463809995490 :=
  step p2134k88 (by decide +kernel : part f2134 128 88 8=4563990981555)

private theorem p2134k104 : fixed f2134 128 104=232277075245981 :=
  step p2134k96 (by decide +kernel : part f2134 128 96 8=9813265250491)

private theorem p2134k108 : fixed f2134 128 108=244319526320820 :=
  step p2134k104 (by decide +kernel : part f2134 128 104 4=12042451074839)

theorem n2134 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3601/5000)) 128 108=244319526320820 := f2134_eq ▸ p2134k108

private def f2139 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (1936102728339) 16000000000), (Rat.mk' (366597) 2048), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2139_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1873/2500)=f2139 := by decide +kernel

private theorem p2139k8 : fixed f2139 128 8=393017085359 :=
  step (rfl : fixed f2139 128 0=0) (by decide +kernel : part f2139 128 0 8=393017085359)

private theorem p2139k16 : fixed f2139 128 16=5484664828814 :=
  step p2139k8 (by decide +kernel : part f2139 128 8 8=5091647743455)

private theorem p2139k24 : fixed f2139 128 24=22299174347314 :=
  step p2139k16 (by decide +kernel : part f2139 128 16 8=16814509518500)

private theorem p2139k32 : fixed f2139 128 32=53120639684766 :=
  step p2139k24 (by decide +kernel : part f2139 128 24 8=30821465337452)

private theorem p2139k40 : fixed f2139 128 40=93840918037640 :=
  step p2139k32 (by decide +kernel : part f2139 128 32 8=40720278352874)

private theorem p2139k48 : fixed f2139 128 48=138209822236186 :=
  step p2139k40 (by decide +kernel : part f2139 128 40 8=44368904198546)

private theorem p2139k56 : fixed f2139 128 56=181786643046563 :=
  step p2139k48 (by decide +kernel : part f2139 128 48 8=43576820810377)

private theorem p2139k64 : fixed f2139 128 64=222680952154812 :=
  step p2139k56 (by decide +kernel : part f2139 128 56 8=40894309108249)

private theorem p2139k72 : fixed f2139 128 72=253172841558306 :=
  step p2139k64 (by decide +kernel : part f2139 128 64 8=30491889403494)

private theorem p2139k80 : fixed f2139 128 80=261521087865905 :=
  step p2139k72 (by decide +kernel : part f2139 128 72 8=8348246307599)

private theorem p2139k88 : fixed f2139 128 88=263315509012719 :=
  step p2139k80 (by decide +kernel : part f2139 128 80 8=1794421146814)

private theorem p2139k96 : fixed f2139 128 96=265371457923170 :=
  step p2139k88 (by decide +kernel : part f2139 128 88 8=2055948910451)

private theorem p2139k104 : fixed f2139 128 104=269890415739007 :=
  step p2139k96 (by decide +kernel : part f2139 128 96 8=4518957815837)

private theorem p2139k109 : fixed f2139 128 109=272220421437338 :=
  step p2139k104 (by decide +kernel : part f2139 128 104 5=2330005698331)

theorem n2139 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1873/2500)) 128 109=272220421437338 := f2139_eq ▸ p2139k109

private def f2140 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (21297130011729) 160000000000), (Rat.mk' (99981) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2140_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1873/2500)=f2140 := by decide +kernel

private theorem p2140k8 : fixed f2140 64 8=342921094706 :=
  step (rfl : fixed f2140 64 0=0) (by decide +kernel : part f2140 64 0 8=342921094706)

private theorem p2140k16 : fixed f2140 64 16=3232758656355 :=
  step p2140k8 (by decide +kernel : part f2140 64 8 8=2889837561649)

private theorem p2140k24 : fixed f2140 64 24=8137761849988 :=
  step p2140k16 (by decide +kernel : part f2140 64 16 8=4905003193633)

private theorem p2140k32 : fixed f2140 64 32=12781005426873 :=
  step p2140k24 (by decide +kernel : part f2140 64 24 8=4643243576885)

private theorem p2140k40 : fixed f2140 64 40=14687488905949 :=
  step p2140k32 (by decide +kernel : part f2140 64 32 8=1906483479076)

private theorem p2140k48 : fixed f2140 64 48=14847731458064 :=
  step p2140k40 (by decide +kernel : part f2140 64 40 8=160242552115)

private theorem p2140k55 : fixed f2140 64 55=15154690004862 :=
  step p2140k48 (by decide +kernel : part f2140 64 48 7=306958546798)

theorem n2140 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1873/2500)) 64 55=15154690004862 := f2140_eq ▸ p2140k55

private def f2141 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (45326819727) 320000000), (Rat.mk' (14283) 64), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2141_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1873/2500)=f2141 := by decide +kernel

private theorem p2141k8 : fixed f2141 64 8=338869022398 :=
  step (rfl : fixed f2141 64 0=0) (by decide +kernel : part f2141 64 0 8=338869022398)

private theorem p2141k16 : fixed f2141 64 16=3090211108868 :=
  step p2141k8 (by decide +kernel : part f2141 64 8 8=2751342086470)

private theorem p2141k24 : fixed f2141 64 24=7478844089070 :=
  step p2141k16 (by decide +kernel : part f2141 64 16 8=4388632980202)

private theorem p2141k32 : fixed f2141 64 32=11340188611622 :=
  step p2141k24 (by decide +kernel : part f2141 64 24 8=3861344522552)

private theorem p2141k40 : fixed f2141 64 40=12794089230031 :=
  step p2141k32 (by decide +kernel : part f2141 64 32 8=1453900618409)

private theorem p2141k48 : fixed f2141 64 48=12890314587534 :=
  step p2141k40 (by decide +kernel : part f2141 64 40 8=96225357503)

private theorem p2141k55 : fixed f2141 64 55=13075649232281 :=
  step p2141k48 (by decide +kernel : part f2141 64 48 7=185334644747)

theorem n2141 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1873/2500)) 64 55=13075649232281 := f2141_eq ▸ p2141k55

private def f2142 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (1936102728339) 16000000000), (Rat.mk' (14283) 64), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2142_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (909/1250)=f2142 := by decide +kernel

private theorem p2142k8 : fixed f2142 128 8=388348639199 :=
  step (rfl : fixed f2142 128 0=0) (by decide +kernel : part f2142 128 0 8=388348639199)

private theorem p2142k16 : fixed f2142 128 16=5219952681795 :=
  step p2142k8 (by decide +kernel : part f2142 128 8 8=4831604042596)

private theorem p2142k24 : fixed f2142 128 24=20090916021488 :=
  step p2142k16 (by decide +kernel : part f2142 128 16 8=14870963339693)

private theorem p2142k32 : fixed f2142 128 32=45034524833289 :=
  step p2142k24 (by decide +kernel : part f2142 128 24 8=24943608811801)

private theorem p2142k40 : fixed f2142 128 40=75245280832800 :=
  step p2142k32 (by decide +kernel : part f2142 128 32 8=30210755999511)

private theorem p2142k48 : fixed f2142 128 48=106256229468187 :=
  step p2142k40 (by decide +kernel : part f2142 128 40 8=31010948635387)

private theorem p2142k56 : fixed f2142 128 56=136556029680972 :=
  step p2142k48 (by decide +kernel : part f2142 128 48 8=30299800212785)

private theorem p2142k64 : fixed f2142 128 64=167146079712344 :=
  step p2142k56 (by decide +kernel : part f2142 128 56 8=30590050031372)

private theorem p2142k72 : fixed f2142 128 72=194986419655319 :=
  step p2142k64 (by decide +kernel : part f2142 128 64 8=27840339942975)

private theorem p2142k80 : fixed f2142 128 80=203334665962918 :=
  step p2142k72 (by decide +kernel : part f2142 128 72 8=8348246307599)

private theorem p2142k88 : fixed f2142 128 88=205129087109732 :=
  step p2142k80 (by decide +kernel : part f2142 128 80 8=1794421146814)

private theorem p2142k96 : fixed f2142 128 96=207185036020183 :=
  step p2142k88 (by decide +kernel : part f2142 128 88 8=2055948910451)

private theorem p2142k104 : fixed f2142 128 104=211926580796295 :=
  step p2142k96 (by decide +kernel : part f2142 128 96 8=4741544776112)

private theorem p2142k109 : fixed f2142 128 109=220305969796419 :=
  step p2142k104 (by decide +kernel : part f2142 128 104 5=8379389000124)

theorem n2142 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (909/1250)) 128 109=220305969796419 := f2142_eq ▸ p2142k109

private def f2143 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (1936102728339) 16000000000), (Rat.mk' (14283) 64), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2143_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)=f2143 := by decide +kernel

private theorem p2143k8 : fixed f2143 64 8=318178595389 :=
  step (rfl : fixed f2143 64 0=0) (by decide +kernel : part f2143 64 0 8=318178595389)

private theorem p2143k16 : fixed f2143 64 16=2468029663341 :=
  step p2143k8 (by decide +kernel : part f2143 64 8 8=2149851067952)

private theorem p2143k24 : fixed f2143 64 24=5188958151985 :=
  step p2143k16 (by decide +kernel : part f2143 64 16 8=2720928488644)

private theorem p2143k32 : fixed f2143 64 32=7730242271415 :=
  step p2143k24 (by decide +kernel : part f2143 64 24 8=2541284119430)

private theorem p2143k40 : fixed f2143 64 40=10044517164347 :=
  step p2143k32 (by decide +kernel : part f2143 64 32 8=2314274892932)

private theorem p2143k48 : fixed f2143 64 48=10374867972152 :=
  step p2143k40 (by decide +kernel : part f2143 64 40 8=330350807805)

private theorem p2143k55 : fixed f2143 64 55=11877916898668 :=
  step p2143k48 (by decide +kernel : part f2143 64 48 7=1503048926516)

theorem n2143 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)) 64 55=11877916898668 := f2143_eq ▸ p2143k55

private def f2155 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (1221614433) 9765625), (Rat.mk' (317287738089) 1600000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3067973) 4000000)⟩

private theorem f2155_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (486/625)=f2155 := by decide +kernel

private theorem p2155k8 : fixed f2155 64 8=346419257078 :=
  step (rfl : fixed f2155 64 0=0) (by decide +kernel : part f2155 64 0 8=346419257078)

private theorem p2155k16 : fixed f2155 64 16=3349785200303 :=
  step p2155k8 (by decide +kernel : part f2155 64 8 8=3003365943225)

private theorem p2155k24 : fixed f2155 64 24=8609775555719 :=
  step p2155k16 (by decide +kernel : part f2155 64 16 8=5259990355416)

private theorem p2155k32 : fixed f2155 64 32=13578355109024 :=
  step p2155k24 (by decide +kernel : part f2155 64 24 8=4968579553305)

private theorem p2155k40 : fixed f2155 64 40=15786161420312 :=
  step p2155k32 (by decide +kernel : part f2155 64 32 8=2207806311288)

private theorem p2155k48 : fixed f2155 64 48=15983083062245 :=
  step p2155k40 (by decide +kernel : part f2155 64 40 8=196921641933)

private theorem p2155k54 : fixed f2155 64 54=16261381876543 :=
  step p2155k48 (by decide +kernel : part f2155 64 48 6=278298814298)

theorem n2155 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (486/625)) 64 54=16261381876543 := f2155_eq ▸ p2155k54

private def f2156 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (57199338) 390625), (Rat.mk' (45326819727) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3067973) 4000000)⟩

private theorem f2156_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (486/625)=f2156 := by decide +kernel

private theorem p2156k8 : fixed f2156 32 8=202562136824 :=
  step (rfl : fixed f2156 32 0=0) (by decide +kernel : part f2156 32 0 8=202562136824)

private theorem p2156k16 : fixed f2156 32 16=761543175056 :=
  step p2156k8 (by decide +kernel : part f2156 32 8 8=558981038232)

private theorem p2156k24 : fixed f2156 32 24=868240448684 :=
  step p2156k16 (by decide +kernel : part f2156 32 16 8=106697273628)

private theorem p2156k27 : fixed f2156 32 27=879180112622 :=
  step p2156k24 (by decide +kernel : part f2156 32 24 3=10939663938)

theorem n2156 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (486/625)) 32 27=879180112622 := f2156_eq ▸ p2156k27

private def f2157 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (1221614433) 9765625), (Rat.mk' (45326819727) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2157_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7559/10000)=f2157 := by decide +kernel

private theorem p2157k8 : fixed f2157 64 8=330625986632 :=
  step (rfl : fixed f2157 64 0=0) (by decide +kernel : part f2157 64 0 8=330625986632)

private theorem p2157k16 : fixed f2157 64 16=2845005848241 :=
  step p2157k8 (by decide +kernel : part f2157 64 8 8=2514379861609)

private theorem p2157k24 : fixed f2157 64 24=6615847036899 :=
  step p2157k16 (by decide +kernel : part f2157 64 16 8=3770841188658)

private theorem p2157k32 : fixed f2157 64 32=10152291955322 :=
  step p2157k24 (by decide +kernel : part f2157 64 24 8=3536444918423)

private theorem p2157k40 : fixed f2157 64 40=12171426345755 :=
  step p2157k32 (by decide +kernel : part f2157 64 32 8=2019134390433)

private theorem p2157k48 : fixed f2157 64 48=12368347987688 :=
  step p2157k40 (by decide +kernel : part f2157 64 40 8=196921641933)

private theorem p2157k54 : fixed f2157 64 54=12912219608381 :=
  step p2157k48 (by decide +kernel : part f2157 64 48 6=543871620693)

theorem n2157 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7559/10000)) 64 54=12912219608381 := f2157_eq ▸ p2157k54

private def f2159 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (5808308185017) 40000000000), (Rat.mk' (33327) 128), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2159_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1873/2500)=f2159 := by decide +kernel

private theorem p2159k8 : fixed f2159 64 8=337195046082 :=
  step (rfl : fixed f2159 64 0=0) (by decide +kernel : part f2159 64 0 8=337195046082)

private theorem p2159k16 : fixed f2159 64 16=3032962071311 :=
  step p2159k8 (by decide +kernel : part f2159 64 8 8=2695767025229)

private theorem p2159k24 : fixed f2159 64 24=7223206128249 :=
  step p2159k16 (by decide +kernel : part f2159 64 16 8=4190244056938)

private theorem p2159k32 : fixed f2159 64 32=10799226580155 :=
  step p2159k24 (by decide +kernel : part f2159 64 24 8=3576020451906)

private theorem p2159k40 : fixed f2159 64 40=12098768718302 :=
  step p2159k32 (by decide +kernel : part f2159 64 32 8=1299542138147)

private theorem p2159k48 : fixed f2159 64 48=12176567636271 :=
  step p2159k40 (by decide +kernel : part f2159 64 40 8=77798917969)

private theorem p2159k55 : fixed f2159 64 55=12326772374765 :=
  step p2159k48 (by decide +kernel : part f2159 64 48 7=150204738494)

theorem n2159 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1873/2500)) 64 55=12326772374765 := f2159_eq ▸ p2159k55

private def f2160 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (5808308185017) 40000000000), (Rat.mk' (33327) 128), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2160_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (909/1250)=f2160 := by decide +kernel

private theorem p2160k8 : fixed f2160 32 8=173740145122 :=
  step (rfl : fixed f2160 32 0=0) (by decide +kernel : part f2160 32 0 8=173740145122)

private theorem p2160k16 : fixed f2160 32 16=610935568686 :=
  step p2160k8 (by decide +kernel : part f2160 32 8 8=437195423564)

private theorem p2160k24 : fixed f2160 32 24=731972116578 :=
  step p2160k16 (by decide +kernel : part f2160 32 16 8=121036547892)

private theorem p2160k28 : fixed f2160 32 28=788945368600 :=
  step p2160k24 (by decide +kernel : part f2160 32 24 4=56973252022)

theorem n2160 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (909/1250)) 32 28=788945368600 := f2160_eq ▸ p2160k28

private def f2166 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (2850433677) 19531250), (Rat.mk' (4761) 16), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2166_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1873/2500)=f2166 := by decide +kernel

private theorem p2166k8 : fixed f2166 128 8=389490605807 :=
  step (rfl : fixed f2166 128 0=0) (by decide +kernel : part f2166 128 0 8=389490605807)

private theorem p2166k16 : fixed f2166 128 16=5279664273303 :=
  step p2166k8 (by decide +kernel : part f2166 128 8 8=4890173667496)

private theorem p2166k24 : fixed f2166 128 24=20517340526550 :=
  step p2166k16 (by decide +kernel : part f2166 128 16 8=15237676253247)

private theorem p2166k32 : fixed f2166 128 32=46232829600257 :=
  step p2166k24 (by decide +kernel : part f2166 128 24 8=25715489073707)

private theorem p2166k40 : fixed f2166 128 40=76929690743228 :=
  step p2166k32 (by decide +kernel : part f2166 128 32 8=30696861142971)

private theorem p2166k48 : fixed f2166 128 48=106812693073054 :=
  step p2166k40 (by decide +kernel : part f2166 128 40 8=29883002329826)

private theorem p2166k56 : fixed f2166 128 56=132949941409763 :=
  step p2166k48 (by decide +kernel : part f2166 128 48 8=26137248336709)

private theorem p2166k64 : fixed f2166 128 64=154857231053472 :=
  step p2166k56 (by decide +kernel : part f2166 128 56 8=21907289643709)

private theorem p2166k72 : fixed f2166 128 72=169102087365561 :=
  step p2166k64 (by decide +kernel : part f2166 128 64 8=14244856312089)

private theorem p2166k80 : fixed f2166 128 80=171909193290158 :=
  step p2166k72 (by decide +kernel : part f2166 128 72 8=2807105924597)

private theorem p2166k88 : fixed f2166 128 88=172303716154286 :=
  step p2166k80 (by decide +kernel : part f2166 128 80 8=394522864128)

private theorem p2166k96 : fixed f2166 128 96=172726972654435 :=
  step p2166k88 (by decide +kernel : part f2166 128 88 8=423256500149)

private theorem p2166k104 : fixed f2166 128 104=173734285482743 :=
  step p2166k96 (by decide +kernel : part f2166 128 96 8=1007312828308)

private theorem p2166k112 : fixed f2166 128 112=174309003834544 :=
  step p2166k104 (by decide +kernel : part f2166 128 104 8=574718351801)

private theorem p2166k120 : fixed f2166 128 120=174358192806704 :=
  step p2166k112 (by decide +kernel : part f2166 128 112 8=49188972160)

private theorem p2166k128 : fixed f2166 128 128=174359062801730 :=
  step p2166k120 (by decide +kernel : part f2166 128 120 8=869995026)

theorem n2166 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1873/2500)) 128 128=174359062801730 := f2166_eq ▸ p2166k128

private def f2167 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (2850433677) 19531250), (Rat.mk' (4761) 16), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2167_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (909/1250)=f2167 := by decide +kernel

private theorem p2167k8 : fixed f2167 64 8=319112229123 :=
  step (rfl : fixed f2167 64 0=0) (by decide +kernel : part f2167 64 0 8=319112229123)

private theorem p2167k16 : fixed f2167 64 16=2508772573887 :=
  step p2167k8 (by decide +kernel : part f2167 64 8 8=2189660344764)

private theorem p2167k24 : fixed f2167 64 24=5348652346637 :=
  step p2167k16 (by decide +kernel : part f2167 64 16 8=2839879772750)

private theorem p2167k32 : fixed f2167 64 32=7763124912148 :=
  step p2167k24 (by decide +kernel : part f2167 64 24 8=2414472565511)

private theorem p2167k40 : fixed f2167 64 40=8946219218085 :=
  step p2167k32 (by decide +kernel : part f2167 64 32 8=1183094305937)

private theorem p2167k48 : fixed f2167 64 48=9020682170631 :=
  step p2167k40 (by decide +kernel : part f2167 64 40 8=74462952546)

private theorem p2167k56 : fixed f2167 64 56=9427351251082 :=
  step p2167k48 (by decide +kernel : part f2167 64 48 8=406669080451)

private theorem p2167k64 : fixed f2167 64 64=9503671763869 :=
  step p2167k56 (by decide +kernel : part f2167 64 56 8=76320512787)

theorem n2167 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (909/1250)) 64 64=9503671763869 := f2167_eq ▸ p2167k64

private def f2170 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (2850433677) 19531250), (Rat.mk' (4761) 16), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2170_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)=f2170 := by decide +kernel

private theorem p2170k8 : fixed f2170 128 8=378399405479 :=
  step (rfl : fixed f2170 128 0=0) (by decide +kernel : part f2170 128 0 8=378399405479)

private theorem p2170k16 : fixed f2170 128 16=4682641367354 :=
  step p2170k8 (by decide +kernel : part f2170 128 8 8=4304241961875)

private theorem p2170k24 : fixed f2170 128 24=15927886195692 :=
  step p2170k16 (by decide +kernel : part f2170 128 16 8=11245244828338)

private theorem p2170k32 : fixed f2170 128 32=30944943427358 :=
  step p2170k24 (by decide +kernel : part f2170 128 24 8=15017057231666)

private theorem p2170k40 : fixed f2170 128 40=44861843563304 :=
  step p2170k32 (by decide +kernel : part f2170 128 32 8=13916900135946)

private theorem p2170k48 : fixed f2170 128 48=55793926346364 :=
  step p2170k40 (by decide +kernel : part f2170 128 40 8=10932082783060)

private theorem p2170k56 : fixed f2170 128 56=64534053473759 :=
  step p2170k48 (by decide +kernel : part f2170 128 48 8=8740127127395)

private theorem p2170k64 : fixed f2170 128 64=73180640363207 :=
  step p2170k56 (by decide +kernel : part f2170 128 56 8=8646586889448)

private theorem p2170k72 : fixed f2170 128 72=83681513386166 :=
  step p2170k64 (by decide +kernel : part f2170 128 64 8=10500873022959)

private theorem p2170k80 : fixed f2170 128 80=86488619310763 :=
  step p2170k72 (by decide +kernel : part f2170 128 72 8=2807105924597)

private theorem p2170k88 : fixed f2170 128 88=86883142174891 :=
  step p2170k80 (by decide +kernel : part f2170 128 80 8=394522864128)

private theorem p2170k96 : fixed f2170 128 96=87306398675040 :=
  step p2170k88 (by decide +kernel : part f2170 128 88 8=423256500149)

private theorem p2170k104 : fixed f2170 128 104=88375974117373 :=
  step p2170k96 (by decide +kernel : part f2170 128 96 8=1069575442333)

private theorem p2170k112 : fixed f2170 128 112=95052856096285 :=
  step p2170k104 (by decide +kernel : part f2170 128 104 8=6676881978912)

private theorem p2170k120 : fixed f2170 128 120=160715518379124 :=
  step p2170k112 (by decide +kernel : part f2170 128 112 8=65662662282839)

private theorem p2170k127 : fixed f2170 128 127=172160378697017 :=
  step p2170k120 (by decide +kernel : part f2170 128 120 7=11444860317893)

theorem n2170 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)) 128 127=172160378697017 := f2170_eq ▸ p2170k127

private def f2186 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (17408471242851) 160000000000), (Rat.mk' (66171008) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (155023833) 156250000)⟩

private theorem f2186_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3497/5000)=f2186 := by decide +kernel

private theorem p2186k8 : fixed f2186 128 8=390611808631 :=
  step (rfl : fixed f2186 128 0=0) (by decide +kernel : part f2186 128 0 8=390611808631)

private theorem p2186k16 : fixed f2186 128 16=5349717980504 :=
  step p2186k8 (by decide +kernel : part f2186 128 8 8=4959106171873)

private theorem p2186k24 : fixed f2186 128 24=21206947042974 :=
  step p2186k16 (by decide +kernel : part f2186 128 16 8=15857229062470)

private theorem p2186k32 : fixed f2186 128 32=49338905756069 :=
  step p2186k24 (by decide +kernel : part f2186 128 24 8=28131958713095)

private theorem p2186k40 : fixed f2186 128 40=85962637146462 :=
  step p2186k32 (by decide +kernel : part f2186 128 32 8=36623731390393)

private theorem p2186k48 : fixed f2186 128 48=126908530205558 :=
  step p2186k40 (by decide +kernel : part f2186 128 40 8=40945893059096)

private theorem p2186k56 : fixed f2186 128 56=170875293810099 :=
  step p2186k48 (by decide +kernel : part f2186 128 48 8=43966763604541)

private theorem p2186k64 : fixed f2186 128 64=219845049019169 :=
  step p2186k56 (by decide +kernel : part f2186 128 56 8=48969755209070)

private theorem p2186k72 : fixed f2186 128 72=266057989863570 :=
  step p2186k64 (by decide +kernel : part f2186 128 64 8=46212940844401)

private theorem p2186k80 : fixed f2186 128 80=281915846897461 :=
  step p2186k72 (by decide +kernel : part f2186 128 72 8=15857857033891)

private theorem p2186k88 : fixed f2186 128 88=286569999948042 :=
  step p2186k80 (by decide +kernel : part f2186 128 80 8=4654153050581)

private theorem p2186k96 : fixed f2186 128 96=292386728731224 :=
  step p2186k88 (by decide +kernel : part f2186 128 88 8=5816728783182)

private theorem p2186k98 : fixed f2186 128 98=294523398099039 :=
  step p2186k96 (by decide +kernel : part f2186 128 96 2=2136669367815)

theorem n2186 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3497/5000)) 128 98=294523398099039 := f2186_eq ▸ p2186k98

private def f2190 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (129869877157074344979) 1000000000000000000), (Rat.mk' (9567382969) 50000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2190_eq : frame ⟨⟨(94923/100000),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)=f2190 := by decide +kernel

private theorem p2190k8 : fixed f2190 128 8=391912680690 :=
  step (rfl : fixed f2190 128 0=0) (by decide +kernel : part f2190 128 0 8=391912680690)

private theorem p2190k16 : fixed f2190 128 16=5421298185985 :=
  step p2190k8 (by decide +kernel : part f2190 128 8 8=5029385505295)

private theorem p2190k24 : fixed f2190 128 24=21775941322626 :=
  step p2190k16 (by decide +kernel : part f2190 128 16 8=16354643136641)

private theorem p2190k32 : fixed f2190 128 32=51267375011212 :=
  step p2190k24 (by decide +kernel : part f2190 128 24 8=29491433688586)

private theorem p2190k40 : fixed f2190 128 40=89868755908872 :=
  step p2190k32 (by decide +kernel : part f2190 128 32 8=38601380897660)

private theorem p2190k48 : fixed f2190 128 48=132230007630160 :=
  step p2190k40 (by decide +kernel : part f2190 128 40 8=42361251721288)

private theorem p2190k56 : fixed f2190 128 56=175185076688285 :=
  step p2190k48 (by decide +kernel : part f2190 128 48 8=42955069058125)

private theorem p2190k64 : fixed f2190 128 64=218032034191478 :=
  step p2190k56 (by decide +kernel : part f2190 128 56 8=42846957503193)

private theorem p2190k72 : fixed f2190 128 72=246713021960177 :=
  step p2190k64 (by decide +kernel : part f2190 128 64 8=28680987768699)

private theorem p2190k80 : fixed f2190 128 80=253838542762879 :=
  step p2190k72 (by decide +kernel : part f2190 128 72 8=7125520802702)

private theorem p2190k88 : fixed f2190 128 88=255528132228532 :=
  step p2190k80 (by decide +kernel : part f2190 128 80 8=1689589465653)

private theorem p2190k96 : fixed f2190 128 96=257663872678478 :=
  step p2190k88 (by decide +kernel : part f2190 128 88 8=2135740449946)

private theorem p2190k100 : fixed f2190 128 100=259516877617443 :=
  step p2190k96 (by decide +kernel : part f2190 128 96 4=1853004938965)

theorem n2190 : fixed (frame ⟨⟨(94923/100000),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)) 128 100=259516877617443 := f2190_eq ▸ p2190k100

private def f2192 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (6994744000666331) 61035156250000), (Rat.mk' (66971680783) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2192_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6727/10000)=f2192 := by decide +kernel

private theorem p2192k8 : fixed f2192 128 8=389640361106 :=
  step (rfl : fixed f2192 128 0=0) (by decide +kernel : part f2192 128 0 8=389640361106)

private theorem p2192k16 : fixed f2192 128 16=5295244690081 :=
  step p2192k8 (by decide +kernel : part f2192 128 8 8=4905604328975)

private theorem p2192k24 : fixed f2192 128 24=20763752409887 :=
  step p2192k16 (by decide +kernel : part f2192 128 16 8=15468507719806)

private theorem p2192k32 : fixed f2192 128 32=47762598771501 :=
  step p2192k24 (by decide +kernel : part f2192 128 24 8=26998846361614)

private theorem p2192k40 : fixed f2192 128 40=82458095629397 :=
  step p2192k32 (by decide +kernel : part f2192 128 32 8=34695496857896)

private theorem p2192k48 : fixed f2192 128 48=121126819003962 :=
  step p2192k40 (by decide +kernel : part f2192 128 40 8=38668723374565)

private theorem p2192k56 : fixed f2192 128 56=163166015845784 :=
  step p2192k48 (by decide +kernel : part f2192 128 48 8=42039196841822)

private theorem p2192k64 : fixed f2192 128 64=211440390950307 :=
  step p2192k56 (by decide +kernel : part f2192 128 56 8=48274375104523)

private theorem p2192k72 : fixed f2192 128 72=254631922512023 :=
  step p2192k64 (by decide +kernel : part f2192 128 64 8=43191531561716)

private theorem p2192k80 : fixed f2192 128 80=268319963518993 :=
  step p2192k72 (by decide +kernel : part f2192 128 72 8=13688041006970)

private theorem p2192k88 : fixed f2192 128 88=272419317190840 :=
  step p2192k80 (by decide +kernel : part f2192 128 80 8=4099353671847)

private theorem p2192k96 : fixed f2192 128 96=277736958840502 :=
  step p2192k88 (by decide +kernel : part f2192 128 88 8=5317641649662)

private theorem p2192k100 : fixed f2192 128 100=282234012487152 :=
  step p2192k96 (by decide +kernel : part f2192 128 96 4=4497053646650)

theorem n2192 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6727/10000)) 128 100=282234012487152 := f2192_eq ▸ p2192k100

private def f2193 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (163756548510583) 1220703125000), (Rat.mk' (9567382969) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2193_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (6727/10000)=f2193 := by decide +kernel

private theorem p2193k8 : fixed f2193 32 8=187049383841 :=
  step (rfl : fixed f2193 32 0=0) (by decide +kernel : part f2193 32 0 8=187049383841)

private theorem p2193k16 : fixed f2193 32 16=819478142403 :=
  step p2193k8 (by decide +kernel : part f2193 32 8 8=632428758562)

private theorem p2193k24 : fixed f2193 32 24=1035807447802 :=
  step p2193k16 (by decide +kernel : part f2193 32 16 8=216329305399)

private theorem p2193k25 : fixed f2193 32 25=1051647891981 :=
  step p2193k24 (by decide +kernel : part f2193 32 24 1=15840444179)

theorem n2193 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (6727/10000)) 32 25=1051647891981 := f2193_eq ▸ p2193k25

private def f2199 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (62744361920019) 640000000000), (Rat.mk' (66171008) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2199_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6639/10000)=f2199 := by decide +kernel

private theorem p2199k8 : fixed f2199 128 8=388724183792 :=
  step (rfl : fixed f2199 128 0=0) (by decide +kernel : part f2199 128 0 8=388724183792)

private theorem p2199k16 : fixed f2199 128 16=5239182048350 :=
  step p2199k8 (by decide +kernel : part f2199 128 8 8=4850457864558)

private theorem p2199k24 : fixed f2199 128 24=20249484414816 :=
  step p2199k16 (by decide +kernel : part f2199 128 16 8=15010302366466)

private theorem p2199k32 : fixed f2199 128 32=45632900810645 :=
  step p2199k24 (by decide +kernel : part f2199 128 24 8=25383416395829)

private theorem p2199k40 : fixed f2199 128 40=76752627321175 :=
  step p2199k32 (by decide +kernel : part f2199 128 32 8=31119726510530)

private theorem p2199k48 : fixed f2199 128 48=109443982133463 :=
  step p2199k40 (by decide +kernel : part f2199 128 40 8=32691354812288)

private theorem p2199k56 : fixed f2199 128 56=143278603149862 :=
  step p2199k48 (by decide +kernel : part f2199 128 48 8=33834621016399)

private theorem p2199k64 : fixed f2199 128 64=182967006419591 :=
  step p2199k56 (by decide +kernel : part f2199 128 56 8=39688403269729)

private theorem p2199k72 : fixed f2199 128 72=236175254750883 :=
  step p2199k64 (by decide +kernel : part f2199 128 64 8=53208248331292)

private theorem p2199k80 : fixed f2199 128 80=261574619173469 :=
  step p2199k72 (by decide +kernel : part f2199 128 72 8=25399364422586)

private theorem p2199k88 : fixed f2199 128 88=270417767335862 :=
  step p2199k80 (by decide +kernel : part f2199 128 80 8=8843148162393)

private theorem p2199k96 : fixed f2199 128 96=281707683646921 :=
  step p2199k88 (by decide +kernel : part f2199 128 88 8=11289916311059)

private theorem p2199k97 : fixed f2199 128 97=283655211931046 :=
  step p2199k96 (by decide +kernel : part f2199 128 96 1=1947528284125)

theorem n2199 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6639/10000)) 128 97=283655211931046 := f2199_eq ▸ p2199k97

end Borcea.HighDrift.Light.Remaining299
