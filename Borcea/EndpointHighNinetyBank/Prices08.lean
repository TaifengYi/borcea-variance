import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f245 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f245_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f245 := by decide +kernel

private theorem p245k8 : fixed f245 64 8=351652848324 :=
  step (rfl : fixed f245 64 0=0) (by decide +kernel : part f245 64 0 8=351652848324)

private theorem p245k16 : fixed f245 64 16=3545324746914 :=
  step p245k8 (by decide +kernel : part f245 64 8 8=3193671898590)

private theorem p245k24 : fixed f245 64 24=9620179150039 :=
  step p245k16 (by decide +kernel : part f245 64 16 8=6074854403125)

private theorem p245k32 : fixed f245 64 32=16324916868209 :=
  step p245k24 (by decide +kernel : part f245 64 24 8=6704737718170)

private theorem p245k40 : fixed f245 64 40=24859548406550 :=
  step p245k32 (by decide +kernel : part f245 64 32 8=8534631538341)

private theorem p245k48 : fixed f245 64 48=30724382231186 :=
  step p245k40 (by decide +kernel : part f245 64 40 8=5864833824636)

private theorem p245k54 : fixed f245 64 54=39973936014093 :=
  step p245k48 (by decide +kernel : part f245 64 48 6=9249553782907)

theorem n245 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 54=39973936014093 := f245_eq ▸ p245k54

private def f249 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f249_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f249 := by decide +kernel

private theorem p249k8 : fixed f249 128 8=395164136123 :=
  step (rfl : fixed f249 128 0=0) (by decide +kernel : part f249 128 0 8=395164136123)

private theorem p249k16 : fixed f249 128 16=5615124670986 :=
  step p249k8 (by decide +kernel : part f249 128 8 8=5219960534863)

private theorem p249k24 : fixed f249 128 24=23483049083565 :=
  step p249k16 (by decide +kernel : part f249 128 16 8=17867924412579)

private theorem p249k32 : fixed f249 128 32=57922707808148 :=
  step p249k24 (by decide +kernel : part f249 128 24 8=34439658724583)

private theorem p249k40 : fixed f249 128 40=106244611659951 :=
  step p249k32 (by decide +kernel : part f249 128 32 8=48321903851803)

private theorem p249k48 : fixed f249 128 48=162519582168696 :=
  step p249k40 (by decide +kernel : part f249 128 40 8=56274970508745)

private theorem p249k56 : fixed f249 128 56=222222738160996 :=
  step p249k48 (by decide +kernel : part f249 128 48 8=59703155992300)

private theorem p249k64 : fixed f249 128 64=284847407336073 :=
  step p249k56 (by decide +kernel : part f249 128 56 8=62624669175077)

private theorem p249k72 : fixed f249 128 72=355295315258485 :=
  step p249k64 (by decide +kernel : part f249 128 64 8=70447907922412)

private theorem p249k80 : fixed f249 128 80=445813887894020 :=
  step p249k72 (by decide +kernel : part f249 128 72 8=90518572635535)

private theorem p249k88 : fixed f249 128 88=505864094257791 :=
  step p249k80 (by decide +kernel : part f249 128 80 8=60050206363771)

private theorem p249k96 : fixed f249 128 96=561265139095193 :=
  step p249k88 (by decide +kernel : part f249 128 88 8=55401044837402)

private theorem p249k104 : fixed f249 128 104=654301886702192 :=
  step p249k96 (by decide +kernel : part f249 128 96 8=93036747606999)

private theorem p249k109 : fixed f249 128 109=764849270270902 :=
  step p249k104 (by decide +kernel : part f249 128 104 5=110547383568710)

theorem n249 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 128 109=764849270270902 := f249_eq ▸ p249k109

private def f250 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (4220991) 80000), (Rat.mk' (100861) 1600), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f250_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f250 := by decide +kernel

private theorem p250k8 : fixed f250 64 8=351704362571 :=
  step (rfl : fixed f250 64 0=0) (by decide +kernel : part f250 64 0 8=351704362571)

private theorem p250k16 : fixed f250 64 16=3547092896288 :=
  step p250k8 (by decide +kernel : part f250 64 8 8=3195388533717)

private theorem p250k24 : fixed f250 64 24=9630101266369 :=
  step p250k16 (by decide +kernel : part f250 64 16 8=6083008370081)

private theorem p250k32 : fixed f250 64 32=16353380090356 :=
  step p250k24 (by decide +kernel : part f250 64 24 8=6723278823987)

private theorem p250k40 : fixed f250 64 40=24952542318456 :=
  step p250k32 (by decide +kernel : part f250 64 32 8=8599162228100)

private theorem p250k48 : fixed f250 64 48=31073744885794 :=
  step p250k40 (by decide +kernel : part f250 64 40 8=6121202567338)

private theorem p250k55 : fixed f250 64 55=44252490700816 :=
  step p250k48 (by decide +kernel : part f250 64 48 7=13178745815022)

theorem n250 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 55=44252490700816 := f250_eq ▸ p250k55

private def f251 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (2678741) 51200), (Rat.mk' (42229) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f251_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f251 := by decide +kernel

private theorem p251k8 : fixed f251 128 8=394092127433 :=
  step (rfl : fixed f251 128 0=0) (by decide +kernel : part f251 128 0 8=394092127433)

private theorem p251k16 : fixed f251 128 16=5550546058545 :=
  step p251k8 (by decide +kernel : part f251 128 8 8=5156453931112)

private theorem p251k24 : fixed f251 128 24=22892167577623 :=
  step p251k16 (by decide +kernel : part f251 128 16 8=17341621519078)

private theorem p251k32 : fixed f251 128 32=55489531321386 :=
  step p251k24 (by decide +kernel : part f251 128 24 8=32597363743763)

private theorem p251k40 : fixed f251 128 40=99844543517160 :=
  step p251k32 (by decide +kernel : part f251 128 32 8=44355012195774)

private theorem p251k48 : fixed f251 128 48=149785184155006 :=
  step p251k40 (by decide +kernel : part f251 128 40 8=49940640637846)

private theorem p251k56 : fixed f251 128 56=201018970899394 :=
  step p251k48 (by decide +kernel : part f251 128 48 8=51233786744388)

private theorem p251k64 : fixed f251 128 64=253203484499231 :=
  step p251k56 (by decide +kernel : part f251 128 56 8=52184513599837)

private theorem p251k72 : fixed f251 128 72=310722339245954 :=
  step p251k64 (by decide +kernel : part f251 128 64 8=57518854746723)

private theorem p251k80 : fixed f251 128 80=384295788160521 :=
  step p251k72 (by decide +kernel : part f251 128 72 8=73573448914567)

private theorem p251k88 : fixed f251 128 88=431749095968451 :=
  step p251k80 (by decide +kernel : part f251 128 80 8=47453307807930)

private theorem p251k96 : fixed f251 128 96=475053966771710 :=
  step p251k88 (by decide +kernel : part f251 128 88 8=43304870803259)

private theorem p251k104 : fixed f251 128 104=548989982973127 :=
  step p251k96 (by decide +kernel : part f251 128 96 8=73936016201417)

private theorem p251k110 : fixed f251 128 110=665924901679056 :=
  step p251k104 (by decide +kernel : part f251 128 104 6=116934918705929)

theorem n251 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 128 110=665924901679056 := f251_eq ▸ p251k110

private def f252 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (18186739) 320000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f252_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f252 := by decide +kernel

private theorem p252k8 : fixed f252 64 8=347567963888 :=
  step (rfl : fixed f252 64 0=0) (by decide +kernel : part f252 64 0 8=347567963888)

private theorem p252k16 : fixed f252 64 16=3388226792540 :=
  step p252k8 (by decide +kernel : part f252 64 8 8=3040658828652)

private theorem p252k24 : fixed f252 64 24=8823101749962 :=
  step p252k16 (by decide +kernel : part f252 64 16 8=5434874957422)

private theorem p252k32 : fixed f252 64 32=14418090151691 :=
  step p252k24 (by decide +kernel : part f252 64 24 8=5594988401729)

private theorem p252k40 : fixed f252 64 40=21291152824359 :=
  step p252k32 (by decide +kernel : part f252 64 32 8=6873062672668)

private theorem p252k48 : fixed f252 64 48=26001375059748 :=
  step p252k40 (by decide +kernel : part f252 64 40 8=4710222235389)

private theorem p252k55 : fixed f252 64 55=36507436042170 :=
  step p252k48 (by decide +kernel : part f252 64 48 7=10506060982422)

theorem n252 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 55=36507436042170 := f252_eq ▸ p252k55

private def f258 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f258_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,8,16⟩ : Slab).box) 0=f258 := by decide +kernel

private theorem p258k8 : fixed f258 128 8=397170550126 :=
  step (rfl : fixed f258 128 0=0) (by decide +kernel : part f258 128 0 8=397170550126)

private theorem p258k16 : fixed f258 128 16=5732577281619 :=
  step p258k8 (by decide +kernel : part f258 128 8 8=5335406731493)

private theorem p258k24 : fixed f258 128 24=24502702763603 :=
  step p258k16 (by decide +kernel : part f258 128 16 8=18770125481984)

private theorem p258k32 : fixed f258 128 32=61767642396453 :=
  step p258k24 (by decide +kernel : part f258 128 24 8=37264939632850)

private theorem p258k40 : fixed f258 128 40=115020325564950 :=
  step p258k32 (by decide +kernel : part f258 128 32 8=53252683168497)

private theorem p258k48 : fixed f258 128 48=176418348517907 :=
  step p258k40 (by decide +kernel : part f258 128 40 8=61398022952957)

private theorem p258k56 : fixed f258 128 56=237878291548627 :=
  step p258k48 (by decide +kernel : part f258 128 48 8=61459943030720)

private theorem p258k64 : fixed f258 128 64=294649031238198 :=
  step p258k56 (by decide +kernel : part f258 128 56 8=56770739689571)

private theorem p258k72 : fixed f258 128 72=346089169894842 :=
  step p258k64 (by decide +kernel : part f258 128 64 8=51440138656644)

private theorem p258k80 : fixed f258 128 80=395097967237633 :=
  step p258k72 (by decide +kernel : part f258 128 72 8=49008797342791)

private theorem p258k88 : fixed f258 128 88=448551844214062 :=
  step p258k80 (by decide +kernel : part f258 128 80 8=53453876976429)

private theorem p258k96 : fixed f258 128 96=523025192739712 :=
  step p258k88 (by decide +kernel : part f258 128 88 8=74473348525650)

private theorem p258k104 : fixed f258 128 104=665503899271185 :=
  step p258k96 (by decide +kernel : part f258 128 96 8=142478706531473)

private theorem p258k107 : fixed f258 128 107=752558408182734 :=
  step p258k104 (by decide +kernel : part f258 128 104 3=87054508911549)

theorem n258 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,8,16⟩ : Slab).box) 0) 128 107=752558408182734 := f258_eq ▸ p258k107

private def f263 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f263_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f263 := by decide +kernel

private theorem p263k8 : fixed f263 128 8=397191790791 :=
  step (rfl : fixed f263 128 0=0) (by decide +kernel : part f263 128 0 8=397191790791)

private theorem p263k16 : fixed f263 128 16=5739110997714 :=
  step p263k8 (by decide +kernel : part f263 128 8 8=5341919206923)

private theorem p263k24 : fixed f263 128 24=24644208103775 :=
  step p263k16 (by decide +kernel : part f263 128 16 8=18905097106061)

private theorem p263k32 : fixed f263 128 32=62848726027591 :=
  step p263k24 (by decide +kernel : part f263 128 24 8=38204517923816)

private theorem p263k40 : fixed f263 128 40=119644665906357 :=
  step p263k32 (by decide +kernel : part f263 128 32 8=56795939878766)

private theorem p263k48 : fixed f263 128 48=190126305295063 :=
  step p263k40 (by decide +kernel : part f263 128 40 8=70481639388706)

private theorem p263k56 : fixed f263 128 56=269767393175531 :=
  step p263k48 (by decide +kernel : part f263 128 48 8=79641087880468)

private theorem p263k64 : fixed f263 128 64=358026963672698 :=
  step p263k56 (by decide +kernel : part f263 128 56 8=88259570497167)

private theorem p263k72 : fixed f263 128 72=461138351956426 :=
  step p263k64 (by decide +kernel : part f263 128 64 8=103111388283728)

private theorem p263k80 : fixed f263 128 80=594213793904564 :=
  step p263k72 (by decide +kernel : part f263 128 72 8=133075441948138)

private theorem p263k88 : fixed f263 128 88=687255533466380 :=
  step p263k80 (by decide +kernel : part f263 128 80 8=93041739561816)

private theorem p263k96 : fixed f263 128 96=774341076498606 :=
  step p263k88 (by decide +kernel : part f263 128 88 8=87085543032226)

private theorem p263k104 : fixed f263 128 104=915975983933305 :=
  step p263k96 (by decide +kernel : part f263 128 96 8=141634907434699)

private theorem p263k107 : fixed f263 128 107=1000985686258718 :=
  step p263k104 (by decide +kernel : part f263 128 104 3=85009702325413)

theorem n263 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 128 107=1000985686258718 := f263_eq ▸ p263k107

private def f264 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (436449) 10000), (Rat.mk' (77841) 1600), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f264_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f264 := by decide +kernel

private theorem p264k8 : fixed f264 128 8=396641759841 :=
  step (rfl : fixed f264 128 0=0) (by decide +kernel : part f264 128 0 8=396641759841)

private theorem p264k16 : fixed f264 128 16=5705336341035 :=
  step p264k8 (by decide +kernel : part f264 128 8 8=5308694581194)

private theorem p264k24 : fixed f264 128 24=24324580878415 :=
  step p264k16 (by decide +kernel : part f264 128 16 8=18619244537380)

private theorem p264k32 : fixed f264 128 32=61473195494322 :=
  step p264k24 (by decide +kernel : part f264 128 24 8=37148614615907)

private theorem p264k40 : fixed f264 128 40=115841381692048 :=
  step p264k32 (by decide +kernel : part f264 128 32 8=54368186197726)

private theorem p264k48 : fixed f264 128 48=182156201517010 :=
  step p264k40 (by decide +kernel : part f264 128 40 8=66314819824962)

private theorem p264k56 : fixed f264 128 56=255808938473462 :=
  step p264k48 (by decide +kernel : part f264 128 48 8=73652736956452)

private theorem p264k64 : fixed f264 128 64=336200334567344 :=
  step p264k56 (by decide +kernel : part f264 128 56 8=80391396093882)

private theorem p264k72 : fixed f264 128 72=429111067593658 :=
  step p264k64 (by decide +kernel : part f264 128 64 8=92910733026314)

private theorem p264k80 : fixed f264 128 80=548453871338581 :=
  step p264k72 (by decide +kernel : part f264 128 72 8=119342803744923)

private theorem p264k88 : fixed f264 128 88=629575722117870 :=
  step p264k80 (by decide +kernel : part f264 128 80 8=81121850779289)

private theorem p264k96 : fixed f264 128 96=704120192945526 :=
  step p264k88 (by decide +kernel : part f264 128 88 8=74544470827656)

private theorem p264k104 : fixed f264 128 104=826381189305698 :=
  step p264k96 (by decide +kernel : part f264 128 96 8=122260996360172)

private theorem p264k107 : fixed f264 128 107=900636940749516 :=
  step p264k104 (by decide +kernel : part f264 128 104 3=74255751443818)

theorem n264 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 128 107=900636940749516 := f264_eq ▸ p264k107

private def f265 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f265_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f265 := by decide +kernel

private theorem p265k8 : fixed f265 128 8=396695404305 :=
  step (rfl : fixed f265 128 0=0) (by decide +kernel : part f265 128 0 8=396695404305)

private theorem p265k16 : fixed f265 128 16=5708615202082 :=
  step p265k8 (by decide +kernel : part f265 128 8 8=5311919797777)

private theorem p265k24 : fixed f265 128 24=24355324105243 :=
  step p265k16 (by decide +kernel : part f265 128 16 8=18646708903161)

private theorem p265k32 : fixed f265 128 32=61605128755223 :=
  step p265k24 (by decide +kernel : part f265 128 24 8=37249804649980)

private theorem p265k40 : fixed f265 128 40=116206075646195 :=
  step p265k32 (by decide +kernel : part f265 128 32 8=54600946890972)

private theorem p265k48 : fixed f265 128 48=182921415113357 :=
  step p265k40 (by decide +kernel : part f265 128 40 8=66715339467162)

private theorem p265k56 : fixed f265 128 56=257155008066661 :=
  step p265k48 (by decide +kernel : part f265 128 48 8=74233592953304)

private theorem p265k64 : fixed f265 128 64=338322270216932 :=
  step p265k56 (by decide +kernel : part f265 128 56 8=81167262150271)

private theorem p265k72 : fixed f265 128 72=432269782260939 :=
  step p265k64 (by decide +kernel : part f265 128 64 8=93947512044007)

private theorem p265k80 : fixed f265 128 80=553292069043841 :=
  step p265k72 (by decide +kernel : part f265 128 72 8=121022286782902)

private theorem p265k88 : fixed f265 128 88=636558833310061 :=
  step p265k80 (by decide +kernel : part f265 128 80 8=83266764266220)

private theorem p265k96 : fixed f265 128 96=713981113808767 :=
  step p265k88 (by decide +kernel : part f265 128 88 8=77422280498706)

private theorem p265k104 : fixed f265 128 104=840889995893634 :=
  step p265k96 (by decide +kernel : part f265 128 96 8=126908882084867)

private theorem p265k107 : fixed f265 128 107=917843251769212 :=
  step p265k104 (by decide +kernel : part f265 128 104 3=76953255875578)

theorem n265 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 128 107=917843251769212 := f265_eq ▸ p265k107

private def f266 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f266_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f266 := by decide +kernel

private theorem p266k8 : fixed f266 128 8=395388145541 :=
  step (rfl : fixed f266 128 0=0) (by decide +kernel : part f266 128 0 8=395388145541)

private theorem p266k16 : fixed f266 128 16=5627481046778 :=
  step p266k8 (by decide +kernel : part f266 128 8 8=5232092901237)

private theorem p266k24 : fixed f266 128 24=23575492711975 :=
  step p266k16 (by decide +kernel : part f266 128 16 8=17948011665197)

private theorem p266k32 : fixed f266 128 32=58177564952348 :=
  step p266k24 (by decide +kernel : part f266 128 24 8=34602072240373)

private theorem p266k40 : fixed f266 128 40=106467922436282 :=
  step p266k32 (by decide +kernel : part f266 128 32 8=48290357483934)

private theorem p266k48 : fixed f266 128 48=161817016067668 :=
  step p266k40 (by decide +kernel : part f266 128 40 8=55349093631386)

private theorem p266k56 : fixed f266 128 56=218639081484070 :=
  step p266k48 (by decide +kernel : part f266 128 48 8=56822065416402)

private theorem p266k64 : fixed f266 128 64=274903814221547 :=
  step p266k56 (by decide +kernel : part f266 128 56 8=56264732737477)

private theorem p266k72 : fixed f266 128 72=332646337674026 :=
  step p266k64 (by decide +kernel : part f266 128 64 8=57742523452479)

private theorem p266k80 : fixed f266 128 80=398830846779493 :=
  step p266k72 (by decide +kernel : part f266 128 72 8=66184509105467)

private theorem p266k88 : fixed f266 128 88=478607479551913 :=
  step p266k80 (by decide +kernel : part f266 128 80 8=79776632772420)

private theorem p266k96 : fixed f266 128 96=567825513962668 :=
  step p266k88 (by decide +kernel : part f266 128 88 8=89218034410755)

private theorem p266k104 : fixed f266 128 104=712952709374041 :=
  step p266k96 (by decide +kernel : part f266 128 96 8=145127195411373)

private theorem p266k107 : fixed f266 128 107=800007218285590 :=
  step p266k104 (by decide +kernel : part f266 128 104 3=87054508911549)

theorem n266 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 128 107=800007218285590 := f266_eq ▸ p266k107

private def f267 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f267_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f267 := by decide +kernel

private theorem p267k8 : fixed f267 128 8=396144540233 :=
  step (rfl : fixed f267 128 0=0) (by decide +kernel : part f267 128 0 8=396144540233)

private theorem p267k16 : fixed f267 128 16=5674831243885 :=
  step p267k8 (by decide +kernel : part f267 128 8 8=5278686703652)

private theorem p267k24 : fixed f267 128 24=24038010829194 :=
  step p267k16 (by decide +kernel : part f267 128 16 8=18363179585309)

private theorem p267k32 : fixed f267 128 32=60252715957780 :=
  step p267k24 (by decide +kernel : part f267 128 24 8=36214705128586)

private theorem p267k40 : fixed f267 128 40=112506685017027 :=
  step p267k32 (by decide +kernel : part f267 128 32 8=52253969059247)

private theorem p267k48 : fixed f267 128 48=175255530111285 :=
  step p267k40 (by decide +kernel : part f267 128 40 8=62748845094258)

private theorem p267k56 : fixed f267 128 56=243875589778910 :=
  step p267k48 (by decide +kernel : part f267 128 48 8=68620059667625)

private theorem p267k64 : fixed f267 128 64=317765450880340 :=
  step p267k56 (by decide +kernel : part f267 128 56 8=73889861101430)

private theorem p267k72 : fixed f267 128 72=402365028589095 :=
  step p267k64 (by decide +kernel : part f267 128 64 8=84599577708755)

private theorem p267k80 : fixed f267 128 80=510834326492102 :=
  step p267k72 (by decide +kernel : part f267 128 72 8=108469297903007)

private theorem p267k88 : fixed f267 128 88=583412562885630 :=
  step p267k80 (by decide +kernel : part f267 128 80 8=72578236393528)

private theorem p267k96 : fixed f267 128 96=649678271103689 :=
  step p267k88 (by decide +kernel : part f267 128 88 8=66265708218059)

private theorem p267k104 : fixed f267 128 104=759217509575161 :=
  step p267k96 (by decide +kernel : part f267 128 96 8=109539238471472)

private theorem p267k107 : fixed f267 128 107=826429921793479 :=
  step p267k104 (by decide +kernel : part f267 128 104 3=67212412218318)

theorem n267 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 128 107=826429921793479 := f267_eq ▸ p267k107

private def f270 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f270_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f270 := by decide +kernel

private theorem p270k8 : fixed f270 128 8=396201265470 :=
  step (rfl : fixed f270 128 0=0) (by decide +kernel : part f270 128 0 8=396201265470)

private theorem p270k16 : fixed f270 128 16=5678169437411 :=
  step p270k8 (by decide +kernel : part f270 128 8 8=5281968171941)

private theorem p270k24 : fixed f270 128 24=24068971009296 :=
  step p270k16 (by decide +kernel : part f270 128 16 8=18390801571885)

private theorem p270k32 : fixed f270 128 32=60384600786061 :=
  step p270k24 (by decide +kernel : part f270 128 24 8=36315629776765)

private theorem p270k40 : fixed f270 128 40=112868904321507 :=
  step p270k32 (by decide +kernel : part f270 128 32 8=52484303535446)

private theorem p270k48 : fixed f270 128 48=176012549509547 :=
  step p270k40 (by decide +kernel : part f270 128 40 8=63143645188040)

private theorem p270k56 : fixed f270 128 56=245204493691246 :=
  step p270k48 (by decide +kernel : part f270 128 48 8=69191944181699)

private theorem p270k64 : fixed f270 128 64=319864248580084 :=
  step p270k56 (by decide +kernel : part f270 128 56 8=74659754888838)

private theorem p270k72 : fixed f270 128 72=405512877967319 :=
  step p270k64 (by decide +kernel : part f270 128 64 8=85648629387235)

private theorem p270k80 : fixed f270 128 80=515927646505934 :=
  step p270k72 (by decide +kernel : part f270 128 72 8=110414768538615)

private theorem p270k88 : fixed f270 128 88=591450642906928 :=
  step p270k80 (by decide +kernel : part f270 128 80 8=75522996400994)

private theorem p270k96 : fixed f270 128 96=661949822411613 :=
  step p270k88 (by decide +kernel : part f270 128 88 8=70499179504685)

private theorem p270k104 : fixed f270 128 104=778446072215100 :=
  step p270k96 (by decide +kernel : part f270 128 96 8=116496249803487)

private theorem p270k108 : fixed f270 128 108=879489061487092 :=
  step p270k104 (by decide +kernel : part f270 128 104 4=101042989271992)

theorem n270 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 128 108=879489061487092 := f270_eq ▸ p270k108

private def f271 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f271_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f271 := by decide +kernel

private theorem p271k8 : fixed f271 64 8=355599152142 :=
  step (rfl : fixed f271 64 0=0) (by decide +kernel : part f271 64 0 8=355599152142)

private theorem p271k16 : fixed f271 64 16=3702676048203 :=
  step p271k8 (by decide +kernel : part f271 64 8 8=3347076896061)

private theorem p271k24 : fixed f271 64 24=10460434439489 :=
  step p271k16 (by decide +kernel : part f271 64 16 8=6757758391286)

private theorem p271k32 : fixed f271 64 32=18438656993638 :=
  step p271k24 (by decide +kernel : part f271 64 24 8=7978222554149)

private theorem p271k40 : fixed f271 64 40=29030690168898 :=
  step p271k32 (by decide +kernel : part f271 64 32 8=10592033175260)

private theorem p271k48 : fixed f271 64 48=36855531682392 :=
  step p271k40 (by decide +kernel : part f271 64 40 8=7824841513494)

private theorem p271k54 : fixed f271 64 54=49021227679211 :=
  step p271k48 (by decide +kernel : part f271 64 48 6=12165695996819)

theorem n271 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 54=49021227679211 := f271_eq ▸ p271k54

private def f272 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (586669) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f272_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f272 := by decide +kernel

private theorem p272k8 : fixed f272 64 8=352669418103 :=
  step (rfl : fixed f272 64 0=0) (by decide +kernel : part f272 64 0 8=352669418103)

private theorem p272k16 : fixed f272 64 16=3570892567019 :=
  step p272k8 (by decide +kernel : part f272 64 8 8=3218223148916)

private theorem p272k24 : fixed f272 64 24=9627082680137 :=
  step p272k16 (by decide +kernel : part f272 64 16 8=6056190113118)

private theorem p272k32 : fixed f272 64 32=15866227286141 :=
  step p272k24 (by decide +kernel : part f272 64 24 8=6239144606004)

private theorem p272k40 : fixed f272 64 40=22442006983926 :=
  step p272k32 (by decide +kernel : part f272 64 32 8=6575779697785)

private theorem p272k48 : fixed f272 64 48=32004846825824 :=
  step p272k40 (by decide +kernel : part f272 64 40 8=9562839841898)

private theorem p272k54 : fixed f272 64 54=48011051465089 :=
  step p272k48 (by decide +kernel : part f272 64 48 6=16006204639265)

theorem n272 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 54=48011051465089 := f272_eq ▸ p272k54

private def f278 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f278_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ : Slab).box) 0=f278 := by decide +kernel

private theorem p278k8 : fixed f278 64 8=362709529318 :=
  step (rfl : fixed f278 64 0=0) (by decide +kernel : part f278 64 0 8=362709529318)

private theorem p278k16 : fixed f278 64 16=3950285533969 :=
  step p278k8 (by decide +kernel : part f278 64 8 8=3587576004651)

private theorem p278k24 : fixed f278 64 24=11387738647328 :=
  step p278k16 (by decide +kernel : part f278 64 16 8=7437453113359)

private theorem p278k32 : fixed f278 64 32=19167895196361 :=
  step p278k24 (by decide +kernel : part f278 64 24 8=7780156549033)

private theorem p278k40 : fixed f278 64 40=25888495492788 :=
  step p278k32 (by decide +kernel : part f278 64 32 8=6720600296427)

private theorem p278k48 : fixed f278 64 48=34636024220923 :=
  step p278k40 (by decide +kernel : part f278 64 40 8=8747528728135)

private theorem p278k54 : fixed f278 64 54=53751438937481 :=
  step p278k48 (by decide +kernel : part f278 64 48 6=19115414716558)

theorem n278 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ : Slab).box) 0) 64 54=53751438937481 := f278_eq ▸ p278k54

private def f282 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f282_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f282 := by decide +kernel

private theorem p282k8 : fixed f282 128 8=397191790791 :=
  step (rfl : fixed f282 128 0=0) (by decide +kernel : part f282 128 0 8=397191790791)

private theorem p282k16 : fixed f282 128 16=5739110997714 :=
  step p282k8 (by decide +kernel : part f282 128 8 8=5341919206923)

private theorem p282k24 : fixed f282 128 24=24644208103775 :=
  step p282k16 (by decide +kernel : part f282 128 16 8=18905097106061)

private theorem p282k32 : fixed f282 128 32=62848726027591 :=
  step p282k24 (by decide +kernel : part f282 128 24 8=38204517923816)

private theorem p282k40 : fixed f282 128 40=119644665906357 :=
  step p282k32 (by decide +kernel : part f282 128 32 8=56795939878766)

private theorem p282k48 : fixed f282 128 48=190126305295063 :=
  step p282k40 (by decide +kernel : part f282 128 40 8=70481639388706)

private theorem p282k56 : fixed f282 128 56=269767393175531 :=
  step p282k48 (by decide +kernel : part f282 128 48 8=79641087880468)

private theorem p282k64 : fixed f282 128 64=358026963672698 :=
  step p282k56 (by decide +kernel : part f282 128 56 8=88259570497167)

private theorem p282k72 : fixed f282 128 72=460925742513508 :=
  step p282k64 (by decide +kernel : part f282 128 64 8=102898778840810)

private theorem p282k80 : fixed f282 128 80=586973782629844 :=
  step p282k72 (by decide +kernel : part f282 128 72 8=126048040116336)

private theorem p282k88 : fixed f282 128 88=680015522191660 :=
  step p282k80 (by decide +kernel : part f282 128 80 8=93041739561816)

private theorem p282k96 : fixed f282 128 96=767101065223886 :=
  step p282k88 (by decide +kernel : part f282 128 88 8=87085543032226)

private theorem p282k104 : fixed f282 128 104=908735972658585 :=
  step p282k96 (by decide +kernel : part f282 128 96 8=141634907434699)

private theorem p282k107 : fixed f282 128 107=993745674983998 :=
  step p282k104 (by decide +kernel : part f282 128 104 3=85009702325413)

theorem n282 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=993745674983998 := f282_eq ▸ p282k107

end Borcea.HighDrift.Light.Ninety299
