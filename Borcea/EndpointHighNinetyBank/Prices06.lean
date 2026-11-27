import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f182 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (4220991) 80000), (Rat.mk' (100861) 1600), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f182_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f182 := by decide +kernel

private theorem p182k8 : fixed f182 64 8=351704362571 :=
  step (rfl : fixed f182 64 0=0) (by decide +kernel : part f182 64 0 8=351704362571)

private theorem p182k16 : fixed f182 64 16=3547092896288 :=
  step p182k8 (by decide +kernel : part f182 64 8 8=3195388533717)

private theorem p182k24 : fixed f182 64 24=9630101266369 :=
  step p182k16 (by decide +kernel : part f182 64 16 8=6083008370081)

private theorem p182k32 : fixed f182 64 32=16353380090356 :=
  step p182k24 (by decide +kernel : part f182 64 24 8=6723278823987)

private theorem p182k40 : fixed f182 64 40=24952542318456 :=
  step p182k32 (by decide +kernel : part f182 64 32 8=8599162228100)

private theorem p182k48 : fixed f182 64 48=31073744885794 :=
  step p182k40 (by decide +kernel : part f182 64 40 8=6121202567338)

private theorem p182k55 : fixed f182 64 55=44252490700816 :=
  step p182k48 (by decide +kernel : part f182 64 48 7=13178745815022)

theorem n182 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 55=44252490700816 := f182_eq ▸ p182k55

private def f183 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (2678741) 51200), (Rat.mk' (42229) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f183_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f183 := by decide +kernel

private theorem p183k8 : fixed f183 128 8=394092127433 :=
  step (rfl : fixed f183 128 0=0) (by decide +kernel : part f183 128 0 8=394092127433)

private theorem p183k16 : fixed f183 128 16=5550546058545 :=
  step p183k8 (by decide +kernel : part f183 128 8 8=5156453931112)

private theorem p183k24 : fixed f183 128 24=22892167577623 :=
  step p183k16 (by decide +kernel : part f183 128 16 8=17341621519078)

private theorem p183k32 : fixed f183 128 32=55489531321386 :=
  step p183k24 (by decide +kernel : part f183 128 24 8=32597363743763)

private theorem p183k40 : fixed f183 128 40=99844543517160 :=
  step p183k32 (by decide +kernel : part f183 128 32 8=44355012195774)

private theorem p183k48 : fixed f183 128 48=149785184155006 :=
  step p183k40 (by decide +kernel : part f183 128 40 8=49940640637846)

private theorem p183k56 : fixed f183 128 56=201018970899394 :=
  step p183k48 (by decide +kernel : part f183 128 48 8=51233786744388)

private theorem p183k64 : fixed f183 128 64=253203484499231 :=
  step p183k56 (by decide +kernel : part f183 128 56 8=52184513599837)

private theorem p183k72 : fixed f183 128 72=310722339245954 :=
  step p183k64 (by decide +kernel : part f183 128 64 8=57518854746723)

private theorem p183k80 : fixed f183 128 80=384295788160521 :=
  step p183k72 (by decide +kernel : part f183 128 72 8=73573448914567)

private theorem p183k88 : fixed f183 128 88=431749095968451 :=
  step p183k80 (by decide +kernel : part f183 128 80 8=47453307807930)

private theorem p183k96 : fixed f183 128 96=475053966771710 :=
  step p183k88 (by decide +kernel : part f183 128 88 8=43304870803259)

private theorem p183k104 : fixed f183 128 104=548989982973127 :=
  step p183k96 (by decide +kernel : part f183 128 96 8=73936016201417)

private theorem p183k110 : fixed f183 128 110=665924901679056 :=
  step p183k104 (by decide +kernel : part f183 128 104 6=116934918705929)

theorem n183 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 110=665924901679056 := f183_eq ▸ p183k110

private def f184 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (18186739) 320000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f184_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f184 := by decide +kernel

private theorem p184k8 : fixed f184 64 8=347567963888 :=
  step (rfl : fixed f184 64 0=0) (by decide +kernel : part f184 64 0 8=347567963888)

private theorem p184k16 : fixed f184 64 16=3388226792540 :=
  step p184k8 (by decide +kernel : part f184 64 8 8=3040658828652)

private theorem p184k24 : fixed f184 64 24=8823101749962 :=
  step p184k16 (by decide +kernel : part f184 64 16 8=5434874957422)

private theorem p184k32 : fixed f184 64 32=14418090151691 :=
  step p184k24 (by decide +kernel : part f184 64 24 8=5594988401729)

private theorem p184k40 : fixed f184 64 40=21291152824359 :=
  step p184k32 (by decide +kernel : part f184 64 32 8=6873062672668)

private theorem p184k48 : fixed f184 64 48=26001375059748 :=
  step p184k40 (by decide +kernel : part f184 64 40 8=4710222235389)

private theorem p184k55 : fixed f184 64 55=36507436042170 :=
  step p184k48 (by decide +kernel : part f184 64 48 7=10506060982422)

theorem n184 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 55=36507436042170 := f184_eq ▸ p184k55

private def f190 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f190_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ : Slab).box) 0=f190 := by decide +kernel

private theorem p190k8 : fixed f190 128 8=397170550126 :=
  step (rfl : fixed f190 128 0=0) (by decide +kernel : part f190 128 0 8=397170550126)

private theorem p190k16 : fixed f190 128 16=5732577281619 :=
  step p190k8 (by decide +kernel : part f190 128 8 8=5335406731493)

private theorem p190k24 : fixed f190 128 24=24502702763603 :=
  step p190k16 (by decide +kernel : part f190 128 16 8=18770125481984)

private theorem p190k32 : fixed f190 128 32=61767642396453 :=
  step p190k24 (by decide +kernel : part f190 128 24 8=37264939632850)

private theorem p190k40 : fixed f190 128 40=115020325564950 :=
  step p190k32 (by decide +kernel : part f190 128 32 8=53252683168497)

private theorem p190k48 : fixed f190 128 48=176418348517907 :=
  step p190k40 (by decide +kernel : part f190 128 40 8=61398022952957)

private theorem p190k56 : fixed f190 128 56=237878291548627 :=
  step p190k48 (by decide +kernel : part f190 128 48 8=61459943030720)

private theorem p190k64 : fixed f190 128 64=294649031238198 :=
  step p190k56 (by decide +kernel : part f190 128 56 8=56770739689571)

private theorem p190k72 : fixed f190 128 72=346089169894842 :=
  step p190k64 (by decide +kernel : part f190 128 64 8=51440138656644)

private theorem p190k80 : fixed f190 128 80=395097967237633 :=
  step p190k72 (by decide +kernel : part f190 128 72 8=49008797342791)

private theorem p190k88 : fixed f190 128 88=448551844214062 :=
  step p190k80 (by decide +kernel : part f190 128 80 8=53453876976429)

private theorem p190k96 : fixed f190 128 96=523025192739712 :=
  step p190k88 (by decide +kernel : part f190 128 88 8=74473348525650)

private theorem p190k104 : fixed f190 128 104=665503899271185 :=
  step p190k96 (by decide +kernel : part f190 128 96 8=142478706531473)

private theorem p190k107 : fixed f190 128 107=752558408182734 :=
  step p190k104 (by decide +kernel : part f190 128 104 3=87054508911549)

theorem n190 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ : Slab).box) 0) 128 107=752558408182734 := f190_eq ▸ p190k107

private def f196 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f196_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f196 := by decide +kernel

private theorem p196k8 : fixed f196 128 8=397191790791 :=
  step (rfl : fixed f196 128 0=0) (by decide +kernel : part f196 128 0 8=397191790791)

private theorem p196k16 : fixed f196 128 16=5739110997714 :=
  step p196k8 (by decide +kernel : part f196 128 8 8=5341919206923)

private theorem p196k24 : fixed f196 128 24=24644208103775 :=
  step p196k16 (by decide +kernel : part f196 128 16 8=18905097106061)

private theorem p196k32 : fixed f196 128 32=62848726027591 :=
  step p196k24 (by decide +kernel : part f196 128 24 8=38204517923816)

private theorem p196k40 : fixed f196 128 40=119644665906357 :=
  step p196k32 (by decide +kernel : part f196 128 32 8=56795939878766)

private theorem p196k48 : fixed f196 128 48=190126305295063 :=
  step p196k40 (by decide +kernel : part f196 128 40 8=70481639388706)

private theorem p196k56 : fixed f196 128 56=269767393175531 :=
  step p196k48 (by decide +kernel : part f196 128 48 8=79641087880468)

private theorem p196k64 : fixed f196 128 64=358026963672698 :=
  step p196k56 (by decide +kernel : part f196 128 56 8=88259570497167)

private theorem p196k72 : fixed f196 128 72=460925742513508 :=
  step p196k64 (by decide +kernel : part f196 128 64 8=102898778840810)

private theorem p196k80 : fixed f196 128 80=586973782629844 :=
  step p196k72 (by decide +kernel : part f196 128 72 8=126048040116336)

private theorem p196k88 : fixed f196 128 88=680015522191660 :=
  step p196k80 (by decide +kernel : part f196 128 80 8=93041739561816)

private theorem p196k96 : fixed f196 128 96=767101065223886 :=
  step p196k88 (by decide +kernel : part f196 128 88 8=87085543032226)

private theorem p196k104 : fixed f196 128 104=908735972658585 :=
  step p196k96 (by decide +kernel : part f196 128 96 8=141634907434699)

private theorem p196k107 : fixed f196 128 107=993745674983998 :=
  step p196k104 (by decide +kernel : part f196 128 104 3=85009702325413)

theorem n196 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=993745674983998 := f196_eq ▸ p196k107

private def f197 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (3) 8), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f197_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f197 := by decide +kernel

private theorem p197k8 : fixed f197 128 8=396284908609 :=
  step (rfl : fixed f197 128 0=0) (by decide +kernel : part f197 128 0 8=396284908609)

private theorem p197k16 : fixed f197 128 16=5682741939756 :=
  step p197k8 (by decide +kernel : part f197 128 8 8=5286457031147)

private theorem p197k24 : fixed f197 128 24=24100833140833 :=
  step p197k16 (by decide +kernel : part f197 128 16 8=18418091201077)

private theorem p197k32 : fixed f197 128 32=60451312361639 :=
  step p197k24 (by decide +kernel : part f197 128 24 8=36350479220806)

private theorem p197k40 : fixed f197 128 40=112802373394422 :=
  step p197k32 (by decide +kernel : part f197 128 32 8=52351061032783)

private theorem p197k48 : fixed f197 128 48=175225794706363 :=
  step p197k40 (by decide +kernel : part f197 128 40 8=62423421311941)

private theorem p197k56 : fixed f197 128 56=242442591011535 :=
  step p197k48 (by decide +kernel : part f197 128 48 8=67216796305172)

private theorem p197k64 : fixed f197 128 64=312834558652726 :=
  step p197k56 (by decide +kernel : part f197 128 56 8=70391967641191)

private theorem p197k72 : fixed f197 128 72=389884649585141 :=
  step p197k64 (by decide +kernel : part f197 128 64 8=77050090932415)

private theorem p197k80 : fixed f197 128 80=484893205929125 :=
  step p197k72 (by decide +kernel : part f197 128 72 8=95008556343984)

private theorem p197k88 : fixed f197 128 88=576547090307772 :=
  step p197k80 (by decide +kernel : part f197 128 80 8=91653884378647)

private theorem p197k96 : fixed f197 128 96=663632633339998 :=
  step p197k88 (by decide +kernel : part f197 128 88 8=87085543032226)

private theorem p197k104 : fixed f197 128 104=805267540774697 :=
  step p197k96 (by decide +kernel : part f197 128 96 8=141634907434699)

private theorem p197k107 : fixed f197 128 107=890277243100110 :=
  step p197k104 (by decide +kernel : part f197 128 104 3=85009702325413)

theorem n197 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=890277243100110 := f197_eq ▸ p197k107

private def f198 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (436449) 10000), (Rat.mk' (77841) 1600), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f198_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f198 := by decide +kernel

private theorem p198k8 : fixed f198 128 8=396641759841 :=
  step (rfl : fixed f198 128 0=0) (by decide +kernel : part f198 128 0 8=396641759841)

private theorem p198k16 : fixed f198 128 16=5705336341035 :=
  step p198k8 (by decide +kernel : part f198 128 8 8=5308694581194)

private theorem p198k24 : fixed f198 128 24=24324580878415 :=
  step p198k16 (by decide +kernel : part f198 128 16 8=18619244537380)

private theorem p198k32 : fixed f198 128 32=61473195494322 :=
  step p198k24 (by decide +kernel : part f198 128 24 8=37148614615907)

private theorem p198k40 : fixed f198 128 40=115841381692048 :=
  step p198k32 (by decide +kernel : part f198 128 32 8=54368186197726)

private theorem p198k48 : fixed f198 128 48=182156201517010 :=
  step p198k40 (by decide +kernel : part f198 128 40 8=66314819824962)

private theorem p198k56 : fixed f198 128 56=255808938473462 :=
  step p198k48 (by decide +kernel : part f198 128 48 8=73652736956452)

private theorem p198k64 : fixed f198 128 64=336200334567344 :=
  step p198k56 (by decide +kernel : part f198 128 56 8=80391396093882)

private theorem p198k72 : fixed f198 128 72=429111067593658 :=
  step p198k64 (by decide +kernel : part f198 128 64 8=92910733026314)

private theorem p198k80 : fixed f198 128 80=548453871338581 :=
  step p198k72 (by decide +kernel : part f198 128 72 8=119342803744923)

private theorem p198k88 : fixed f198 128 88=629575722117870 :=
  step p198k80 (by decide +kernel : part f198 128 80 8=81121850779289)

private theorem p198k96 : fixed f198 128 96=704120192945526 :=
  step p198k88 (by decide +kernel : part f198 128 88 8=74544470827656)

private theorem p198k104 : fixed f198 128 104=826381189305698 :=
  step p198k96 (by decide +kernel : part f198 128 96 8=122260996360172)

private theorem p198k107 : fixed f198 128 107=900636940749516 :=
  step p198k104 (by decide +kernel : part f198 128 104 3=74255751443818)

theorem n198 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=900636940749516 := f198_eq ▸ p198k107

private def f199 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f199_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f199 := by decide +kernel

private theorem p199k8 : fixed f199 128 8=396695404305 :=
  step (rfl : fixed f199 128 0=0) (by decide +kernel : part f199 128 0 8=396695404305)

private theorem p199k16 : fixed f199 128 16=5708615202082 :=
  step p199k8 (by decide +kernel : part f199 128 8 8=5311919797777)

private theorem p199k24 : fixed f199 128 24=24355324105243 :=
  step p199k16 (by decide +kernel : part f199 128 16 8=18646708903161)

private theorem p199k32 : fixed f199 128 32=61605128755223 :=
  step p199k24 (by decide +kernel : part f199 128 24 8=37249804649980)

private theorem p199k40 : fixed f199 128 40=116206075646195 :=
  step p199k32 (by decide +kernel : part f199 128 32 8=54600946890972)

private theorem p199k48 : fixed f199 128 48=182921415113357 :=
  step p199k40 (by decide +kernel : part f199 128 40 8=66715339467162)

private theorem p199k56 : fixed f199 128 56=257155008066661 :=
  step p199k48 (by decide +kernel : part f199 128 48 8=74233592953304)

private theorem p199k64 : fixed f199 128 64=338322270216932 :=
  step p199k56 (by decide +kernel : part f199 128 56 8=81167262150271)

private theorem p199k72 : fixed f199 128 72=432269782260939 :=
  step p199k64 (by decide +kernel : part f199 128 64 8=93947512044007)

private theorem p199k80 : fixed f199 128 80=553292069043841 :=
  step p199k72 (by decide +kernel : part f199 128 72 8=121022286782902)

private theorem p199k88 : fixed f199 128 88=636558833310061 :=
  step p199k80 (by decide +kernel : part f199 128 80 8=83266764266220)

private theorem p199k96 : fixed f199 128 96=713981113808767 :=
  step p199k88 (by decide +kernel : part f199 128 88 8=77422280498706)

private theorem p199k104 : fixed f199 128 104=840889995893634 :=
  step p199k96 (by decide +kernel : part f199 128 96 8=126908882084867)

private theorem p199k107 : fixed f199 128 107=917843251769212 :=
  step p199k104 (by decide +kernel : part f199 128 104 3=76953255875578)

theorem n199 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=917843251769212 := f199_eq ▸ p199k107

private def f200 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f200_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f200 := by decide +kernel

private theorem p200k8 : fixed f200 128 8=396144540233 :=
  step (rfl : fixed f200 128 0=0) (by decide +kernel : part f200 128 0 8=396144540233)

private theorem p200k16 : fixed f200 128 16=5674831243885 :=
  step p200k8 (by decide +kernel : part f200 128 8 8=5278686703652)

private theorem p200k24 : fixed f200 128 24=24038010829194 :=
  step p200k16 (by decide +kernel : part f200 128 16 8=18363179585309)

private theorem p200k32 : fixed f200 128 32=60252715957780 :=
  step p200k24 (by decide +kernel : part f200 128 24 8=36214705128586)

private theorem p200k40 : fixed f200 128 40=112506685017027 :=
  step p200k32 (by decide +kernel : part f200 128 32 8=52253969059247)

private theorem p200k48 : fixed f200 128 48=175255530111285 :=
  step p200k40 (by decide +kernel : part f200 128 40 8=62748845094258)

private theorem p200k56 : fixed f200 128 56=243875589778910 :=
  step p200k48 (by decide +kernel : part f200 128 48 8=68620059667625)

private theorem p200k64 : fixed f200 128 64=317765450880340 :=
  step p200k56 (by decide +kernel : part f200 128 56 8=73889861101430)

private theorem p200k72 : fixed f200 128 72=402365028589095 :=
  step p200k64 (by decide +kernel : part f200 128 64 8=84599577708755)

private theorem p200k80 : fixed f200 128 80=510834326492102 :=
  step p200k72 (by decide +kernel : part f200 128 72 8=108469297903007)

private theorem p200k88 : fixed f200 128 88=583412562885630 :=
  step p200k80 (by decide +kernel : part f200 128 80 8=72578236393528)

private theorem p200k96 : fixed f200 128 96=649678271103689 :=
  step p200k88 (by decide +kernel : part f200 128 88 8=66265708218059)

private theorem p200k104 : fixed f200 128 104=759217509575161 :=
  step p200k96 (by decide +kernel : part f200 128 96 8=109539238471472)

private theorem p200k107 : fixed f200 128 107=826429921793479 :=
  step p200k104 (by decide +kernel : part f200 128 104 3=67212412218318)

theorem n200 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=826429921793479 := f200_eq ▸ p200k107

private def f202 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f202_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f202 := by decide +kernel

private theorem p202k8 : fixed f202 128 8=395388145541 :=
  step (rfl : fixed f202 128 0=0) (by decide +kernel : part f202 128 0 8=395388145541)

private theorem p202k16 : fixed f202 128 16=5627481046778 :=
  step p202k8 (by decide +kernel : part f202 128 8 8=5232092901237)

private theorem p202k24 : fixed f202 128 24=23575492711975 :=
  step p202k16 (by decide +kernel : part f202 128 16 8=17948011665197)

private theorem p202k32 : fixed f202 128 32=58177564952348 :=
  step p202k24 (by decide +kernel : part f202 128 24 8=34602072240373)

private theorem p202k40 : fixed f202 128 40=106467922436282 :=
  step p202k32 (by decide +kernel : part f202 128 32 8=48290357483934)

private theorem p202k48 : fixed f202 128 48=161817016067668 :=
  step p202k40 (by decide +kernel : part f202 128 40 8=55349093631386)

private theorem p202k56 : fixed f202 128 56=218639081484070 :=
  step p202k48 (by decide +kernel : part f202 128 48 8=56822065416402)

private theorem p202k64 : fixed f202 128 64=274903814221547 :=
  step p202k56 (by decide +kernel : part f202 128 56 8=56264732737477)

private theorem p202k72 : fixed f202 128 72=332646337674026 :=
  step p202k64 (by decide +kernel : part f202 128 64 8=57742523452479)

private theorem p202k80 : fixed f202 128 80=398830846779493 :=
  step p202k72 (by decide +kernel : part f202 128 72 8=66184509105467)

private theorem p202k88 : fixed f202 128 88=478607479551913 :=
  step p202k80 (by decide +kernel : part f202 128 80 8=79776632772420)

private theorem p202k96 : fixed f202 128 96=567825513962668 :=
  step p202k88 (by decide +kernel : part f202 128 88 8=89218034410755)

private theorem p202k104 : fixed f202 128 104=712952709374041 :=
  step p202k96 (by decide +kernel : part f202 128 96 8=145127195411373)

private theorem p202k107 : fixed f202 128 107=800007218285590 :=
  step p202k104 (by decide +kernel : part f202 128 104 3=87054508911549)

theorem n202 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=800007218285590 := f202_eq ▸ p202k107

private def f203 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f203_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f203 := by decide +kernel

private theorem p203k8 : fixed f203 64 8=352452490465 :=
  step (rfl : fixed f203 64 0=0) (by decide +kernel : part f203 64 0 8=352452490465)

private theorem p203k16 : fixed f203 64 16=3562534587018 :=
  step p203k8 (by decide +kernel : part f203 64 8 8=3210082096553)

private theorem p203k24 : fixed f203 64 24=9582962597886 :=
  step p203k16 (by decide +kernel : part f203 64 16 8=6020428010868)

private theorem p203k32 : fixed f203 64 32=15757533745192 :=
  step p203k24 (by decide +kernel : part f203 64 24 8=6174571147306)

private theorem p203k40 : fixed f203 64 40=22234682024110 :=
  step p203k32 (by decide +kernel : part f203 64 32 8=6477148278918)

private theorem p203k48 : fixed f203 64 48=31354379365344 :=
  step p203k40 (by decide +kernel : part f203 64 40 8=9119697341234)

private theorem p203k54 : fixed f203 64 54=46452782821802 :=
  step p203k48 (by decide +kernel : part f203 64 48 6=15098403456458)

theorem n203 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 64 54=46452782821802 := f203_eq ▸ p203k54

private def f207 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f207_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ : Slab).box) 0=f207 := by decide +kernel

private theorem p207k8 : fixed f207 32 8=249489659697 :=
  step (rfl : fixed f207 32 0=0) (by decide +kernel : part f207 32 0 8=249489659697)

private theorem p207k16 : fixed f207 32 16=1159612724165 :=
  step p207k8 (by decide +kernel : part f207 32 8 8=910123064468)

private theorem p207k24 : fixed f207 32 24=2057331398781 :=
  step p207k16 (by decide +kernel : part f207 32 16 8=897718674616)

private theorem p207k27 : fixed f207 32 27=3368845643489 :=
  step p207k24 (by decide +kernel : part f207 32 24 3=1311514244708)

theorem n207 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,2,4⟩ : Slab).box) 0) 32 27=3368845643489 := f207_eq ▸ p207k27

private def f209 : Frame := ⟨(Rat.mk' (161) 400), (Rat.mk' (57847829) 1280000), (Rat.mk' (2099601) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f209_eq : frame ((⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f209 := by decide +kernel

private theorem p209k8 : fixed f209 128 8=396192458751 :=
  step (rfl : fixed f209 128 0=0) (by decide +kernel : part f209 128 0 8=396192458751)

private theorem p209k16 : fixed f209 128 16=5677699742527 :=
  step p209k8 (by decide +kernel : part f209 128 8 8=5281507283776)

private theorem p209k24 : fixed f209 128 24=24064668928945 :=
  step p209k16 (by decide +kernel : part f209 128 16 8=18386969186418)

private theorem p209k32 : fixed f209 128 32=60366098907455 :=
  step p209k24 (by decide +kernel : part f209 128 24 8=36301429978510)

private theorem p209k40 : fixed f209 128 40=112816839088561 :=
  step p209k32 (by decide +kernel : part f209 128 32 8=52450740181106)

private theorem p209k48 : fixed f209 128 48=175899885585863 :=
  step p209k40 (by decide +kernel : part f209 128 40 8=63083046497302)

private theorem p209k56 : fixed f209 128 56=244997767078992 :=
  step p209k48 (by decide +kernel : part f209 128 48 8=69097881493129)

private theorem p209k64 : fixed f209 128 64=319519462279952 :=
  step p209k56 (by decide +kernel : part f209 128 56 8=74521695200960)

private theorem p209k72 : fixed f209 128 72=404958888601033 :=
  step p209k64 (by decide +kernel : part f209 128 64 8=85439426321081)

private theorem p209k80 : fixed f209 128 80=514822479499741 :=
  step p209k72 (by decide +kernel : part f209 128 72 8=109863590898708)

private theorem p209k88 : fixed f209 128 88=589222024846479 :=
  step p209k80 (by decide +kernel : part f209 128 80 8=74399545346738)

private theorem p209k96 : fixed f209 128 96=657956884148323 :=
  step p209k88 (by decide +kernel : part f209 128 88 8=68734859301844)

private theorem p209k104 : fixed f209 128 104=771522386924532 :=
  step p209k96 (by decide +kernel : part f209 128 96 8=113565502776209)

private theorem p209k108 : fixed f209 128 108=870100112432276 :=
  step p209k104 (by decide +kernel : part f209 128 104 4=98577725507744)

theorem n209 : fixed (frame ((⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 128 108=870100112432276 := f209_eq ▸ p209k108

private def f210 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (240261749) 5120000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f210_eq : frame ((⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f210 := by decide +kernel

private theorem p210k8 : fixed f210 64 8=357757669790 :=
  step (rfl : fixed f210 64 0=0) (by decide +kernel : part f210 64 0 8=357757669790)

private theorem p210k16 : fixed f210 64 16=3791247413578 :=
  step p210k8 (by decide +kernel : part f210 64 8 8=3433489743788)

private theorem p210k24 : fixed f210 64 24=10951548777374 :=
  step p210k16 (by decide +kernel : part f210 64 16 8=7160301363796)

private theorem p210k32 : fixed f210 64 32=19718862655974 :=
  step p210k24 (by decide +kernel : part f210 64 24 8=8767313878600)

private theorem p210k40 : fixed f210 64 40=31625351250735 :=
  step p210k32 (by decide +kernel : part f210 64 32 8=11906488594761)

private theorem p210k48 : fixed f210 64 48=40774661280560 :=
  step p210k40 (by decide +kernel : part f210 64 40 8=9149310029825)

private theorem p210k54 : fixed f210 64 54=54888405186024 :=
  step p210k48 (by decide +kernel : part f210 64 48 6=14113743905464)

theorem n210 : fixed (frame ((⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 64 54=54888405186024 := f210_eq ▸ p210k54

private def f211 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f211_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f211 := by decide +kernel

private theorem p211k8 : fixed f211 64 8=355599152142 :=
  step (rfl : fixed f211 64 0=0) (by decide +kernel : part f211 64 0 8=355599152142)

private theorem p211k16 : fixed f211 64 16=3702676048203 :=
  step p211k8 (by decide +kernel : part f211 64 8 8=3347076896061)

private theorem p211k24 : fixed f211 64 24=10460434439489 :=
  step p211k16 (by decide +kernel : part f211 64 16 8=6757758391286)

private theorem p211k32 : fixed f211 64 32=18438656993638 :=
  step p211k24 (by decide +kernel : part f211 64 24 8=7978222554149)

private theorem p211k40 : fixed f211 64 40=29030690168898 :=
  step p211k32 (by decide +kernel : part f211 64 32 8=10592033175260)

private theorem p211k48 : fixed f211 64 48=36855531682392 :=
  step p211k40 (by decide +kernel : part f211 64 40 8=7824841513494)

private theorem p211k54 : fixed f211 64 54=49021227679211 :=
  step p211k48 (by decide +kernel : part f211 64 48 6=12165695996819)

theorem n211 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 54=49021227679211 := f211_eq ▸ p211k54

private def f212 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (586669) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f212_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f212 := by decide +kernel

private theorem p212k8 : fixed f212 128 8=394249900817 :=
  step (rfl : fixed f212 128 0=0) (by decide +kernel : part f212 128 0 8=394249900817)

private theorem p212k16 : fixed f212 128 16=5558633273929 :=
  step p212k8 (by decide +kernel : part f212 128 8 8=5164383373112)

private theorem p212k24 : fixed f212 128 24=22942927445223 :=
  step p212k16 (by decide +kernel : part f212 128 16 8=17384294171294)

private theorem p212k32 : fixed f212 128 32=55564113563637 :=
  step p212k24 (by decide +kernel : part f212 128 24 8=32621186118414)

private theorem p212k40 : fixed f212 128 40=99589333803946 :=
  step p212k32 (by decide +kernel : part f212 128 32 8=44025220240309)

private theorem p212k48 : fixed f212 128 48=148184989219494 :=
  step p212k40 (by decide +kernel : part f212 128 40 8=48595655415548)

private theorem p212k56 : fixed f212 128 56=196175530207268 :=
  step p212k48 (by decide +kernel : part f212 128 48 8=47990540987774)

private theorem p212k64 : fixed f212 128 64=242003111504863 :=
  step p212k56 (by decide +kernel : part f212 128 56 8=45827581297595)

private theorem p212k72 : fixed f212 128 72=287675316551121 :=
  step p212k64 (by decide +kernel : part f212 128 64 8=45672205046258)

private theorem p212k80 : fixed f212 128 80=339131524457541 :=
  step p212k72 (by decide +kernel : part f212 128 72 8=51456207906420)

private theorem p212k88 : fixed f212 128 88=401463253771482 :=
  step p212k80 (by decide +kernel : part f212 128 80 8=62331729313941)

private theorem p212k96 : fixed f212 128 96=471962433276167 :=
  step p212k88 (by decide +kernel : part f212 128 88 8=70499179504685)

private theorem p212k104 : fixed f212 128 104=588458683079654 :=
  step p212k96 (by decide +kernel : part f212 128 96 8=116496249803487)

private theorem p212k108 : fixed f212 128 108=689501672351646 :=
  step p212k104 (by decide +kernel : part f212 128 104 4=101042989271992)

theorem n212 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 128 108=689501672351646 := f212_eq ▸ p212k108

end Borcea.HighDrift.Light.Ninety299
