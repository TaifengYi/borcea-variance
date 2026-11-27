import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f283 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (3) 8), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f283_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f283 := by decide +kernel

private theorem p283k8 : fixed f283 128 8=396284908609 :=
  step (rfl : fixed f283 128 0=0) (by decide +kernel : part f283 128 0 8=396284908609)

private theorem p283k16 : fixed f283 128 16=5682741939756 :=
  step p283k8 (by decide +kernel : part f283 128 8 8=5286457031147)

private theorem p283k24 : fixed f283 128 24=24100833140833 :=
  step p283k16 (by decide +kernel : part f283 128 16 8=18418091201077)

private theorem p283k32 : fixed f283 128 32=60451312361639 :=
  step p283k24 (by decide +kernel : part f283 128 24 8=36350479220806)

private theorem p283k40 : fixed f283 128 40=112802373394422 :=
  step p283k32 (by decide +kernel : part f283 128 32 8=52351061032783)

private theorem p283k48 : fixed f283 128 48=175225794706363 :=
  step p283k40 (by decide +kernel : part f283 128 40 8=62423421311941)

private theorem p283k56 : fixed f283 128 56=242442591011535 :=
  step p283k48 (by decide +kernel : part f283 128 48 8=67216796305172)

private theorem p283k64 : fixed f283 128 64=312834558652726 :=
  step p283k56 (by decide +kernel : part f283 128 56 8=70391967641191)

private theorem p283k72 : fixed f283 128 72=389884649585141 :=
  step p283k64 (by decide +kernel : part f283 128 64 8=77050090932415)

private theorem p283k80 : fixed f283 128 80=484893205929125 :=
  step p283k72 (by decide +kernel : part f283 128 72 8=95008556343984)

private theorem p283k88 : fixed f283 128 88=576547090307772 :=
  step p283k80 (by decide +kernel : part f283 128 80 8=91653884378647)

private theorem p283k96 : fixed f283 128 96=663632633339998 :=
  step p283k88 (by decide +kernel : part f283 128 88 8=87085543032226)

private theorem p283k104 : fixed f283 128 104=805267540774697 :=
  step p283k96 (by decide +kernel : part f283 128 96 8=141634907434699)

private theorem p283k107 : fixed f283 128 107=890277243100110 :=
  step p283k104 (by decide +kernel : part f283 128 104 3=85009702325413)

theorem n283 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=890277243100110 := f283_eq ▸ p283k107

private def f284 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (436449) 10000), (Rat.mk' (77841) 1600), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f284_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f284 := by decide +kernel

private theorem p284k8 : fixed f284 128 8=396641759841 :=
  step (rfl : fixed f284 128 0=0) (by decide +kernel : part f284 128 0 8=396641759841)

private theorem p284k16 : fixed f284 128 16=5705336341035 :=
  step p284k8 (by decide +kernel : part f284 128 8 8=5308694581194)

private theorem p284k24 : fixed f284 128 24=24324580878415 :=
  step p284k16 (by decide +kernel : part f284 128 16 8=18619244537380)

private theorem p284k32 : fixed f284 128 32=61473195494322 :=
  step p284k24 (by decide +kernel : part f284 128 24 8=37148614615907)

private theorem p284k40 : fixed f284 128 40=115841381692048 :=
  step p284k32 (by decide +kernel : part f284 128 32 8=54368186197726)

private theorem p284k48 : fixed f284 128 48=182156201517010 :=
  step p284k40 (by decide +kernel : part f284 128 40 8=66314819824962)

private theorem p284k56 : fixed f284 128 56=255808938473462 :=
  step p284k48 (by decide +kernel : part f284 128 48 8=73652736956452)

private theorem p284k64 : fixed f284 128 64=336200334567344 :=
  step p284k56 (by decide +kernel : part f284 128 56 8=80391396093882)

private theorem p284k72 : fixed f284 128 72=429111067593658 :=
  step p284k64 (by decide +kernel : part f284 128 64 8=92910733026314)

private theorem p284k80 : fixed f284 128 80=548453871338581 :=
  step p284k72 (by decide +kernel : part f284 128 72 8=119342803744923)

private theorem p284k88 : fixed f284 128 88=629575722117870 :=
  step p284k80 (by decide +kernel : part f284 128 80 8=81121850779289)

private theorem p284k96 : fixed f284 128 96=704120192945526 :=
  step p284k88 (by decide +kernel : part f284 128 88 8=74544470827656)

private theorem p284k104 : fixed f284 128 104=826381189305698 :=
  step p284k96 (by decide +kernel : part f284 128 96 8=122260996360172)

private theorem p284k107 : fixed f284 128 107=900636940749516 :=
  step p284k104 (by decide +kernel : part f284 128 104 3=74255751443818)

theorem n284 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=900636940749516 := f284_eq ▸ p284k107

private def f286 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (243399) 5000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f286_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f286 := by decide +kernel

private theorem p286k8 : fixed f286 128 8=396695404305 :=
  step (rfl : fixed f286 128 0=0) (by decide +kernel : part f286 128 0 8=396695404305)

private theorem p286k16 : fixed f286 128 16=5708615202082 :=
  step p286k8 (by decide +kernel : part f286 128 8 8=5311919797777)

private theorem p286k24 : fixed f286 128 24=24355324105243 :=
  step p286k16 (by decide +kernel : part f286 128 16 8=18646708903161)

private theorem p286k32 : fixed f286 128 32=61605128755223 :=
  step p286k24 (by decide +kernel : part f286 128 24 8=37249804649980)

private theorem p286k40 : fixed f286 128 40=116206075646195 :=
  step p286k32 (by decide +kernel : part f286 128 32 8=54600946890972)

private theorem p286k48 : fixed f286 128 48=182921415113357 :=
  step p286k40 (by decide +kernel : part f286 128 40 8=66715339467162)

private theorem p286k56 : fixed f286 128 56=257155008066661 :=
  step p286k48 (by decide +kernel : part f286 128 48 8=74233592953304)

private theorem p286k64 : fixed f286 128 64=338322270216932 :=
  step p286k56 (by decide +kernel : part f286 128 56 8=81167262150271)

private theorem p286k72 : fixed f286 128 72=432269782260939 :=
  step p286k64 (by decide +kernel : part f286 128 64 8=93947512044007)

private theorem p286k80 : fixed f286 128 80=553292069043841 :=
  step p286k72 (by decide +kernel : part f286 128 72 8=121022286782902)

private theorem p286k88 : fixed f286 128 88=636558833310061 :=
  step p286k80 (by decide +kernel : part f286 128 80 8=83266764266220)

private theorem p286k96 : fixed f286 128 96=713981113808767 :=
  step p286k88 (by decide +kernel : part f286 128 88 8=77422280498706)

private theorem p286k104 : fixed f286 128 104=840889995893634 :=
  step p286k96 (by decide +kernel : part f286 128 96 8=126908882084867)

private theorem p286k107 : fixed f286 128 107=917843251769212 :=
  step p286k104 (by decide +kernel : part f286 128 104 3=76953255875578)

theorem n286 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=917843251769212 := f286_eq ▸ p286k107

private def f287 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (1161849) 25600), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f287_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f287 := by decide +kernel

private theorem p287k8 : fixed f287 64 8=359330123406 :=
  step (rfl : fixed f287 64 0=0) (by decide +kernel : part f287 64 0 8=359330123406)

private theorem p287k16 : fixed f287 64 16=3857156127314 :=
  step p287k8 (by decide +kernel : part f287 64 8 8=3497826003908)

private theorem p287k24 : fixed f287 64 24=11324574796864 :=
  step p287k16 (by decide +kernel : part f287 64 16 8=7467418669550)

private theorem p287k32 : fixed f287 64 32=20707142660066 :=
  step p287k24 (by decide +kernel : part f287 64 24 8=9382567863202)

private theorem p287k40 : fixed f287 64 40=33609077373704 :=
  step p287k32 (by decide +kernel : part f287 64 32 8=12901934713638)

private theorem p287k48 : fixed f287 64 48=43503423394250 :=
  step p287k40 (by decide +kernel : part f287 64 40 8=9894346020546)

private theorem p287k54 : fixed f287 64 54=58534184679323 :=
  step p287k48 (by decide +kernel : part f287 64 48 6=15030761285073)

theorem n287 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 64 54=58534184679323 := f287_eq ▸ p287k54

private def f288 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f288_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f288 := by decide +kernel

private theorem p288k8 : fixed f288 128 8=395388145541 :=
  step (rfl : fixed f288 128 0=0) (by decide +kernel : part f288 128 0 8=395388145541)

private theorem p288k16 : fixed f288 128 16=5627481046778 :=
  step p288k8 (by decide +kernel : part f288 128 8 8=5232092901237)

private theorem p288k24 : fixed f288 128 24=23575492711975 :=
  step p288k16 (by decide +kernel : part f288 128 16 8=17948011665197)

private theorem p288k32 : fixed f288 128 32=58177564952348 :=
  step p288k24 (by decide +kernel : part f288 128 24 8=34602072240373)

private theorem p288k40 : fixed f288 128 40=106467922436282 :=
  step p288k32 (by decide +kernel : part f288 128 32 8=48290357483934)

private theorem p288k48 : fixed f288 128 48=161817016067668 :=
  step p288k40 (by decide +kernel : part f288 128 40 8=55349093631386)

private theorem p288k56 : fixed f288 128 56=218639081484070 :=
  step p288k48 (by decide +kernel : part f288 128 48 8=56822065416402)

private theorem p288k64 : fixed f288 128 64=274903814221547 :=
  step p288k56 (by decide +kernel : part f288 128 56 8=56264732737477)

private theorem p288k72 : fixed f288 128 72=332646337674026 :=
  step p288k64 (by decide +kernel : part f288 128 64 8=57742523452479)

private theorem p288k80 : fixed f288 128 80=398830846779493 :=
  step p288k72 (by decide +kernel : part f288 128 72 8=66184509105467)

private theorem p288k88 : fixed f288 128 88=478607479551913 :=
  step p288k80 (by decide +kernel : part f288 128 80 8=79776632772420)

private theorem p288k96 : fixed f288 128 96=567825513962668 :=
  step p288k88 (by decide +kernel : part f288 128 88 8=89218034410755)

private theorem p288k104 : fixed f288 128 104=712952709374041 :=
  step p288k96 (by decide +kernel : part f288 128 96 8=145127195411373)

private theorem p288k107 : fixed f288 128 107=800007218285590 :=
  step p288k104 (by decide +kernel : part f288 128 104 3=87054508911549)

theorem n288 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=800007218285590 := f288_eq ▸ p288k107

private def f290 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f290_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ : Slab).box) 0=f290 := by decide +kernel

private theorem p290k8 : fixed f290 128 8=397170550126 :=
  step (rfl : fixed f290 128 0=0) (by decide +kernel : part f290 128 0 8=397170550126)

private theorem p290k16 : fixed f290 128 16=5732577281619 :=
  step p290k8 (by decide +kernel : part f290 128 8 8=5335406731493)

private theorem p290k24 : fixed f290 128 24=24502702763603 :=
  step p290k16 (by decide +kernel : part f290 128 16 8=18770125481984)

private theorem p290k32 : fixed f290 128 32=61767642396453 :=
  step p290k24 (by decide +kernel : part f290 128 24 8=37264939632850)

private theorem p290k40 : fixed f290 128 40=115020325564950 :=
  step p290k32 (by decide +kernel : part f290 128 32 8=53252683168497)

private theorem p290k48 : fixed f290 128 48=176418348517907 :=
  step p290k40 (by decide +kernel : part f290 128 40 8=61398022952957)

private theorem p290k56 : fixed f290 128 56=237878291548627 :=
  step p290k48 (by decide +kernel : part f290 128 48 8=61459943030720)

private theorem p290k64 : fixed f290 128 64=294649031238198 :=
  step p290k56 (by decide +kernel : part f290 128 56 8=56770739689571)

private theorem p290k72 : fixed f290 128 72=346089169894842 :=
  step p290k64 (by decide +kernel : part f290 128 64 8=51440138656644)

private theorem p290k80 : fixed f290 128 80=395097967237633 :=
  step p290k72 (by decide +kernel : part f290 128 72 8=49008797342791)

private theorem p290k88 : fixed f290 128 88=448551844214062 :=
  step p290k80 (by decide +kernel : part f290 128 80 8=53453876976429)

private theorem p290k96 : fixed f290 128 96=523025192739712 :=
  step p290k88 (by decide +kernel : part f290 128 88 8=74473348525650)

private theorem p290k104 : fixed f290 128 104=665503899271185 :=
  step p290k96 (by decide +kernel : part f290 128 96 8=142478706531473)

private theorem p290k108 : fixed f290 128 108=788452316699739 :=
  step p290k104 (by decide +kernel : part f290 128 104 4=122948417428554)

theorem n290 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ : Slab).box) 0) 128 108=788452316699739 := f290_eq ▸ p290k108

private def f297 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (7) 8)⟩

private theorem f297_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,32,64⟩ : Slab).box) 0=f297 := by decide +kernel

private theorem p297k8 : fixed f297 128 8=397176077449 :=
  step (rfl : fixed f297 128 0=0) (by decide +kernel : part f297 128 0 8=397176077449)

private theorem p297k16 : fixed f297 128 16=5735626712676 :=
  step p297k8 (by decide +kernel : part f297 128 8 8=5338450635227)

private theorem p297k24 : fixed f297 128 24=24572168611268 :=
  step p297k16 (by decide +kernel : part f297 128 16 8=18836541898592)

private theorem p297k32 : fixed f297 128 32=62309754724341 :=
  step p297k24 (by decide +kernel : part f297 128 24 8=37737586113073)

private theorem p297k40 : fixed f297 128 40=117369064686140 :=
  step p297k32 (by decide +kernel : part f297 128 32 8=55059309961799)

private theorem p297k48 : fixed f297 128 48=183434993289611 :=
  step p297k40 (by decide +kernel : part f297 128 40 8=66065928603471)

private theorem p297k56 : fixed f297 128 56=254258523563354 :=
  step p297k48 (by decide +kernel : part f297 128 48 8=70823530273743)

private theorem p297k64 : fixed f297 128 64=327185409000297 :=
  step p297k56 (by decide +kernel : part f297 128 56 8=72926885436943)

private theorem p297k72 : fixed f297 128 72=404918921351625 :=
  step p297k64 (by decide +kernel : part f297 128 64 8=77733512351328)

private theorem p297k80 : fixed f297 128 80=498348613414153 :=
  step p297k72 (by decide +kernel : part f297 128 72 8=93429692062528)

private theorem p297k88 : fixed f297 128 88=589660503001389 :=
  step p297k80 (by decide +kernel : part f297 128 80 8=91311889587236)

private theorem p297k96 : fixed f297 128 96=676746046033615 :=
  step p297k88 (by decide +kernel : part f297 128 88 8=87085543032226)

private theorem p297k104 : fixed f297 128 104=818380953468314 :=
  step p297k96 (by decide +kernel : part f297 128 96 8=141634907434699)

private theorem p297k107 : fixed f297 128 107=903390655793727 :=
  step p297k104 (by decide +kernel : part f297 128 104 3=85009702325413)

theorem n297 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,32,64⟩ : Slab).box) 0) 128 107=903390655793727 := f297_eq ▸ p297k107

private def f298 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (7) 8), (Rat.mk' (1) 1)⟩

private theorem f298_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,32,64⟩ : Slab).box) 0=f298 := by decide +kernel

private theorem p298k8 : fixed f298 128 8=397191790791 :=
  step (rfl : fixed f298 128 0=0) (by decide +kernel : part f298 128 0 8=397191790791)

private theorem p298k16 : fixed f298 128 16=5739110997714 :=
  step p298k8 (by decide +kernel : part f298 128 8 8=5341919206923)

private theorem p298k24 : fixed f298 128 24=24644208103775 :=
  step p298k16 (by decide +kernel : part f298 128 16 8=18905097106061)

private theorem p298k32 : fixed f298 128 32=62848726027591 :=
  step p298k24 (by decide +kernel : part f298 128 24 8=38204517923816)

private theorem p298k40 : fixed f298 128 40=119644665906357 :=
  step p298k32 (by decide +kernel : part f298 128 32 8=56795939878766)

private theorem p298k48 : fixed f298 128 48=190126305295063 :=
  step p298k40 (by decide +kernel : part f298 128 40 8=70481639388706)

private theorem p298k56 : fixed f298 128 56=269767393175531 :=
  step p298k48 (by decide +kernel : part f298 128 48 8=79641087880468)

private theorem p298k64 : fixed f298 128 64=358026963672698 :=
  step p298k56 (by decide +kernel : part f298 128 56 8=88259570497167)

private theorem p298k72 : fixed f298 128 72=460925742513508 :=
  step p298k64 (by decide +kernel : part f298 128 64 8=102898778840810)

private theorem p298k80 : fixed f298 128 80=586973782629844 :=
  step p298k72 (by decide +kernel : part f298 128 72 8=126048040116336)

private theorem p298k88 : fixed f298 128 88=680015522191660 :=
  step p298k80 (by decide +kernel : part f298 128 80 8=93041739561816)

private theorem p298k96 : fixed f298 128 96=767101065223886 :=
  step p298k88 (by decide +kernel : part f298 128 88 8=87085543032226)

private theorem p298k104 : fixed f298 128 104=908735972658585 :=
  step p298k96 (by decide +kernel : part f298 128 96 8=141634907434699)

private theorem p298k107 : fixed f298 128 107=992204548548058 :=
  step p298k104 (by decide +kernel : part f298 128 104 3=83468575889473)

theorem n298 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=992204548548058 := f298_eq ▸ p298k107

private def f299 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (3) 8), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f299_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f299 := by decide +kernel

private theorem p299k8 : fixed f299 128 8=396284908609 :=
  step (rfl : fixed f299 128 0=0) (by decide +kernel : part f299 128 0 8=396284908609)

private theorem p299k16 : fixed f299 128 16=5682741939756 :=
  step p299k8 (by decide +kernel : part f299 128 8 8=5286457031147)

private theorem p299k24 : fixed f299 128 24=24100833140833 :=
  step p299k16 (by decide +kernel : part f299 128 16 8=18418091201077)

private theorem p299k32 : fixed f299 128 32=60451312361639 :=
  step p299k24 (by decide +kernel : part f299 128 24 8=36350479220806)

private theorem p299k40 : fixed f299 128 40=112802373394422 :=
  step p299k32 (by decide +kernel : part f299 128 32 8=52351061032783)

private theorem p299k48 : fixed f299 128 48=175225794706363 :=
  step p299k40 (by decide +kernel : part f299 128 40 8=62423421311941)

private theorem p299k56 : fixed f299 128 56=242442591011535 :=
  step p299k48 (by decide +kernel : part f299 128 48 8=67216796305172)

private theorem p299k64 : fixed f299 128 64=312834558652726 :=
  step p299k56 (by decide +kernel : part f299 128 56 8=70391967641191)

private theorem p299k72 : fixed f299 128 72=389884649585141 :=
  step p299k64 (by decide +kernel : part f299 128 64 8=77050090932415)

private theorem p299k80 : fixed f299 128 80=484893205929125 :=
  step p299k72 (by decide +kernel : part f299 128 72 8=95008556343984)

private theorem p299k88 : fixed f299 128 88=576547090307772 :=
  step p299k80 (by decide +kernel : part f299 128 80 8=91653884378647)

private theorem p299k96 : fixed f299 128 96=663632633339998 :=
  step p299k88 (by decide +kernel : part f299 128 88 8=87085543032226)

private theorem p299k104 : fixed f299 128 104=805267540774697 :=
  step p299k96 (by decide +kernel : part f299 128 96 8=141634907434699)

private theorem p299k107 : fixed f299 128 107=890277243100110 :=
  step p299k104 (by decide +kernel : part f299 128 104 3=85009702325413)

theorem n299 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=890277243100110 := f299_eq ▸ p299k107

private def f300 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (436449) 10000), (Rat.mk' (77841) 1600), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f300_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f300 := by decide +kernel

private theorem p300k8 : fixed f300 128 8=396641759841 :=
  step (rfl : fixed f300 128 0=0) (by decide +kernel : part f300 128 0 8=396641759841)

private theorem p300k16 : fixed f300 128 16=5705336341035 :=
  step p300k8 (by decide +kernel : part f300 128 8 8=5308694581194)

private theorem p300k24 : fixed f300 128 24=24324580878415 :=
  step p300k16 (by decide +kernel : part f300 128 16 8=18619244537380)

private theorem p300k32 : fixed f300 128 32=61473195494322 :=
  step p300k24 (by decide +kernel : part f300 128 24 8=37148614615907)

private theorem p300k40 : fixed f300 128 40=115841381692048 :=
  step p300k32 (by decide +kernel : part f300 128 32 8=54368186197726)

private theorem p300k48 : fixed f300 128 48=182156201517010 :=
  step p300k40 (by decide +kernel : part f300 128 40 8=66314819824962)

private theorem p300k56 : fixed f300 128 56=255808938473462 :=
  step p300k48 (by decide +kernel : part f300 128 48 8=73652736956452)

private theorem p300k64 : fixed f300 128 64=336200334567344 :=
  step p300k56 (by decide +kernel : part f300 128 56 8=80391396093882)

private theorem p300k72 : fixed f300 128 72=429111067593658 :=
  step p300k64 (by decide +kernel : part f300 128 64 8=92910733026314)

private theorem p300k80 : fixed f300 128 80=548453871338581 :=
  step p300k72 (by decide +kernel : part f300 128 72 8=119342803744923)

private theorem p300k88 : fixed f300 128 88=629575722117870 :=
  step p300k80 (by decide +kernel : part f300 128 80 8=81121850779289)

private theorem p300k96 : fixed f300 128 96=704120192945526 :=
  step p300k88 (by decide +kernel : part f300 128 88 8=74544470827656)

private theorem p300k104 : fixed f300 128 104=826381189305698 :=
  step p300k96 (by decide +kernel : part f300 128 96 8=122260996360172)

private theorem p300k107 : fixed f300 128 107=900636940749516 :=
  step p300k104 (by decide +kernel : part f300 128 104 3=74255751443818)

theorem n300 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=900636940749516 := f300_eq ▸ p300k107

private def f302 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (243399) 5000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f302_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f302 := by decide +kernel

private theorem p302k8 : fixed f302 128 8=396695404305 :=
  step (rfl : fixed f302 128 0=0) (by decide +kernel : part f302 128 0 8=396695404305)

private theorem p302k16 : fixed f302 128 16=5708615202082 :=
  step p302k8 (by decide +kernel : part f302 128 8 8=5311919797777)

private theorem p302k24 : fixed f302 128 24=24355324105243 :=
  step p302k16 (by decide +kernel : part f302 128 16 8=18646708903161)

private theorem p302k32 : fixed f302 128 32=61605128755223 :=
  step p302k24 (by decide +kernel : part f302 128 24 8=37249804649980)

private theorem p302k40 : fixed f302 128 40=116206075646195 :=
  step p302k32 (by decide +kernel : part f302 128 32 8=54600946890972)

private theorem p302k48 : fixed f302 128 48=182921415113357 :=
  step p302k40 (by decide +kernel : part f302 128 40 8=66715339467162)

private theorem p302k56 : fixed f302 128 56=257155008066661 :=
  step p302k48 (by decide +kernel : part f302 128 48 8=74233592953304)

private theorem p302k64 : fixed f302 128 64=338322270216932 :=
  step p302k56 (by decide +kernel : part f302 128 56 8=81167262150271)

private theorem p302k72 : fixed f302 128 72=432269782260939 :=
  step p302k64 (by decide +kernel : part f302 128 64 8=93947512044007)

private theorem p302k80 : fixed f302 128 80=553292069043841 :=
  step p302k72 (by decide +kernel : part f302 128 72 8=121022286782902)

private theorem p302k88 : fixed f302 128 88=636558833310061 :=
  step p302k80 (by decide +kernel : part f302 128 80 8=83266764266220)

private theorem p302k96 : fixed f302 128 96=713981113808767 :=
  step p302k88 (by decide +kernel : part f302 128 88 8=77422280498706)

private theorem p302k104 : fixed f302 128 104=840889995893634 :=
  step p302k96 (by decide +kernel : part f302 128 96 8=126908882084867)

private theorem p302k107 : fixed f302 128 107=917843251769212 :=
  step p302k104 (by decide +kernel : part f302 128 104 3=76953255875578)

theorem n302 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=917843251769212 := f302_eq ▸ p302k107

private def f303 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (1161849) 25600), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f303_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f303 := by decide +kernel

private theorem p303k8 : fixed f303 128 8=396125524295 :=
  step (rfl : fixed f303 128 0=0) (by decide +kernel : part f303 128 0 8=396125524295)

private theorem p303k16 : fixed f303 128 16=5673709331709 :=
  step p303k8 (by decide +kernel : part f303 128 8 8=5277583807414)

private theorem p303k24 : fixed f303 128 24=24027476826689 :=
  step p303k16 (by decide +kernel : part f303 128 16 8=18353767494980)

private theorem p303k32 : fixed f303 128 32=60208051645280 :=
  step p303k24 (by decide +kernel : part f303 128 24 8=36180574818591)

private theorem p303k40 : fixed f303 128 40=112385509732434 :=
  step p303k32 (by decide +kernel : part f303 128 32 8=52177458087154)

private theorem p303k48 : fixed f303 128 48=175005785634968 :=
  step p303k40 (by decide +kernel : part f303 128 40 8=62620275902534)

private theorem p303k56 : fixed f303 128 56=243445565499230 :=
  step p303k48 (by decide +kernel : part f303 128 48 8=68439779864262)

private theorem p303k64 : fixed f303 128 64=317103801781442 :=
  step p303k56 (by decide +kernel : part f303 128 56 8=73658236282212)

private theorem p303k72 : fixed f303 128 72=401407449111978 :=
  step p303k64 (by decide +kernel : part f303 128 64 8=84303647330536)

private theorem p303k80 : fixed f303 128 80=509480303504014 :=
  step p303k72 (by decide +kernel : part f303 128 72 8=108072854392036)

private theorem p303k88 : fixed f303 128 88=581726420266031 :=
  step p303k80 (by decide +kernel : part f303 128 80 8=72246116762017)

private theorem p303k96 : fixed f303 128 96=647648351808963 :=
  step p303k88 (by decide +kernel : part f303 128 88 8=65921931542932)

private theorem p303k104 : fixed f303 128 104=756650251043556 :=
  step p303k96 (by decide +kernel : part f303 128 96 8=109001899234593)

private theorem p303k107 : fixed f303 128 107=823559365418727 :=
  step p303k104 (by decide +kernel : part f303 128 104 3=66909114375171)

theorem n303 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=823559365418727 := f303_eq ▸ p303k107

private def f307 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f307_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0=f307 := by decide +kernel

private theorem p307k8 : fixed f307 128 8=397191790791 :=
  step (rfl : fixed f307 128 0=0) (by decide +kernel : part f307 128 0 8=397191790791)

private theorem p307k16 : fixed f307 128 16=5739110997714 :=
  step p307k8 (by decide +kernel : part f307 128 8 8=5341919206923)

private theorem p307k24 : fixed f307 128 24=24644208103775 :=
  step p307k16 (by decide +kernel : part f307 128 16 8=18905097106061)

private theorem p307k32 : fixed f307 128 32=62848726027591 :=
  step p307k24 (by decide +kernel : part f307 128 24 8=38204517923816)

private theorem p307k40 : fixed f307 128 40=119644665906357 :=
  step p307k32 (by decide +kernel : part f307 128 32 8=56795939878766)

private theorem p307k48 : fixed f307 128 48=190126305295063 :=
  step p307k40 (by decide +kernel : part f307 128 40 8=70481639388706)

private theorem p307k56 : fixed f307 128 56=269767393175531 :=
  step p307k48 (by decide +kernel : part f307 128 48 8=79641087880468)

private theorem p307k64 : fixed f307 128 64=358026963672698 :=
  step p307k56 (by decide +kernel : part f307 128 56 8=88259570497167)

private theorem p307k72 : fixed f307 128 72=461138351956426 :=
  step p307k64 (by decide +kernel : part f307 128 64 8=103111388283728)

private theorem p307k80 : fixed f307 128 80=594213793904564 :=
  step p307k72 (by decide +kernel : part f307 128 72 8=133075441948138)

private theorem p307k88 : fixed f307 128 88=687255533466380 :=
  step p307k80 (by decide +kernel : part f307 128 80 8=93041739561816)

private theorem p307k96 : fixed f307 128 96=774341076498606 :=
  step p307k88 (by decide +kernel : part f307 128 88 8=87085543032226)

private theorem p307k104 : fixed f307 128 104=915975983933305 :=
  step p307k96 (by decide +kernel : part f307 128 96 8=141634907434699)

private theorem p307k107 : fixed f307 128 107=1000985686258718 :=
  step p307k104 (by decide +kernel : part f307 128 104 3=85009702325413)

theorem n307 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0) 128 107=1000985686258718 := f307_eq ▸ p307k107

private def f308 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (243399) 5000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f308_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0=f308 := by decide +kernel

private theorem p308k8 : fixed f308 128 8=396695404305 :=
  step (rfl : fixed f308 128 0=0) (by decide +kernel : part f308 128 0 8=396695404305)

private theorem p308k16 : fixed f308 128 16=5708615202082 :=
  step p308k8 (by decide +kernel : part f308 128 8 8=5311919797777)

private theorem p308k24 : fixed f308 128 24=24355324105243 :=
  step p308k16 (by decide +kernel : part f308 128 16 8=18646708903161)

private theorem p308k32 : fixed f308 128 32=61605128755223 :=
  step p308k24 (by decide +kernel : part f308 128 24 8=37249804649980)

private theorem p308k40 : fixed f308 128 40=116206075646195 :=
  step p308k32 (by decide +kernel : part f308 128 32 8=54600946890972)

private theorem p308k48 : fixed f308 128 48=182921415113357 :=
  step p308k40 (by decide +kernel : part f308 128 40 8=66715339467162)

private theorem p308k56 : fixed f308 128 56=257155008066661 :=
  step p308k48 (by decide +kernel : part f308 128 48 8=74233592953304)

private theorem p308k64 : fixed f308 128 64=338322270216932 :=
  step p308k56 (by decide +kernel : part f308 128 56 8=81167262150271)

private theorem p308k72 : fixed f308 128 72=432269782260939 :=
  step p308k64 (by decide +kernel : part f308 128 64 8=93947512044007)

private theorem p308k80 : fixed f308 128 80=553292069043841 :=
  step p308k72 (by decide +kernel : part f308 128 72 8=121022286782902)

private theorem p308k88 : fixed f308 128 88=636558833310061 :=
  step p308k80 (by decide +kernel : part f308 128 80 8=83266764266220)

private theorem p308k96 : fixed f308 128 96=713981113808767 :=
  step p308k88 (by decide +kernel : part f308 128 88 8=77422280498706)

private theorem p308k104 : fixed f308 128 104=840889995893634 :=
  step p308k96 (by decide +kernel : part f308 128 96 8=126908882084867)

private theorem p308k107 : fixed f308 128 107=917843251769212 :=
  step p308k104 (by decide +kernel : part f308 128 104 3=76953255875578)

theorem n308 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0) 128 107=917843251769212 := f308_eq ▸ p308k107

private def f309 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (436449) 10000), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f309_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0=f309 := by decide +kernel

private theorem p309k8 : fixed f309 128 8=396650577759 :=
  step (rfl : fixed f309 128 0=0) (by decide +kernel : part f309 128 0 8=396650577759)

private theorem p309k16 : fixed f309 128 16=5705808542570 :=
  step p309k8 (by decide +kernel : part f309 128 8 8=5309157964811)

private theorem p309k24 : fixed f309 128 24=24328934273523 :=
  step p309k16 (by decide +kernel : part f309 128 16 8=18623125730953)

private theorem p309k32 : fixed f309 128 32=61492076549123 :=
  step p309k24 (by decide +kernel : part f309 128 24 8=37163142275600)

private theorem p309k40 : fixed f309 128 40=115895025853614 :=
  step p309k32 (by decide +kernel : part f309 128 32 8=54402949304491)

private theorem p309k48 : fixed f309 128 48=182273453539068 :=
  step p309k40 (by decide +kernel : part f309 128 40 8=66378427685454)

private theorem p309k56 : fixed f309 128 56=256026215275209 :=
  step p309k48 (by decide +kernel : part f309 128 48 8=73752761736141)

private theorem p309k64 : fixed f309 128 64=336566028167024 :=
  step p309k56 (by decide +kernel : part f309 128 56 8=80539812891815)

private theorem p309k72 : fixed f309 128 72=429703170225488 :=
  step p309k64 (by decide +kernel : part f309 128 64 8=93137142058464)

private theorem p309k80 : fixed f309 128 80=549635247394579 :=
  step p309k72 (by decide +kernel : part f309 128 72 8=119932077169091)

private theorem p309k88 : fixed f309 128 88=631961284686552 :=
  step p309k80 (by decide +kernel : part f309 128 80 8=82326037291973)

private theorem p309k96 : fixed f309 128 96=708394429107939 :=
  step p309k88 (by decide +kernel : part f309 128 88 8=76433144421387)

private theorem p309k104 : fixed f309 128 104=833768793890000 :=
  step p309k96 (by decide +kernel : part f309 128 96 8=125374364782061)

private theorem p309k107 : fixed f309 128 107=909866052620410 :=
  step p309k104 (by decide +kernel : part f309 128 104 3=76097258730410)

theorem n309 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0) 128 107=909866052620410 := f309_eq ▸ p309k107

private def f311 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (243399) 5000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f311_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0=f311 := by decide +kernel

private theorem p311k8 : fixed f311 128 8=397200622351 :=
  step (rfl : fixed f311 128 0=0) (by decide +kernel : part f311 128 0 8=397200622351)

private theorem p311k16 : fixed f311 128 16=5739586348611 :=
  step p311k8 (by decide +kernel : part f311 128 8 8=5342385726260)

private theorem p311k24 : fixed f311 128 24=24648626894927 :=
  step p311k16 (by decide +kernel : part f311 128 16 8=18909040546316)

private theorem p311k32 : fixed f311 128 32=62868095095551 :=
  step p311k24 (by decide +kernel : part f311 128 24 8=38219468200624)

private theorem p311k40 : fixed f311 128 40=119700372239550 :=
  step p311k32 (by decide +kernel : part f311 128 32 8=56832277143999)

private theorem p311k48 : fixed f311 128 48=190249652300023 :=
  step p311k40 (by decide +kernel : part f311 128 40 8=70549280060473)

private theorem p311k56 : fixed f311 128 56=269998945663900 :=
  step p311k48 (by decide +kernel : part f311 128 48 8=79749293363877)

private theorem p311k64 : fixed f311 128 64=358421508738003 :=
  step p311k56 (by decide +kernel : part f311 128 56 8=88422563074103)

private theorem p311k72 : fixed f311 128 72=461784204650742 :=
  step p311k64 (by decide +kernel : part f311 128 64 8=103362695912739)

private theorem p311k80 : fixed f311 128 80=595507454709454 :=
  step p311k72 (by decide +kernel : part f311 128 72 8=133723250058712)

private theorem p311k88 : fixed f311 128 88=689892676541231 :=
  step p311k80 (by decide +kernel : part f311 128 80 8=94385221831777)

private theorem p311k96 : fixed f311 128 96=779110710951986 :=
  step p311k88 (by decide +kernel : part f311 128 88 8=89218034410755)

private theorem p311k104 : fixed f311 128 104=924237906363359 :=
  step p311k96 (by decide +kernel : part f311 128 96 8=145127195411373)

theorem n311 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0) 128 104=924237906363359 := f311_eq ▸ p311k104

end Borcea.HighDrift.Light.Ninety299
