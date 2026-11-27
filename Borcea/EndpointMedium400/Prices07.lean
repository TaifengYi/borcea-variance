import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2507 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (33327) 128), (Rat.mk' (9567382969) 20000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2507_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)=f2507 := by decide +kernel

private theorem p2507k8 : fixed f2507 32 8=130087611206 :=
  step (rfl : fixed f2507 32 0=0) (by decide +kernel : part f2507 32 0 8=130087611206)

private theorem p2507k16 : fixed f2507 32 16=327550069183 :=
  step p2507k8 (by decide +kernel : part f2507 32 8 8=197462457977)

private theorem p2507k24 : fixed f2507 32 24=333366516491 :=
  step p2507k16 (by decide +kernel : part f2507 32 16 8=5816447308)

private theorem p2507k31 : fixed f2507 32 31=334701916473 :=
  step p2507k24 (by decide +kernel : part f2507 32 24 7=1335399982)

theorem n2507 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)) 32 31=334701916473 := f2507_eq ▸ p2507k31

private def f2508 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (9964773) 51200), (Rat.mk' (9567382969) 20000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2508_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3189/5000)=f2508 := by decide +kernel

private theorem p2508k8 : fixed f2508 64 8=272860359115 :=
  step (rfl : fixed f2508 64 0=0) (by decide +kernel : part f2508 64 0 8=272860359115)

private theorem p2508k16 : fixed f2508 64 16=1445658015764 :=
  step p2508k8 (by decide +kernel : part f2508 64 8 8=1172797656649)

private theorem p2508k24 : fixed f2508 64 24=2148306219983 :=
  step p2508k16 (by decide +kernel : part f2508 64 16 8=702648204219)

private theorem p2508k32 : fixed f2508 64 32=2461842813730 :=
  step p2508k24 (by decide +kernel : part f2508 64 24 8=313536593747)

private theorem p2508k40 : fixed f2508 64 40=2683683732339 :=
  step p2508k32 (by decide +kernel : part f2508 64 32 8=221840918609)

private theorem p2508k48 : fixed f2508 64 48=2692286124598 :=
  step p2508k40 (by decide +kernel : part f2508 64 40 8=8602392259)

private theorem p2508k56 : fixed f2508 64 56=2819971782732 :=
  step p2508k48 (by decide +kernel : part f2508 64 48 8=127685658134)

private theorem p2508k63 : fixed f2508 64 63=5051999752318 :=
  step p2508k56 (by decide +kernel : part f2508 64 56 7=2232027969586)

theorem n2508 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3189/5000)) 64 63=5051999752318 := f2508_eq ▸ p2508k63

private def f2510 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (20024532554117) 80000000000), (Rat.mk' (2682929209) 5000000), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2510_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (613/1000)=f2510 := by decide +kernel

private theorem p2510k8 : fixed f2510 128 8=375447892514 :=
  step (rfl : fixed f2510 128 0=0) (by decide +kernel : part f2510 128 0 8=375447892514)

private theorem p2510k16 : fixed f2510 128 16=4548662071526 :=
  step p2510k8 (by decide +kernel : part f2510 128 8 8=4173214179012)

private theorem p2510k24 : fixed f2510 128 24=15167515221530 :=
  step p2510k16 (by decide +kernel : part f2510 128 16 8=10618853150004)

private theorem p2510k32 : fixed f2510 128 32=29408534038080 :=
  step p2510k24 (by decide +kernel : part f2510 128 24 8=14241018816550)

private theorem p2510k40 : fixed f2510 128 40=43862625246908 :=
  step p2510k32 (by decide +kernel : part f2510 128 32 8=14454091208828)

private theorem p2510k48 : fixed f2510 128 48=58554859626452 :=
  step p2510k40 (by decide +kernel : part f2510 128 40 8=14692234379544)

private theorem p2510k56 : fixed f2510 128 56=77750111287704 :=
  step p2510k48 (by decide +kernel : part f2510 128 48 8=19195251661252)

private theorem p2510k64 : fixed f2510 128 64=86468927760255 :=
  step p2510k56 (by decide +kernel : part f2510 128 56 8=8718816472551)

private theorem p2510k72 : fixed f2510 128 72=87533312886802 :=
  step p2510k64 (by decide +kernel : part f2510 128 64 8=1064385126547)

private theorem p2510k80 : fixed f2510 128 80=87590594204178 :=
  step p2510k72 (by decide +kernel : part f2510 128 72 8=57281317376)

private theorem p2510k88 : fixed f2510 128 88=87593050231907 :=
  step p2510k80 (by decide +kernel : part f2510 128 80 8=2456027729)

private theorem p2510k96 : fixed f2510 128 96=87595781495195 :=
  step p2510k88 (by decide +kernel : part f2510 128 88 8=2731263288)

private theorem p2510k104 : fixed f2510 128 104=87605857057381 :=
  step p2510k96 (by decide +kernel : part f2510 128 96 8=10075562186)

private theorem p2510k112 : fixed f2510 128 112=87727440202957 :=
  step p2510k104 (by decide +kernel : part f2510 128 104 8=121583145576)

private theorem p2510k120 : fixed f2510 128 120=92170981207853 :=
  step p2510k112 (by decide +kernel : part f2510 128 112 8=4443541004896)

private theorem p2510k125 : fixed f2510 128 125=92932352746067 :=
  step p2510k120 (by decide +kernel : part f2510 128 120 5=761371538214)

theorem n2510 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (613/1000)) 128 125=92932352746067 := f2510_eq ▸ p2510k125

private def f2512 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (5615370834437) 20000000000), (Rat.mk' (2296875) 4096), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2512_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)=f2512 := by decide +kernel

private theorem p2512k8 : fixed f2512 64 8=282519138982 :=
  step (rfl : fixed f2512 64 0=0) (by decide +kernel : part f2512 64 0 8=282519138982)

private theorem p2512k16 : fixed f2512 64 16=1705259142195 :=
  step p2512k8 (by decide +kernel : part f2512 64 8 8=1422740003213)

private theorem p2512k24 : fixed f2512 64 24=3179265515667 :=
  step p2512k16 (by decide +kernel : part f2512 64 16 8=1474006373472)

private theorem p2512k32 : fixed f2512 64 32=4531107326886 :=
  step p2512k24 (by decide +kernel : part f2512 64 24 8=1351841811219)

private theorem p2512k40 : fixed f2512 64 40=4574465253629 :=
  step p2512k32 (by decide +kernel : part f2512 64 32 8=43357926743)

private theorem p2512k48 : fixed f2512 64 48=4574644645586 :=
  step p2512k40 (by decide +kernel : part f2512 64 40 8=179391957)

private theorem p2512k56 : fixed f2512 64 56=4580122794274 :=
  step p2512k48 (by decide +kernel : part f2512 64 48 8=5478148688)

private theorem p2512k59 : fixed f2512 64 59=4696673651944 :=
  step p2512k56 (by decide +kernel : part f2512 64 56 3=116550857670)

theorem n2512 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)) 64 59=4696673651944 := f2512_eq ▸ p2512k59

private def f2513 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2406587500473) 8000000000), (Rat.mk' (153125) 256), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2513_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)=f2513 := by decide +kernel

private theorem p2513k8 : fixed f2513 128 8=368792196027 :=
  step (rfl : fixed f2513 128 0=0) (by decide +kernel : part f2513 128 0 8=368792196027)

private theorem p2513k16 : fixed f2513 128 16=4228410866455 :=
  step p2513k8 (by decide +kernel : part f2513 128 8 8=3859618670428)

private theorem p2513k24 : fixed f2513 128 24=13050242564088 :=
  step p2513k16 (by decide +kernel : part f2513 128 16 8=8821831697633)

private theorem p2513k32 : fixed f2513 128 32=23310402321082 :=
  step p2513k24 (by decide +kernel : part f2513 128 24 8=10260159756994)

private theorem p2513k40 : fixed f2513 128 40=32247902084566 :=
  step p2513k32 (by decide +kernel : part f2513 128 32 8=8937499763484)

private theorem p2513k48 : fixed f2513 128 48=40254147786934 :=
  step p2513k40 (by decide +kernel : part f2513 128 40 8=8006245702368)

private theorem p2513k56 : fixed f2513 128 56=50221996318901 :=
  step p2513k48 (by decide +kernel : part f2513 128 48 8=9967848531967)

private theorem p2513k64 : fixed f2513 128 64=54065014991820 :=
  step p2513k56 (by decide +kernel : part f2513 128 56 8=3843018672919)

private theorem p2513k72 : fixed f2513 128 72=54369487736368 :=
  step p2513k64 (by decide +kernel : part f2513 128 64 8=304472744548)

private theorem p2513k80 : fixed f2513 128 80=54378881436143 :=
  step p2513k72 (by decide +kernel : part f2513 128 72 8=9393699775)

private theorem p2513k88 : fixed f2513 128 88=54379135151356 :=
  step p2513k80 (by decide +kernel : part f2513 128 80 8=253715213)

private theorem p2513k96 : fixed f2513 128 96=54379430326904 :=
  step p2513k88 (by decide +kernel : part f2513 128 88 8=295175548)

private theorem p2513k104 : fixed f2513 128 104=54380547018205 :=
  step p2513k96 (by decide +kernel : part f2513 128 96 8=1116691301)

private theorem p2513k112 : fixed f2513 128 112=54399188831878 :=
  step p2513k104 (by decide +kernel : part f2513 128 104 8=18641813673)

private theorem p2513k120 : fixed f2513 128 120=55921269165868 :=
  step p2513k112 (by decide +kernel : part f2513 128 112 8=1522080333990)

private theorem p2513k123 : fixed f2513 128 123=72719853639418 :=
  step p2513k120 (by decide +kernel : part f2513 128 120 3=16798584473550)

theorem n2513 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)) 128 123=72719853639418 := f2513_eq ▸ p2513k123

private def f2515 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (2563925) 8192), (Rat.mk' (210675) 256), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2515_eq : frame ⟨⟨(35/32),(53/40)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (2547/5000)=f2515 := by decide +kernel

private theorem p2515k8 : fixed f2515 64 8=271423171440 :=
  step (rfl : fixed f2515 64 0=0) (by decide +kernel : part f2515 64 0 8=271423171440)

private theorem p2515k16 : fixed f2515 64 16=1494377426404 :=
  step p2515k8 (by decide +kernel : part f2515 64 8 8=1222954254964)

private theorem p2515k24 : fixed f2515 64 24=2576135940402 :=
  step p2515k16 (by decide +kernel : part f2515 64 16 8=1081758513998)

private theorem p2515k32 : fixed f2515 64 32=3574835907407 :=
  step p2515k24 (by decide +kernel : part f2515 64 24 8=998699967005)

private theorem p2515k40 : fixed f2515 64 40=3605035722788 :=
  step p2515k32 (by decide +kernel : part f2515 64 32 8=30199815381)

private theorem p2515k48 : fixed f2515 64 48=3605248407067 :=
  step p2515k40 (by decide +kernel : part f2515 64 40 8=212684279)

private theorem p2515k56 : fixed f2515 64 56=3610487181370 :=
  step p2515k48 (by decide +kernel : part f2515 64 48 8=5238774303)

private theorem p2515k59 : fixed f2515 64 59=3723363920680 :=
  step p2515k56 (by decide +kernel : part f2515 64 56 3=112876739310)

theorem n2515 : fixed (frame ⟨⟨(35/32),(53/40)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (2547/5000)) 64 59=3723363920680 := f2515_eq ▸ p2515k59

private def f2520 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (459375) 1024), (Rat.mk' (14045) 16), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2520_eq : frame ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)=f2520 := by decide +kernel

private theorem p2520k8 : fixed f2520 64 8=227481117838 :=
  step (rfl : fixed f2520 64 0=0) (by decide +kernel : part f2520 64 0 8=227481117838)

private theorem p2520k16 : fixed f2520 64 16=865538582782 :=
  step p2520k8 (by decide +kernel : part f2520 64 8 8=638057464944)

private theorem p2520k24 : fixed f2520 64 24=1133709449383 :=
  step p2520k16 (by decide +kernel : part f2520 64 16 8=268170866601)

private theorem p2520k32 : fixed f2520 64 32=1292920698826 :=
  step p2520k24 (by decide +kernel : part f2520 64 24 8=159211249443)

private theorem p2520k40 : fixed f2520 64 40=1293990172717 :=
  step p2520k32 (by decide +kernel : part f2520 64 32 8=1069473891)

private theorem p2520k48 : fixed f2520 64 48=1293998417965 :=
  step p2520k40 (by decide +kernel : part f2520 64 40 8=8245248)

private theorem p2520k56 : fixed f2520 64 56=1294042229794 :=
  step p2520k48 (by decide +kernel : part f2520 64 48 8=43811829)

private theorem p2520k62 : fixed f2520 64 62=2994920370691 :=
  step p2520k56 (by decide +kernel : part f2520 64 56 6=1700878140897)

theorem n2520 : fixed (frame ⟨⟨(35/32),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)) 64 62=2994920370691 := f2520_eq ▸ p2520k62

private def f2555 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (123712144917481129) 625000000000000), (Rat.mk' (310005) 1024), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2555_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4883/10000)=f2555 := by decide +kernel

private theorem p2555k8 : fixed f2555 128 8=383149255274 :=
  step (rfl : fixed f2555 128 0=0) (by decide +kernel : part f2555 128 0 8=383149255274)

private theorem p2555k16 : fixed f2555 128 16=4941761292515 :=
  step p2555k8 (by decide +kernel : part f2555 128 8 8=4558612037241)

private theorem p2555k24 : fixed f2555 128 24=18042753388071 :=
  step p2555k16 (by decide +kernel : part f2555 128 16 8=13100992095556)

private theorem p2555k32 : fixed f2555 128 32=38731887239550 :=
  step p2555k24 (by decide +kernel : part f2555 128 24 8=20689133851479)

private theorem p2555k40 : fixed f2555 128 40=63842521679623 :=
  step p2555k32 (by decide +kernel : part f2555 128 32 8=25110634440073)

private theorem p2555k48 : fixed f2555 128 48=92547378002460 :=
  step p2555k40 (by decide +kernel : part f2555 128 40 8=28704856322837)

private theorem p2555k56 : fixed f2555 128 56=128219098404573 :=
  step p2555k48 (by decide +kernel : part f2555 128 48 8=35671720402113)

private theorem p2555k64 : fixed f2555 128 64=162143150326220 :=
  step p2555k56 (by decide +kernel : part f2555 128 56 8=33924051921647)

private theorem p2555k72 : fixed f2555 128 72=172125075022298 :=
  step p2555k64 (by decide +kernel : part f2555 128 64 8=9981924696078)

private theorem p2555k79 : fixed f2555 128 79=173767894916657 :=
  step p2555k72 (by decide +kernel : part f2555 128 72 7=1642819894359)

theorem n2555 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4883/10000)) 128 79=173767894916657 := f2555_eq ▸ p2555k79

private def f2556 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (7236668577469321) 39062500000000), (Rat.mk' (310005) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2556_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1181/2500)=f2556 := by decide +kernel

private theorem p2556k8 : fixed f2556 32 8=143653937158 :=
  step (rfl : fixed f2556 32 0=0) (by decide +kernel : part f2556 32 0 8=143653937158)

private theorem p2556k16 : fixed f2556 32 16=483383089697 :=
  step p2556k8 (by decide +kernel : part f2556 32 8 8=339729152539)

private theorem p2556k20 : fixed f2556 32 20=592981146542 :=
  step p2556k16 (by decide +kernel : part f2556 32 16 4=109598056845)

theorem n2556 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1181/2500)) 32 20=592981146542 := f2556_eq ▸ p2556k20

private def f2558 : Frame := ⟨(Rat.mk' (72031) 50000), (Rat.mk' (11893696451) 100000000), (Rat.mk' (5188464961) 20000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2558_eq : frame ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (119/250)=f2558 := by decide +kernel

private theorem p2558k8 : fixed f2558 64 8=321754872315 :=
  step (rfl : fixed f2558 64 0=0) (by decide +kernel : part f2558 64 0 8=321754872315)

private theorem p2558k16 : fixed f2558 64 16=2568238880375 :=
  step p2558k8 (by decide +kernel : part f2558 64 8 8=2246484008060)

private theorem p2558k24 : fixed f2558 64 24=5598288716219 :=
  step p2558k16 (by decide +kernel : part f2558 64 16 8=3030049835844)

private theorem p2558k32 : fixed f2558 64 32=8746129182730 :=
  step p2558k24 (by decide +kernel : part f2558 64 24 8=3147840466511)

private theorem p2558k37 : fixed f2558 64 37=12202305310870 :=
  step p2558k32 (by decide +kernel : part f2558 64 32 5=3456176128140)

theorem n2558 : fixed (frame ⟨⟨(53/40),(72031/50000)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (119/250)) 64 37=12202305310870 := f2558_eq ▸ p2558k37

private def f2561 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (403875301029201) 2441406250000), (Rat.mk' (310005) 1024), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2561_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)=f2561 := by decide +kernel

private theorem p2561k8 : fixed f2561 16 8=27128258103 :=
  step (rfl : fixed f2561 16 0=0) (by decide +kernel : part f2561 16 0 8=27128258103)

private theorem p2561k10 : fixed f2561 16 10=40590739407 :=
  step p2561k8 (by decide +kernel : part f2561 16 8 2=13462481304)

theorem n2561 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)) 16 10=40590739407 := f2561_eq ▸ p2561k10

private def f2574 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (7682226070559481) 39062500000000), (Rat.mk' (306735) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2574_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(4297/25000),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2097/5000)=f2574 := by decide +kernel

private theorem p2574k8 : fixed f2574 32 8=136313450872 :=
  step (rfl : fixed f2574 32 0=0) (by decide +kernel : part f2574 32 0 8=136313450872)

private theorem p2574k16 : fixed f2574 32 16=433646626523 :=
  step p2574k8 (by decide +kernel : part f2574 32 8 8=297333175651)

private theorem p2574k17 : fixed f2574 32 17=495206206088 :=
  step p2574k16 (by decide +kernel : part f2574 32 16 1=61559579565)

theorem n2574 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(4297/25000),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2097/5000)) 32 17=495206206088 := f2574_eq ▸ p2574k17

private def f2576 : Frame := ⟨(Rat.mk' (41797) 25000), (Rat.mk' (8175389859) 64000000), (Rat.mk' (5240967627) 20000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2576_eq : frame ⟨⟨(249/160),(41797/25000)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (21/50)=f2576 := by decide +kernel

private theorem p2576k8 : fixed f2576 32 8=167360493723 :=
  step (rfl : fixed f2576 32 0=0) (by decide +kernel : part f2576 32 0 8=167360493723)

private theorem p2576k16 : fixed f2576 32 16=567767608234 :=
  step p2576k8 (by decide +kernel : part f2576 32 8 8=400407114511)

theorem n2576 : fixed (frame ⟨⟨(249/160),(41797/25000)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (21/50)) 32 16=567767608234 := f2576_eq ▸ p2576k16

private def f2577 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (512989787899814771) 3906250000000000), (Rat.mk' (306735) 1024), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2577_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)=f2577 := by decide +kernel

private theorem p2577k8 : fixed f2577 32 8=164044092320 :=
  step (rfl : fixed f2577 32 0=0) (by decide +kernel : part f2577 32 0 8=164044092320)

private theorem p2577k16 : fixed f2577 32 16=543408877443 :=
  step p2577k8 (by decide +kernel : part f2577 32 8 8=379364785123)

private theorem p2577k17 : fixed f2577 32 17=621329861133 :=
  step p2577k16 (by decide +kernel : part f2577 32 16 1=77920983690)

theorem n2577 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)) 32 17=621329861133 := f2577_eq ▸ p2577k17

private def f2718 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (10584230935475436291) 62500000000000000), (Rat.mk' (10125) 32), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2718_eq : frame ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ (1763/5000)=f2718 := by decide +kernel

private theorem p2718k8 : fixed f2718 128 8=384638163577 :=
  step (rfl : fixed f2718 128 0=0) (by decide +kernel : part f2718 128 0 8=384638163577)

private theorem p2718k16 : fixed f2718 128 16=5012551577157 :=
  step p2718k8 (by decide +kernel : part f2718 128 8 8=4627913413580)

private theorem p2718k24 : fixed f2718 128 24=18535311106858 :=
  step p2718k16 (by decide +kernel : part f2718 128 16 8=13522759529701)

private theorem p2718k32 : fixed f2718 128 32=40191625874789 :=
  step p2718k24 (by decide +kernel : part f2718 128 24 8=21656314767931)

private theorem p2718k40 : fixed f2718 128 40=66467273762127 :=
  step p2718k32 (by decide +kernel : part f2718 128 32 8=26275647887338)

private theorem p2718k48 : fixed f2718 128 48=96752009180703 :=
  step p2718k40 (by decide +kernel : part f2718 128 40 8=30284735418576)

private theorem p2718k56 : fixed f2718 128 56=138128526101792 :=
  step p2718k48 (by decide +kernel : part f2718 128 48 8=41376516921089)

private theorem p2718k57 : fixed f2718 128 57=145106128806292 :=
  step p2718k56 (by decide +kernel : part f2718 128 56 1=6977602704500)

theorem n2718 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,500⟩,⟨0,1⟩⟩ (1763/5000)) 128 57=145106128806292 := f2718_eq ▸ p2718k57

private def f2719 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (1588532446227666771) 10000000000000000), (Rat.mk' (10125) 32), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2719_eq : frame ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ (683/2000)=f2719 := by decide +kernel

private theorem p2719k8 : fixed f2719 64 8=317309944740 :=
  step (rfl : fixed f2719 64 0=0) (by decide +kernel : part f2719 64 0 8=317309944740)

private theorem p2719k16 : fixed f2719 64 16=2479207245335 :=
  step p2719k8 (by decide +kernel : part f2719 64 8 8=2161897300595)

private theorem p2719k24 : fixed f2719 64 24=5589109654300 :=
  step p2719k16 (by decide +kernel : part f2719 64 16 8=3109902408965)

private theorem p2719k29 : fixed f2719 64 29=8117040323397 :=
  step p2719k24 (by decide +kernel : part f2719 64 24 5=2527930669097)

theorem n2719 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(5469/50000),(1/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ (683/2000)) 64 29=8117040323397 := f2719_eq ▸ p2719k29

private def f2720 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (3254477532059) 25600000000), (Rat.mk' (10125) 32), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2720_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f2720 := by decide +kernel

private theorem p2720k8 : fixed f2720 32 8=172653441346 :=
  step (rfl : fixed f2720 32 0=0) (by decide +kernel : part f2720 32 0 8=172653441346)

private theorem p2720k15 : fixed f2720 32 15=562670605824 :=
  step p2720k8 (by decide +kernel : part f2720 32 8 7=390017164478)

theorem n2720 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/32),(1/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 32 15=562670605824 := f2720_eq ▸ p2720k15

end Borcea.HighDrift.Light.Medium400
