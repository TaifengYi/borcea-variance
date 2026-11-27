import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1428 : Frame := ⟨(Rat.mk' (20723) 50000), (Rat.mk' (60) 1), (Rat.mk' (3864984561) 50000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (670383317) 1250000000)⟩

private theorem f1428_eq : frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (9513/10000)=f1428 := by decide +kernel

private theorem p1428k8 : fixed f1428 128 8=401220612207 :=
  step (rfl : fixed f1428 128 0=0) (by decide +kernel : part f1428 128 0 8=401220612207)

private theorem p1428k16 : fixed f1428 128 16=5985517675723 :=
  step p1428k8 (by decide +kernel : part f1428 128 8 8=5584297063516)

private theorem p1428k24 : fixed f1428 128 24=26953252323394 :=
  step p1428k16 (by decide +kernel : part f1428 128 16 8=20967734647671)

private theorem p1428k32 : fixed f1428 128 32=72540566391904 :=
  step p1428k24 (by decide +kernel : part f1428 128 24 8=45587314068510)

private theorem p1428k40 : fixed f1428 128 40=144947316906007 :=
  step p1428k32 (by decide +kernel : part f1428 128 32 8=72406750514103)

private theorem p1428k48 : fixed f1428 128 48=237749750963812 :=
  step p1428k40 (by decide +kernel : part f1428 128 40 8=92802434057805)

private theorem p1428k56 : fixed f1428 128 56=338908024802491 :=
  step p1428k48 (by decide +kernel : part f1428 128 48 8=101158273838679)

private theorem p1428k64 : fixed f1428 128 64=435600033015034 :=
  step p1428k56 (by decide +kernel : part f1428 128 56 8=96692008212543)

private theorem p1428k72 : fixed f1428 128 72=517976453776289 :=
  step p1428k64 (by decide +kernel : part f1428 128 64 8=82376420761255)

private theorem p1428k80 : fixed f1428 128 80=579173363532239 :=
  step p1428k72 (by decide +kernel : part f1428 128 72 8=61196909755950)

private theorem p1428k88 : fixed f1428 128 88=604609217832733 :=
  step p1428k80 (by decide +kernel : part f1428 128 80 8=25435854300494)

private theorem p1428k96 : fixed f1428 128 96=623853166837612 :=
  step p1428k88 (by decide +kernel : part f1428 128 88 8=19243949004879)

private theorem p1428k104 : fixed f1428 128 104=635163587816743 :=
  step p1428k96 (by decide +kernel : part f1428 128 96 8=11310420979131)

private theorem p1428k112 : fixed f1428 128 112=639150330425837 :=
  step p1428k104 (by decide +kernel : part f1428 128 104 8=3986742609094)

private theorem p1428k120 : fixed f1428 128 120=640114168584006 :=
  step p1428k112 (by decide +kernel : part f1428 128 112 8=963838158169)

private theorem p1428k128 : fixed f1428 128 128=640255818868689 :=
  step p1428k120 (by decide +kernel : part f1428 128 120 8=141650284683)

theorem n1428 : fixed (frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (9513/10000)) 128 128=640255818868689 := f1428_eq ▸ p1428k128

private def f1429 : Frame := ⟨(Rat.mk' (20723) 50000), (Rat.mk' (60) 1), (Rat.mk' (3864984561) 50000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1202291) 2000000)⟩

private theorem f1429_eq : frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4731/5000)=f1429 := by decide +kernel

private theorem p1429k8 : fixed f1429 64 8=372996258941 :=
  step (rfl : fixed f1429 64 0=0) (by decide +kernel : part f1429 64 0 8=372996258941)

private theorem p1429k16 : fixed f1429 64 16=4414007047637 :=
  step p1429k8 (by decide +kernel : part f1429 64 8 8=4041010788696)

private theorem p1429k24 : fixed f1429 64 24=14186238332539 :=
  step p1429k16 (by decide +kernel : part f1429 64 16 8=9772231284902)

private theorem p1429k32 : fixed f1429 64 32=26047018782875 :=
  step p1429k24 (by decide +kernel : part f1429 64 24 8=11860780450336)

private theorem p1429k40 : fixed f1429 64 40=35455641238274 :=
  step p1429k32 (by decide +kernel : part f1429 64 32 8=9408622455399)

private theorem p1429k48 : fixed f1429 64 48=38853445006899 :=
  step p1429k40 (by decide +kernel : part f1429 64 40 8=3397803768625)

private theorem p1429k56 : fixed f1429 64 56=40540692895495 :=
  step p1429k48 (by decide +kernel : part f1429 64 48 8=1687247888596)

private theorem p1429k64 : fixed f1429 64 64=40718455911316 :=
  step p1429k56 (by decide +kernel : part f1429 64 56 8=177763015821)

theorem n1429 : fixed (frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4731/5000)) 64 64=40718455911316 := f1429_eq ▸ p1429k64

private def f1430 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (1288328187) 20000000), (Rat.mk' (16556740929) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2429147) 4000000)⟩

private theorem f1430_eq : frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4709/5000)=f1430 := by decide +kernel

private theorem p1430k8 : fixed f1430 128 8=400606739282 :=
  step (rfl : fixed f1430 128 0=0) (by decide +kernel : part f1430 128 0 8=400606739282)

private theorem p1430k16 : fixed f1430 128 16=5948022710455 :=
  step p1430k8 (by decide +kernel : part f1430 128 8 8=5547415971173)

private theorem p1430k24 : fixed f1430 128 24=26590582163239 :=
  step p1430k16 (by decide +kernel : part f1430 128 16 8=20642559452784)

private theorem p1430k32 : fixed f1430 128 32=70931495055387 :=
  step p1430k24 (by decide +kernel : part f1430 128 24 8=44340912892148)

private theorem p1430k40 : fixed f1430 128 40=140541566725337 :=
  step p1430k32 (by decide +kernel : part f1430 128 32 8=69610071669950)

private theorem p1430k48 : fixed f1430 128 48=229048509082962 :=
  step p1430k40 (by decide +kernel : part f1430 128 40 8=88506942357625)

private theorem p1430k56 : fixed f1430 128 56=325456988903048 :=
  step p1430k48 (by decide +kernel : part f1430 128 48 8=96408479820086)

private theorem p1430k64 : fixed f1430 128 64=418555970909714 :=
  step p1430k56 (by decide +kernel : part f1430 128 56 8=93098982006666)

private theorem p1430k72 : fixed f1430 128 72=499787068613847 :=
  step p1430k64 (by decide +kernel : part f1430 128 64 8=81231097704133)

private theorem p1430k80 : fixed f1430 128 80=555670867707062 :=
  step p1430k72 (by decide +kernel : part f1430 128 72 8=55883799093215)

private theorem p1430k88 : fixed f1430 128 88=574726743568678 :=
  step p1430k80 (by decide +kernel : part f1430 128 80 8=19055875861616)

private theorem p1430k96 : fixed f1430 128 96=589968713537138 :=
  step p1430k88 (by decide +kernel : part f1430 128 88 8=15241969968460)

private theorem p1430k104 : fixed f1430 128 104=603730691149306 :=
  step p1430k96 (by decide +kernel : part f1430 128 96 8=13761977612168)

private theorem p1430k112 : fixed f1430 128 112=608838547823947 :=
  step p1430k104 (by decide +kernel : part f1430 128 104 8=5107856674641)

private theorem p1430k120 : fixed f1430 128 120=610111854271543 :=
  step p1430k112 (by decide +kernel : part f1430 128 112 8=1273306447596)

private theorem p1430k128 : fixed f1430 128 128=610298106454614 :=
  step p1430k120 (by decide +kernel : part f1430 128 120 8=186252183071)

theorem n1430 : fixed (frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4709/5000)) 128 128=610298106454614 := f1430_eq ▸ p1430k128

private def f1431 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (135) 2), (Rat.mk' (1839637881) 20000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2429147) 4000000)⟩

private theorem f1431_eq : frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (4709/5000)=f1431 := by decide +kernel

private theorem p1431k8 : fixed f1431 128 8=400156826049 :=
  step (rfl : fixed f1431 128 0=0) (by decide +kernel : part f1431 128 0 8=400156826049)

private theorem p1431k16 : fixed f1431 128 16=5919301821098 :=
  step p1431k8 (by decide +kernel : part f1431 128 8 8=5519144995049)

private theorem p1431k24 : fixed f1431 128 24=26301760551172 :=
  step p1431k16 (by decide +kernel : part f1431 128 16 8=20382458730074)

private theorem p1431k32 : fixed f1431 128 32=69595120382914 :=
  step p1431k24 (by decide +kernel : part f1431 128 24 8=43293359831742)

private theorem p1431k40 : fixed f1431 128 40=136569491751095 :=
  step p1431k32 (by decide +kernel : part f1431 128 32 8=66974371368181)

private theorem p1431k48 : fixed f1431 128 48=220217373452054 :=
  step p1431k40 (by decide +kernel : part f1431 128 40 8=83647881700959)

private theorem p1431k56 : fixed f1431 128 56=309467066992002 :=
  step p1431k48 (by decide +kernel : part f1431 128 48 8=89249693539948)

private theorem p1431k64 : fixed f1431 128 64=393673133882426 :=
  step p1431k56 (by decide +kernel : part f1431 128 56 8=84206066890424)

private theorem p1431k72 : fixed f1431 128 72=465278900082128 :=
  step p1431k64 (by decide +kernel : part f1431 128 64 8=71605766199702)

private theorem p1431k80 : fixed f1431 128 80=512928092601604 :=
  step p1431k72 (by decide +kernel : part f1431 128 72 8=47649192519476)

private theorem p1431k88 : fixed f1431 128 88=528140092797357 :=
  step p1431k80 (by decide +kernel : part f1431 128 80 8=15212000195753)

private theorem p1431k96 : fixed f1431 128 96=539944741811504 :=
  step p1431k88 (by decide +kernel : part f1431 128 88 8=11804649014147)

private theorem p1431k104 : fixed f1431 128 104=550426525125381 :=
  step p1431k96 (by decide +kernel : part f1431 128 96 8=10481783313877)

private theorem p1431k112 : fixed f1431 128 112=554092928844566 :=
  step p1431k104 (by decide +kernel : part f1431 128 104 8=3666403719185)

private theorem p1431k120 : fixed f1431 128 120=554939578809634 :=
  step p1431k112 (by decide +kernel : part f1431 128 112 8=846649965068)

private theorem p1431k128 : fixed f1431 128 128=555051715594203 :=
  step p1431k120 (by decide +kernel : part f1431 128 120 8=112136784569)

theorem n1431 : fixed (frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (4709/5000)) 128 128=555051715594203 := f1431_eq ▸ p1431k128

private def f1434 : Frame := ⟨(Rat.mk' (20723) 50000), (Rat.mk' (60) 1), (Rat.mk' (3864984561) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1826987259) 2500000000)⟩

private theorem f1434_eq : frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (2341/2500)=f1434 := by decide +kernel

private theorem p1434k8 : fixed f1434 128 8=398848991533 :=
  step (rfl : fixed f1434 128 0=0) (by decide +kernel : part f1434 128 0 8=398848991533)

private theorem p1434k16 : fixed f1434 128 16=5839424169324 :=
  step p1434k8 (by decide +kernel : part f1434 128 8 8=5440575177791)

private theorem p1434k24 : fixed f1434 128 24=25558658324079 :=
  step p1434k16 (by decide +kernel : part f1434 128 16 8=19719234154755)

private theorem p1434k32 : fixed f1434 128 32=66525198809023 :=
  step p1434k24 (by decide +kernel : part f1434 128 24 8=40966540484944)

private theorem p1434k40 : fixed f1434 128 40=128741045887992 :=
  step p1434k32 (by decide +kernel : part f1434 128 32 8=62215847078969)

private theorem p1434k48 : fixed f1434 128 48=206021686225566 :=
  step p1434k40 (by decide +kernel : part f1434 128 40 8=77280640337574)

private theorem p1434k56 : fixed f1434 128 56=290010592960937 :=
  step p1434k48 (by decide +kernel : part f1434 128 48 8=83988906735371)

private theorem p1434k64 : fixed f1434 128 64=373667606545750 :=
  step p1434k56 (by decide +kernel : part f1434 128 56 8=83657013584813)

private theorem p1434k72 : fixed f1434 128 72=452440169292938 :=
  step p1434k64 (by decide +kernel : part f1434 128 64 8=78772562747188)

private theorem p1434k80 : fixed f1434 128 80=516916276119828 :=
  step p1434k72 (by decide +kernel : part f1434 128 72 8=64476106826890)

private theorem p1434k88 : fixed f1434 128 88=542352130420322 :=
  step p1434k80 (by decide +kernel : part f1434 128 80 8=25435854300494)

private theorem p1434k96 : fixed f1434 128 96=563041182988612 :=
  step p1434k88 (by decide +kernel : part f1434 128 88 8=20689052568290)

private theorem p1434k104 : fixed f1434 128 104=592705485314220 :=
  step p1434k96 (by decide +kernel : part f1434 128 96 8=29664302325608)

private theorem p1434k112 : fixed f1434 128 112=611121803320564 :=
  step p1434k104 (by decide +kernel : part f1434 128 104 8=18416318006344)

private theorem p1434k120 : fixed f1434 128 120=618347330711952 :=
  step p1434k112 (by decide +kernel : part f1434 128 112 8=7225527391388)

private theorem p1434k128 : fixed f1434 128 128=620107956493072 :=
  step p1434k120 (by decide +kernel : part f1434 128 120 8=1760625781120)

theorem n1434 : fixed (frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (2341/2500)) 128 128=620107956493072 := f1434_eq ▸ p1434k128

private def f1435 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (1288328187) 20000000), (Rat.mk' (16556740929) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3691303203) 5000000000)⟩

private theorem f1435_eq : frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (9313/10000)=f1435 := by decide +kernel

private theorem p1435k8 : fixed f1435 64 8=366052598820 :=
  step (rfl : fixed f1435 64 0=0) (by decide +kernel : part f1435 64 0 8=366052598820)

private theorem p1435k16 : fixed f1435 64 16=4127394718087 :=
  step p1435k8 (by decide +kernel : part f1435 64 8 8=3761342119267)

private theorem p1435k24 : fixed f1435 64 24=12610685846875 :=
  step p1435k16 (by decide +kernel : part f1435 64 16 8=8483291128788)

private theorem p1435k32 : fixed f1435 64 32=22670591169707 :=
  step p1435k24 (by decide +kernel : part f1435 64 24 8=10059905322832)

private theorem p1435k40 : fixed f1435 64 40=31152027086674 :=
  step p1435k32 (by decide +kernel : part f1435 64 32 8=8481435916967)

private theorem p1435k48 : fixed f1435 64 48=33727205635136 :=
  step p1435k40 (by decide +kernel : part f1435 64 40 8=2575178548462)

private theorem p1435k56 : fixed f1435 64 56=36624065673107 :=
  step p1435k48 (by decide +kernel : part f1435 64 48 8=2896860037971)

private theorem p1435k64 : fixed f1435 64 64=37133420974482 :=
  step p1435k56 (by decide +kernel : part f1435 64 56 8=509355301375)

theorem n1435 : fixed (frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (9313/10000)) 64 64=37133420974482 := f1435_eq ▸ p1435k64

private def f1436 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (135) 2), (Rat.mk' (1839637881) 20000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3691303203) 5000000000)⟩

private theorem f1436_eq : frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ (9313/10000)=f1436 := by decide +kernel

private theorem p1436k8 : fixed f1436 64 8=364015535488 :=
  step (rfl : fixed f1436 64 0=0) (by decide +kernel : part f1436 64 0 8=364015535488)

private theorem p1436k16 : fixed f1436 64 16=4036614019466 :=
  step p1436k8 (by decide +kernel : part f1436 64 8 8=3672598483978)

private theorem p1436k24 : fixed f1436 64 24=12060163301720 :=
  step p1436k16 (by decide +kernel : part f1436 64 16 8=8023549282254)

private theorem p1436k32 : fixed f1436 64 32=21193460957899 :=
  step p1436k24 (by decide +kernel : part f1436 64 24 8=9133297656179)

private theorem p1436k40 : fixed f1436 64 40=28554896426658 :=
  step p1436k32 (by decide +kernel : part f1436 64 32 8=7361435468759)

private theorem p1436k48 : fixed f1436 64 48=30598515725545 :=
  step p1436k40 (by decide +kernel : part f1436 64 40 8=2043619298887)

private theorem p1436k56 : fixed f1436 64 56=32847480406976 :=
  step p1436k48 (by decide +kernel : part f1436 64 48 8=2248964681431)

private theorem p1436k64 : fixed f1436 64 64=33207536967625 :=
  step p1436k56 (by decide +kernel : part f1436 64 56 8=360056560649)

theorem n1436 : fixed (frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ (9313/10000)) 64 64=33207536967625 := f1436_eq ▸ p1436k64

private def f1440 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (5518913643) 80000000), (Rat.mk' (4715980929) 50000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (690933789) 1250000000)⟩

private theorem f1440_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4693/5000)=f1440 := by decide +kernel

private theorem p1440k8 : fixed f1440 128 8=399964575526 :=
  step (rfl : fixed f1440 128 0=0) (by decide +kernel : part f1440 128 0 8=399964575526)

private theorem p1440k16 : fixed f1440 128 16=5904928608364 :=
  step p1440k8 (by decide +kernel : part f1440 128 8 8=5504964032838)

private theorem p1440k24 : fixed f1440 128 24=26147007183719 :=
  step p1440k16 (by decide +kernel : part f1440 128 16 8=20242078575355)

private theorem p1440k32 : fixed f1440 128 32=68845716676989 :=
  step p1440k24 (by decide +kernel : part f1440 128 24 8=42698709493270)

private theorem p1440k40 : fixed f1440 128 40=134121581867415 :=
  step p1440k32 (by decide +kernel : part f1440 128 32 8=65275865190426)

private theorem p1440k48 : fixed f1440 128 48=214183730334127 :=
  step p1440k40 (by decide +kernel : part f1440 128 40 8=80062148466712)

private theorem p1440k56 : fixed f1440 128 56=297411102400718 :=
  step p1440k48 (by decide +kernel : part f1440 128 48 8=83227372066591)

private theorem p1440k64 : fixed f1440 128 64=373175126956627 :=
  step p1440k56 (by decide +kernel : part f1440 128 56 8=75764024555909)

private theorem p1440k72 : fixed f1440 128 72=434626257791185 :=
  step p1440k64 (by decide +kernel : part f1440 128 64 8=61451130834558)

private theorem p1440k80 : fixed f1440 128 80=476842840343994 :=
  step p1440k72 (by decide +kernel : part f1440 128 72 8=42216582552809)

private theorem p1440k88 : fixed f1440 128 88=491564057535215 :=
  step p1440k80 (by decide +kernel : part f1440 128 80 8=14721217191221)

private theorem p1440k96 : fixed f1440 128 96=502814474970112 :=
  step p1440k88 (by decide +kernel : part f1440 128 88 8=11250417434897)

private theorem p1440k104 : fixed f1440 128 104=509268491197692 :=
  step p1440k96 (by decide +kernel : part f1440 128 96 8=6454016227580)

private theorem p1440k112 : fixed f1440 128 112=511266664272860 :=
  step p1440k104 (by decide +kernel : part f1440 128 104 8=1998173075168)

private theorem p1440k120 : fixed f1440 128 120=511668318429623 :=
  step p1440k112 (by decide +kernel : part f1440 128 112 8=401654156763)

private theorem p1440k128 : fixed f1440 128 128=511713727875930 :=
  step p1440k120 (by decide +kernel : part f1440 128 120 8=45409446307)

theorem n1440 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4693/5000)) 128 128=511713727875930 := f1440_eq ▸ p1440k128

private def f1441 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (5518913643) 80000000), (Rat.mk' (4715980929) 50000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1239147) 2000000)⟩

private theorem f1441_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (2331/2500)=f1441 := by decide +kernel

private theorem p1441k8 : fixed f1441 64 8=367814901263 :=
  step (rfl : fixed f1441 64 0=0) (by decide +kernel : part f1441 64 0 8=367814901263)

private theorem p1441k16 : fixed f1441 64 16=4174805609909 :=
  step p1441k8 (by decide +kernel : part f1441 64 8 8=3806990708646)

private theorem p1441k24 : fixed f1441 64 24=12720501011158 :=
  step p1441k16 (by decide +kernel : part f1441 64 16 8=8545695401249)

private theorem p1441k32 : fixed f1441 64 32=22223771306044 :=
  step p1441k24 (by decide +kernel : part f1441 64 24 8=9503270294886)

private theorem p1441k40 : fixed f1441 64 40=29077778040608 :=
  step p1441k32 (by decide +kernel : part f1441 64 32 8=6854006734564)

private theorem p1441k48 : fixed f1441 64 48=31098934642665 :=
  step p1441k40 (by decide +kernel : part f1441 64 40 8=2021156602057)

private theorem p1441k56 : fixed f1441 64 56=32103099468574 :=
  step p1441k48 (by decide +kernel : part f1441 64 48 8=1004164825909)

private theorem p1441k64 : fixed f1441 64 64=32182914830925 :=
  step p1441k56 (by decide +kernel : part f1441 64 56 8=79815362351)

theorem n1441 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (2331/2500)) 64 64=32182914830925 := f1441_eq ▸ p1441k64

private def f1442 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (49670222787) 640000000), (Rat.mk' (523997881) 5000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1239147) 2000000)⟩

private theorem f1442_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (2331/2500)=f1442 := by decide +kernel

private theorem p1442k8 : fixed f1442 64 8=368316250168 :=
  step (rfl : fixed f1442 64 0=0) (by decide +kernel : part f1442 64 0 8=368316250168)

private theorem p1442k16 : fixed f1442 64 16=4201567251030 :=
  step p1442k8 (by decide +kernel : part f1442 64 8 8=3833251000862)

private theorem p1442k24 : fixed f1442 64 24=12764024640834 :=
  step p1442k16 (by decide +kernel : part f1442 64 16 8=8562457389804)

private theorem p1442k32 : fixed f1442 64 32=21995595541504 :=
  step p1442k24 (by decide +kernel : part f1442 64 24 8=9231570900670)

private theorem p1442k40 : fixed f1442 64 40=27777659165799 :=
  step p1442k32 (by decide +kernel : part f1442 64 32 8=5782063624295)

private theorem p1442k48 : fixed f1442 64 48=28848464230936 :=
  step p1442k40 (by decide +kernel : part f1442 64 40 8=1070805065137)

private theorem p1442k56 : fixed f1442 64 56=29428372949931 :=
  step p1442k48 (by decide +kernel : part f1442 64 48 8=579908718995)

private theorem p1442k64 : fixed f1442 64 64=29457693464230 :=
  step p1442k56 (by decide +kernel : part f1442 64 56 8=29320514299)

theorem n1442 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (2331/2500)) 64 64=29457693464230 := f1442_eq ▸ p1442k64

private def f1443 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (5518913643) 80000000), (Rat.mk' (523997881) 5000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1882993203) 2500000000)⟩

private theorem f1443_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4603/5000)=f1443 := by decide +kernel

private theorem p1443k8 : fixed f1443 128 8=397246576572 :=
  step (rfl : fixed f1443 128 0=0) (by decide +kernel : part f1443 128 0 8=397246576572)

private theorem p1443k16 : fixed f1443 128 16=5740077745630 :=
  step p1443k8 (by decide +kernel : part f1443 128 8 8=5342831169058)

private theorem p1443k24 : fixed f1443 128 24=24608308903546 :=
  step p1443k16 (by decide +kernel : part f1443 128 16 8=18868231157916)

private theorem p1443k32 : fixed f1443 128 32=62405905339981 :=
  step p1443k24 (by decide +kernel : part f1443 128 24 8=37797596436435)

private theorem p1443k40 : fixed f1443 128 40=117361668652638 :=
  step p1443k32 (by decide +kernel : part f1443 128 32 8=54955763312657)

private theorem p1443k48 : fixed f1443 128 48=182526491192066 :=
  step p1443k40 (by decide +kernel : part f1443 128 40 8=65164822539428)

private theorem p1443k56 : fixed f1443 128 56=250264351362966 :=
  step p1443k48 (by decide +kernel : part f1443 128 48 8=67737860170900)

private theorem p1443k64 : fixed f1443 128 64=315203394021950 :=
  step p1443k56 (by decide +kernel : part f1443 128 56 8=64939042658984)

private theorem p1443k72 : fixed f1443 128 72=374580551562044 :=
  step p1443k64 (by decide +kernel : part f1443 128 64 8=59377157540094)

private theorem p1443k80 : fixed f1443 128 80=419233072510491 :=
  step p1443k72 (by decide +kernel : part f1443 128 72 8=44652520948447)

private theorem p1443k88 : fixed f1443 128 88=433954289701712 :=
  step p1443k80 (by decide +kernel : part f1443 128 80 8=14721217191221)

private theorem p1443k96 : fixed f1443 128 96=445877773463503 :=
  step p1443k88 (by decide +kernel : part f1443 128 88 8=11923483761791)

private theorem p1443k104 : fixed f1443 128 104=464436167646664 :=
  step p1443k96 (by decide +kernel : part f1443 128 96 8=18558394183161)

private theorem p1443k112 : fixed f1443 128 112=475858627255713 :=
  step p1443k104 (by decide +kernel : part f1443 128 104 8=11422459609049)

private theorem p1443k120 : fixed f1443 128 120=479742912895008 :=
  step p1443k112 (by decide +kernel : part f1443 128 112 8=3884285639295)

private theorem p1443k128 : fixed f1443 128 128=480496977598339 :=
  step p1443k120 (by decide +kernel : part f1443 128 120 8=754064703331)

theorem n1443 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4603/5000)) 128 128=480496977598339 := f1443_eq ▸ p1443k128

private def f1445 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (60) 1), (Rat.mk' (523997881) 5000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1445_eq : frame ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (8991/10000)=f1445 := by decide +kernel

private theorem p1445k8 : fixed f1445 64 8=359865956337 :=
  step (rfl : fixed f1445 64 0=0) (by decide +kernel : part f1445 64 0 8=359865956337)

private theorem p1445k16 : fixed f1445 64 16=3774707989321 :=
  step p1445k8 (by decide +kernel : part f1445 64 8 8=3414842032984)

private theorem p1445k24 : fixed f1445 64 24=9986575615364 :=
  step p1445k16 (by decide +kernel : part f1445 64 16 8=6211867626043)

private theorem p1445k32 : fixed f1445 64 32=14721580645032 :=
  step p1445k24 (by decide +kernel : part f1445 64 24 8=4735005029668)

private theorem p1445k40 : fixed f1445 64 40=16897360317255 :=
  step p1445k32 (by decide +kernel : part f1445 64 32 8=2175779672223)

private theorem p1445k48 : fixed f1445 64 48=17861807495062 :=
  step p1445k40 (by decide +kernel : part f1445 64 40 8=964447177807)

private theorem p1445k56 : fixed f1445 64 56=19127734106663 :=
  step p1445k48 (by decide +kernel : part f1445 64 48 8=1265926611601)

private theorem p1445k59 : fixed f1445 64 59=21460154930738 :=
  step p1445k56 (by decide +kernel : part f1445 64 56 3=2332420824075)

theorem n1445 : fixed (frame ⟨⟨(2/5),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (8991/10000)) 64 59=21460154930738 := f1445_eq ▸ p1445k59

private def f1450 : Frame := ⟨(Rat.mk' (20723) 50000), (Rat.mk' (60) 1), (Rat.mk' (3864984561) 50000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (2151181491) 2500000000)⟩

private theorem f1450_eq : frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (927/1000)=f1450 := by decide +kernel

private theorem p1450k8 : fixed f1450 128 8=396479962033 :=
  step (rfl : fixed f1450 128 0=0) (by decide +kernel : part f1450 128 0 8=396479962033)

private theorem p1450k16 : fixed f1450 128 16=5694848262143 :=
  step p1450k8 (by decide +kernel : part f1450 128 8 8=5298368300110)

private theorem p1450k24 : fixed f1450 128 24=24207922555073 :=
  step p1450k16 (by decide +kernel : part f1450 128 16 8=18513074292930)

private theorem p1450k32 : fixed f1450 128 32=60849749871130 :=
  step p1450k24 (by decide +kernel : part f1450 128 24 8=36641827316057)

private theorem p1450k40 : fixed f1450 128 40=113660680003085 :=
  step p1450k32 (by decide +kernel : part f1450 128 32 8=52810930131955)

private theorem p1450k48 : fixed f1450 128 48=176326754361518 :=
  step p1450k40 (by decide +kernel : part f1450 128 40 8=62666074358433)

private theorem p1450k56 : fixed f1450 128 56=242632926189670 :=
  step p1450k48 (by decide +kernel : part f1450 128 48 8=66306171828152)

private theorem p1450k64 : fixed f1450 128 64=309034953693538 :=
  step p1450k56 (by decide +kernel : part f1450 128 56 8=66402027503868)

private theorem p1450k72 : fixed f1450 128 72=374779916490557 :=
  step p1450k64 (by decide +kernel : part f1450 128 64 8=65744962797019)

private theorem p1450k80 : fixed f1450 128 80=435440616695749 :=
  step p1450k72 (by decide +kernel : part f1450 128 72 8=60660700205192)

private theorem p1450k88 : fixed f1450 128 88=460876470996243 :=
  step p1450k80 (by decide +kernel : part f1450 128 80 8=25435854300494)

private theorem p1450k96 : fixed f1450 128 96=481565523564533 :=
  step p1450k88 (by decide +kernel : part f1450 128 88 8=20689052568290)

private theorem p1450k104 : fixed f1450 128 104=518150450259140 :=
  step p1450k96 (by decide +kernel : part f1450 128 96 8=36584926694607)

private theorem p1450k112 : fixed f1450 128 112=564771541455818 :=
  step p1450k104 (by decide +kernel : part f1450 128 104 8=46621091196678)

private theorem p1450k120 : fixed f1450 128 120=590734186568271 :=
  step p1450k112 (by decide +kernel : part f1450 128 112 8=25962645112453)

private theorem p1450k127 : fixed f1450 128 127=598902003685483 :=
  step p1450k120 (by decide +kernel : part f1450 128 120 7=8167817117212)

theorem n1450 : fixed (frame ⟨⟨(2/5),(20723/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (927/1000)) 128 127=598902003685483 := f1450_eq ▸ p1450k127

private def f1451 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (1288328187) 20000000), (Rat.mk' (16556740929) 200000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4346315547) 5000000000)⟩

private theorem f1451_eq : frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (4607/5000)=f1451 := by decide +kernel

private theorem p1451k8 : fixed f1451 64 8=357187764304 :=
  step (rfl : fixed f1451 64 0=0) (by decide +kernel : part f1451 64 0 8=357187764304)

private theorem p1451k16 : fixed f1451 64 16=3768560058998 :=
  step p1451k8 (by decide +kernel : part f1451 64 8 8=3411372294694)

private theorem p1451k24 : fixed f1451 64 24=10750331141404 :=
  step p1451k16 (by decide +kernel : part f1451 64 16 8=6981771082406)

private theorem p1451k32 : fixed f1451 64 32=18672718664508 :=
  step p1451k24 (by decide +kernel : part f1451 64 24 8=7922387523104)

private theorem p1451k40 : fixed f1451 64 40=26167828196054 :=
  step p1451k32 (by decide +kernel : part f1451 64 32 8=7495109531546)

private theorem p1451k48 : fixed f1451 64 48=28743006744516 :=
  step p1451k40 (by decide +kernel : part f1451 64 40 8=2575178548462)

private theorem p1451k56 : fixed f1451 64 56=33940677354330 :=
  step p1451k48 (by decide +kernel : part f1451 64 48 8=5197670609814)

private theorem p1451k64 : fixed f1451 64 64=36065716097383 :=
  step p1451k56 (by decide +kernel : part f1451 64 56 8=2125038743053)

theorem n1451 : fixed (frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (4607/5000)) 64 64=36065716097383 := f1451_eq ▸ p1451k64

private def f1452 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (135) 2), (Rat.mk' (1839637881) 20000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4346315547) 5000000000)⟩

private theorem f1452_eq : frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (4607/5000)=f1452 := by decide +kernel

private theorem p1452k8 : fixed f1452 64 8=354793300156 :=
  step (rfl : fixed f1452 64 0=0) (by decide +kernel : part f1452 64 0 8=354793300156)

private theorem p1452k16 : fixed f1452 64 16=3670931506668 :=
  step p1452k8 (by decide +kernel : part f1452 64 8 8=3316138206512)

private theorem p1452k24 : fixed f1452 64 24=10215317755710 :=
  step p1452k16 (by decide +kernel : part f1452 64 16 8=6544386249042)

private theorem p1452k32 : fixed f1452 64 32=17325970243550 :=
  step p1452k24 (by decide +kernel : part f1452 64 24 8=7110652487840)

private theorem p1452k40 : fixed f1452 64 40=23785866188549 :=
  step p1452k32 (by decide +kernel : part f1452 64 32 8=6459895944999)

private theorem p1452k48 : fixed f1452 64 48=25829485487436 :=
  step p1452k40 (by decide +kernel : part f1452 64 40 8=2043619298887)

private theorem p1452k56 : fixed f1452 64 56=29962862076969 :=
  step p1452k48 (by decide +kernel : part f1452 64 48 8=4133376589533)

private theorem p1452k64 : fixed f1452 64 64=31560826079049 :=
  step p1452k56 (by decide +kernel : part f1452 64 56 8=1597964002080)

theorem n1452 : fixed (frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (4607/5000)) 64 64=31560826079049 := f1452_eq ▸ p1452k64

private def f1454 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (60) 1), (Rat.mk' (57028774311) 640000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1454_eq : frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (114/125)=f1454 := by decide +kernel

private theorem p1454k8 : fixed f1454 64 8=352520883041 :=
  step (rfl : fixed f1454 64 0=0) (by decide +kernel : part f1454 64 0 8=352520883041)

private theorem p1454k16 : fixed f1454 64 16=3596622232552 :=
  step p1454k8 (by decide +kernel : part f1454 64 8 8=3244101349511)

private theorem p1454k24 : fixed f1454 64 24=9988110096170 :=
  step p1454k16 (by decide +kernel : part f1454 64 16 8=6391487863618)

private theorem p1454k32 : fixed f1454 64 32=17394617142238 :=
  step p1454k24 (by decide +kernel : part f1454 64 24 8=7406507046068)

private theorem p1454k40 : fixed f1454 64 40=25711138083305 :=
  step p1454k32 (by decide +kernel : part f1454 64 32 8=8316520941067)

private theorem p1454k48 : fixed f1454 64 48=29299534339044 :=
  step p1454k40 (by decide +kernel : part f1454 64 40 8=3588396255739)

private theorem p1454k53 : fixed f1454 64 53=33562646216652 :=
  step p1454k48 (by decide +kernel : part f1454 64 48 5=4263111877608)

theorem n1454 : fixed (frame ⟨⟨(2/5),(42891/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (114/125)) 64 53=33562646216652 := f1454_eq ▸ p1454k53

private def f1457 : Frame := ⟨(Rat.mk' (20723) 50000), (Rat.mk' (62) 1), (Rat.mk' (3864984561) 50000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (495061) 500000)⟩

private theorem f1457_eq : frame ⟨⟨(2/5),(20723/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (9181/10000)=f1457 := by decide +kernel

private theorem p1457k8 : fixed f1457 128 8=393605833424 :=
  step (rfl : fixed f1457 128 0=0) (by decide +kernel : part f1457 128 0 8=393605833424)

private theorem p1457k16 : fixed f1457 128 16=5523246767038 :=
  step p1457k8 (by decide +kernel : part f1457 128 8 8=5129640933614)

private theorem p1457k24 : fixed f1457 128 24=22657006867433 :=
  step p1457k16 (by decide +kernel : part f1457 128 16 8=17133760100395)

private theorem p1457k32 : fixed f1457 128 32=54578618419080 :=
  step p1457k24 (by decide +kernel : part f1457 128 24 8=31921611551647)

private theorem p1457k40 : fixed f1457 128 40=97599859132672 :=
  step p1457k32 (by decide +kernel : part f1457 128 32 8=43021240713592)

private theorem p1457k48 : fixed f1457 128 48=145575428951488 :=
  step p1457k40 (by decide +kernel : part f1457 128 40 8=47975569818816)

private theorem p1457k56 : fixed f1457 128 56=194189358107480 :=
  step p1457k48 (by decide +kernel : part f1457 128 48 8=48613929155992)

private theorem p1457k64 : fixed f1457 128 64=242413467795112 :=
  step p1457k56 (by decide +kernel : part f1457 128 56 8=48224109687632)

private theorem p1457k72 : fixed f1457 128 72=292030418750658 :=
  step p1457k64 (by decide +kernel : part f1457 128 64 8=49616950955546)

private theorem p1457k80 : fixed f1457 128 80=342752320168143 :=
  step p1457k72 (by decide +kernel : part f1457 128 72 8=50721901417485)

private theorem p1457k88 : fixed f1457 128 88=364702942726176 :=
  step p1457k80 (by decide +kernel : part f1457 128 80 8=21950622558033)

private theorem p1457k96 : fixed f1457 128 96=382201101921911 :=
  step p1457k88 (by decide +kernel : part f1457 128 88 8=17498159195735)

private theorem p1457k104 : fixed f1457 128 104=413429740346665 :=
  step p1457k96 (by decide +kernel : part f1457 128 96 8=31228638424754)

private theorem p1457k112 : fixed f1457 128 112=493310630101611 :=
  step p1457k104 (by decide +kernel : part f1457 128 104 8=79880889754946)

private theorem p1457k120 : fixed f1457 128 120=576881617039150 :=
  step p1457k112 (by decide +kernel : part f1457 128 112 8=83570986937539)

private theorem p1457k123 : fixed f1457 128 123=597712168972964 :=
  step p1457k120 (by decide +kernel : part f1457 128 120 3=20830551933814)

theorem n1457 : fixed (frame ⟨⟨(2/5),(20723/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (9181/10000)) 128 123=597712168972964 := f1457_eq ▸ p1457k123

private def f1458 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (13312724599) 200000000), (Rat.mk' (16556740929) 200000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1458_eq : frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (114/125)=f1458 := by decide +kernel

private theorem p1458k8 : fixed f1458 64 8=346656156496 :=
  step (rfl : fixed f1458 64 0=0) (by decide +kernel : part f1458 64 0 8=346656156496)

private theorem p1458k16 : fixed f1458 64 16=3372112815397 :=
  step p1458k8 (by decide +kernel : part f1458 64 8 8=3025456658901)

private theorem p1458k24 : fixed f1458 64 24=8834795985461 :=
  step p1458k16 (by decide +kernel : part f1458 64 16 8=5462683170064)

private theorem p1458k32 : fixed f1458 64 32=14575321191717 :=
  step p1458k24 (by decide +kernel : part f1458 64 24 8=5740525206256)

private theorem p1458k40 : fixed f1458 64 40=20550574786648 :=
  step p1458k32 (by decide +kernel : part f1458 64 32 8=5975253594931)

private theorem p1458k48 : fixed f1458 64 48=22742739051990 :=
  step p1458k40 (by decide +kernel : part f1458 64 40 8=2192164265342)

private theorem p1458k56 : fixed f1458 64 56=29684655701121 :=
  step p1458k48 (by decide +kernel : part f1458 64 48 8=6941916649131)

private theorem p1458k60 : fixed f1458 64 60=35464449343392 :=
  step p1458k56 (by decide +kernel : part f1458 64 56 4=5779793642271)

theorem n1458 : fixed (frame ⟨⟨(20723/50000),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (114/125)) 64 60=35464449343392 := f1458_eq ▸ p1458k60

private def f1459 : Frame := ⟨(Rat.mk' (42891) 100000), (Rat.mk' (279) 4), (Rat.mk' (1839637881) 20000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1459_eq : frame ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (114/125)=f1459 := by decide +kernel

private theorem p1459k8 : fixed f1459 64 8=343850395451 :=
  step (rfl : fixed f1459 64 0=0) (by decide +kernel : part f1459 64 0 8=343850395451)

private theorem p1459k16 : fixed f1459 64 16=3269032519535 :=
  step p1459k8 (by decide +kernel : part f1459 64 8 8=2925182124084)

private theorem p1459k24 : fixed f1459 64 24=8332393390222 :=
  step p1459k16 (by decide +kernel : part f1459 64 16 8=5063360870687)

private theorem p1459k32 : fixed f1459 64 32=13406346180186 :=
  step p1459k24 (by decide +kernel : part f1459 64 24 8=5073952789964)

private theorem p1459k40 : fixed f1459 64 40=18496781431066 :=
  step p1459k32 (by decide +kernel : part f1459 64 32 8=5090435250880)

private theorem p1459k48 : fixed f1459 64 48=20223576334304 :=
  step p1459k40 (by decide +kernel : part f1459 64 40 8=1726794903238)

private theorem p1459k56 : fixed f1459 64 56=25837812861839 :=
  step p1459k48 (by decide +kernel : part f1459 64 48 8=5614236527535)

private theorem p1459k61 : fixed f1459 64 61=31287555579456 :=
  step p1459k56 (by decide +kernel : part f1459 64 56 5=5449742717617)

theorem n1459 : fixed (frame ⟨⟨(2/5),(42891/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (114/125)) 64 61=31287555579456 := f1459_eq ▸ p1459k61

private def f1461 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (5518913643) 80000000), (Rat.mk' (523997881) 5000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (2217125547) 2500000000)⟩

private theorem f1461_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1137/1250)=f1461 := by decide +kernel

private theorem p1461k8 : fixed f1461 128 8=394538296339 :=
  step (rfl : fixed f1461 128 0=0) (by decide +kernel : part f1461 128 0 8=394538296339)

private theorem p1461k16 : fixed f1461 128 16=5577570455808 :=
  step p1461k8 (by decide +kernel : part f1461 128 8 8=5183032159469)

private theorem p1461k24 : fixed f1461 128 24=23131131242756 :=
  step p1461k16 (by decide +kernel : part f1461 128 16 8=17553560786948)

private theorem p1461k32 : fixed f1461 128 32=56408412651056 :=
  step p1461k24 (by decide +kernel : part f1461 128 24 8=33277281408300)

private theorem p1461k40 : fixed f1461 128 40=102016468953679 :=
  step p1461k32 (by decide +kernel : part f1461 128 32 8=45608056302623)

private theorem p1461k48 : fixed f1461 128 48=153422604568783 :=
  step p1461k40 (by decide +kernel : part f1461 128 40 8=51406135615104)

private theorem p1461k56 : fixed f1461 128 56=205385589645717 :=
  step p1461k48 (by decide +kernel : part f1461 128 48 8=51962985076934)

private theorem p1461k64 : fixed f1461 128 64=255704799251668 :=
  step p1461k56 (by decide +kernel : part f1461 128 56 8=50319209605951)

private theorem p1461k72 : fixed f1461 128 72=304665163548292 :=
  step p1461k64 (by decide +kernel : part f1461 128 64 8=48960364296624)

private theorem p1461k80 : fixed f1461 128 80=346951928904498 :=
  step p1461k72 (by decide +kernel : part f1461 128 72 8=42286765356206)

private theorem p1461k88 : fixed f1461 128 88=361673146095719 :=
  step p1461k80 (by decide +kernel : part f1461 128 80 8=14721217191221)

private theorem p1461k96 : fixed f1461 128 96=373596629857510 :=
  step p1461k88 (by decide +kernel : part f1461 128 88 8=11923483761791)

private theorem p1461k104 : fixed f1461 128 104=395532122105021 :=
  step p1461k96 (by decide +kernel : part f1461 128 96 8=21935492247511)

private theorem p1461k112 : fixed f1461 128 112=428102977882571 :=
  step p1461k104 (by decide +kernel : part f1461 128 104 8=32570855777550)

private theorem p1461k120 : fixed f1461 128 120=444119212104463 :=
  step p1461k112 (by decide +kernel : part f1461 128 112 8=16016234221892)

private theorem p1461k127 : fixed f1461 128 127=448186702191303 :=
  step p1461k120 (by decide +kernel : part f1461 128 120 7=4067490086840)

theorem n1461 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1137/1250)) 128 127=448186702191303 := f1461_eq ▸ p1461k127

end Borcea.HighDrift.Light.Medium400
