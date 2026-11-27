import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2470 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1831375) 8192), (Rat.mk' (10969499883) 25000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2470_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2893/5000)=f2470 := by decide +kernel

private theorem p2470k8 : fixed f2470 128 8=379256350860 :=
  step (rfl : fixed f2470 128 0=0) (by decide +kernel : part f2470 128 0 8=379256350860)

private theorem p2470k16 : fixed f2470 128 16=4740011001539 :=
  step p2470k8 (by decide +kernel : part f2470 128 8 8=4360754650679)

private theorem p2470k24 : fixed f2470 128 24=16507705839749 :=
  step p2470k16 (by decide +kernel : part f2470 128 16 8=11767694838210)

private theorem p2470k32 : fixed f2470 128 32=33448419329216 :=
  step p2470k24 (by decide +kernel : part f2470 128 24 8=16940713489467)

private theorem p2470k40 : fixed f2470 128 40=51615813887201 :=
  step p2470k32 (by decide +kernel : part f2470 128 32 8=18167394557985)

private theorem p2470k48 : fixed f2470 128 48=69695116550702 :=
  step p2470k40 (by decide +kernel : part f2470 128 40 8=18079302663501)

private theorem p2470k56 : fixed f2470 128 56=89352800911740 :=
  step p2470k48 (by decide +kernel : part f2470 128 48 8=19657684361038)

private theorem p2470k64 : fixed f2470 128 64=105080063018719 :=
  step p2470k56 (by decide +kernel : part f2470 128 56 8=15727262106979)

private theorem p2470k72 : fixed f2470 128 72=108057288615206 :=
  step p2470k64 (by decide +kernel : part f2470 128 64 8=2977225596487)

private theorem p2470k80 : fixed f2470 128 80=108328370304257 :=
  step p2470k72 (by decide +kernel : part f2470 128 72 8=271081689051)

private theorem p2470k88 : fixed f2470 128 88=108359821111082 :=
  step p2470k80 (by decide +kernel : part f2470 128 80 8=31450806825)

private theorem p2470k96 : fixed f2470 128 96=108402956462460 :=
  step p2470k88 (by decide +kernel : part f2470 128 88 8=43135351378)

private theorem p2470k104 : fixed f2470 128 104=108519970071660 :=
  step p2470k96 (by decide +kernel : part f2470 128 96 8=117013609200)

private theorem p2470k112 : fixed f2470 128 112=109407637262871 :=
  step p2470k104 (by decide +kernel : part f2470 128 104 8=887667191211)

private theorem p2470k115 : fixed f2470 128 115=109829989541532 :=
  step p2470k112 (by decide +kernel : part f2470 128 112 3=422352278661)

theorem n2470 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2893/5000)) 128 115=109829989541532 := f2470_eq ▸ p2470k115

private def f2471 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1831375) 8192), (Rat.mk' (10969499883) 25000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2471_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)=f2471 := by decide +kernel

private theorem p2471k8 : fixed f2471 32 8=87460718545 :=
  step (rfl : fixed f2471 32 0=0) (by decide +kernel : part f2471 32 0 8=87460718545)

private theorem p2471k16 : fixed f2471 32 16=135489231231 :=
  step p2471k8 (by decide +kernel : part f2471 32 8 8=48028512686)

private theorem p2471k24 : fixed f2471 32 24=148726075581 :=
  step p2471k16 (by decide +kernel : part f2471 32 16 8=13236844350)

private theorem p2471k29 : fixed f2471 32 29=208481430678 :=
  step p2471k24 (by decide +kernel : part f2471 32 24 5=59755355097)

theorem n2471 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)) 32 29=208481430678 := f2471_eq ▸ p2471k29

private def f2475 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1093293488339) 5000000000), (Rat.mk' (14045) 32), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1581) 1600)⟩

private theorem f2475_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1393/2500)=f2475 := by decide +kernel

private theorem p2475k8 : fixed f2475 128 8=380046251273 :=
  step (rfl : fixed f2475 128 0=0) (by decide +kernel : part f2475 128 0 8=380046251273)

private theorem p2475k16 : fixed f2475 128 16=4774784458542 :=
  step p2475k8 (by decide +kernel : part f2475 128 8 8=4394738207269)

private theorem p2475k24 : fixed f2475 128 24=16699334725532 :=
  step p2475k16 (by decide +kernel : part f2475 128 16 8=11924550266990)

private theorem p2475k32 : fixed f2475 128 32=33820961727531 :=
  step p2475k24 (by decide +kernel : part f2475 128 24 8=17121627001999)

private theorem p2475k40 : fixed f2475 128 40=51757608846398 :=
  step p2475k32 (by decide +kernel : part f2475 128 32 8=17936647118867)

private theorem p2475k48 : fixed f2475 128 48=68583995721966 :=
  step p2475k40 (by decide +kernel : part f2475 128 40 8=16826386875568)

private theorem p2475k56 : fixed f2475 128 56=84990037937065 :=
  step p2475k48 (by decide +kernel : part f2475 128 48 8=16406042215099)

private theorem p2475k64 : fixed f2475 128 64=100497088854350 :=
  step p2475k56 (by decide +kernel : part f2475 128 56 8=15507050917285)

private theorem p2475k72 : fixed f2475 128 72=104591526116477 :=
  step p2475k64 (by decide +kernel : part f2475 128 64 8=4094437262127)

private theorem p2475k80 : fixed f2475 128 80=105036189893358 :=
  step p2475k72 (by decide +kernel : part f2475 128 72 8=444663776881)

private theorem p2475k88 : fixed f2475 128 88=105115877574059 :=
  step p2475k80 (by decide +kernel : part f2475 128 80 8=79687680701)

private theorem p2475k96 : fixed f2475 128 96=105223718033323 :=
  step p2475k88 (by decide +kernel : part f2475 128 88 8=107840459264)

private theorem p2475k104 : fixed f2475 128 104=105481785361966 :=
  step p2475k96 (by decide +kernel : part f2475 128 96 8=258067328643)

private theorem p2475k112 : fixed f2475 128 112=107059250288700 :=
  step p2475k104 (by decide +kernel : part f2475 128 104 8=1577464926734)

private theorem p2475k116 : fixed f2475 128 116=112807850501262 :=
  step p2475k112 (by decide +kernel : part f2475 128 112 4=5748600212562)

theorem n2475 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1393/2500)) 128 116=112807850501262 := f2475_eq ▸ p2475k116

private def f2476 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1093293488339) 5000000000), (Rat.mk' (14045) 32), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2476_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (539/1000)=f2476 := by decide +kernel

private theorem p2476k8 : fixed f2476 32 8=118724596271 :=
  step (rfl : fixed f2476 32 0=0) (by decide +kernel : part f2476 32 0 8=118724596271)

private theorem p2476k16 : fixed f2476 32 16=303618234971 :=
  step p2476k8 (by decide +kernel : part f2476 32 8 8=184893638700)

private theorem p2476k24 : fixed f2476 32 24=338531715312 :=
  step p2476k16 (by decide +kernel : part f2476 32 16 8=34913480341)

private theorem p2476k29 : fixed f2476 32 29=435829743546 :=
  step p2476k24 (by decide +kernel : part f2476 32 24 5=97298028234)

theorem n2476 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (539/1000)) 32 29=435829743546 := f2476_eq ▸ p2476k29

private def f2477 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1093293488339) 4000000000), (Rat.mk' (8427) 16), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2477_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (539/1000)=f2477 := by decide +kernel

private theorem p2477k8 : fixed f2477 64 8=286094465093 :=
  step (rfl : fixed f2477 64 0=0) (by decide +kernel : part f2477 64 0 8=286094465093)

private theorem p2477k16 : fixed f2477 64 16=1778460974727 :=
  step p2477k8 (by decide +kernel : part f2477 64 8 8=1492366509634)

private theorem p2477k24 : fixed f2477 64 24=3416996998997 :=
  step p2477k16 (by decide +kernel : part f2477 64 16 8=1638536024270)

private theorem p2477k32 : fixed f2477 64 32=5037497379440 :=
  step p2477k24 (by decide +kernel : part f2477 64 24 8=1620500380443)

private theorem p2477k40 : fixed f2477 64 40=5120464922814 :=
  step p2477k32 (by decide +kernel : part f2477 64 32 8=82967543374)

private theorem p2477k48 : fixed f2477 64 48=5121853956752 :=
  step p2477k40 (by decide +kernel : part f2477 64 40 8=1389033938)

private theorem p2477k56 : fixed f2477 64 56=5145336821567 :=
  step p2477k48 (by decide +kernel : part f2477 64 48 8=23482864815)

private theorem p2477k58 : fixed f2477 64 58=5248935108287 :=
  step p2477k56 (by decide +kernel : part f2477 64 56 2=103598286720)

theorem n2477 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (539/1000)) 64 58=5248935108287 := f2477_eq ▸ p2477k58

private def f2478 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1093293488339) 5000000000), (Rat.mk' (8427) 16), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2478_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)=f2478 := by decide +kernel

private theorem p2478k8 : fixed f2478 32 8=90516745090 :=
  step (rfl : fixed f2478 32 0=0) (by decide +kernel : part f2478 32 0 8=90516745090)

private theorem p2478k16 : fixed f2478 32 16=144429109886 :=
  step p2478k8 (by decide +kernel : part f2478 32 8 8=53912364796)

private theorem p2478k24 : fixed f2478 32 24=163712835397 :=
  step p2478k16 (by decide +kernel : part f2478 32 16 8=19283725511)

private theorem p2478k29 : fixed f2478 32 29=261010863631 :=
  step p2478k24 (by decide +kernel : part f2478 32 24 5=97298028234)

theorem n2478 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)) 32 29=261010863631 := f2478_eq ▸ p2478k29

private def f2490 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (4270617) 25600), (Rat.mk' (66971680783) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2490_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)=f2490 := by decide +kernel

private theorem p2490k8 : fixed f2490 128 8=386719283325 :=
  step (rfl : fixed f2490 128 0=0) (by decide +kernel : part f2490 128 0 8=386719283325)

private theorem p2490k16 : fixed f2490 128 16=5125562283027 :=
  step p2490k8 (by decide +kernel : part f2490 128 8 8=4738842999702)

private theorem p2490k24 : fixed f2490 128 24=19280389288613 :=
  step p2490k16 (by decide +kernel : part f2490 128 16 8=14154827005586)

private theorem p2490k32 : fixed f2490 128 32=41930493196267 :=
  step p2490k24 (by decide +kernel : part f2490 128 24 8=22650103907654)

private theorem p2490k40 : fixed f2490 128 40=67602278339828 :=
  step p2490k32 (by decide +kernel : part f2490 128 32 8=25671785143561)

private theorem p2490k48 : fixed f2490 128 48=91719469076559 :=
  step p2490k40 (by decide +kernel : part f2490 128 40 8=24117190736731)

private theorem p2490k56 : fixed f2490 128 56=112695758804354 :=
  step p2490k48 (by decide +kernel : part f2490 128 48 8=20976289727795)

private theorem p2490k64 : fixed f2490 128 64=130853042532372 :=
  step p2490k56 (by decide +kernel : part f2490 128 56 8=18157283728018)

private theorem p2490k72 : fixed f2490 128 72=140702634191523 :=
  step p2490k64 (by decide +kernel : part f2490 128 64 8=9849591659151)

private theorem p2490k80 : fixed f2490 128 80=142198628553421 :=
  step p2490k72 (by decide +kernel : part f2490 128 72 8=1495994361898)

private theorem p2490k88 : fixed f2490 128 88=142397686674136 :=
  step p2490k80 (by decide +kernel : part f2490 128 80 8=199058120715)

private theorem p2490k96 : fixed f2490 128 96=142633338681424 :=
  step p2490k88 (by decide +kernel : part f2490 128 88 8=235652007288)

private theorem p2490k104 : fixed f2490 128 104=143288606319732 :=
  step p2490k96 (by decide +kernel : part f2490 128 96 8=655267638308)

private theorem p2490k112 : fixed f2490 128 112=144191369214666 :=
  step p2490k104 (by decide +kernel : part f2490 128 104 8=902762894934)

theorem n2490 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)) 128 112=144191369214666 := f2490_eq ▸ p2490k112

private def f2491 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (4270617) 25600), (Rat.mk' (66971680783) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2491_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)=f2491 := by decide +kernel

private theorem p2491k8 : fixed f2491 64 8=308311070442 :=
  step (rfl : fixed f2491 64 0=0) (by decide +kernel : part f2491 64 0 8=308311070442)

private theorem p2491k16 : fixed f2491 64 16=2238088923063 :=
  step p2491k8 (by decide +kernel : part f2491 64 8 8=1929777852621)

private theorem p2491k24 : fixed f2491 64 24=4513081332522 :=
  step p2491k16 (by decide +kernel : part f2491 64 16 8=2274992409459)

private theorem p2491k32 : fixed f2491 64 32=6505066028381 :=
  step p2491k24 (by decide +kernel : part f2491 64 24 8=1991984695859)

private theorem p2491k40 : fixed f2491 64 40=7325067708184 :=
  step p2491k32 (by decide +kernel : part f2491 64 32 8=820001679803)

private theorem p2491k48 : fixed f2491 64 48=7366286378691 :=
  step p2491k40 (by decide +kernel : part f2491 64 40 8=41218670507)

private theorem p2491k56 : fixed f2491 64 56=7748009570777 :=
  step p2491k48 (by decide +kernel : part f2491 64 48 8=381723192086)

theorem n2491 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)) 64 56=7748009570777 := f2491_eq ▸ p2491k56

private def f2496 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (8581942523193) 40000000000), (Rat.mk' (214375) 512), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2496_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)=f2496 := by decide +kernel

private theorem p2496k8 : fixed f2496 64 8=308733214313 :=
  step (rfl : fixed f2496 64 0=0) (by decide +kernel : part f2496 64 0 8=308733214313)

private theorem p2496k16 : fixed f2496 64 16=2280041128414 :=
  step p2496k8 (by decide +kernel : part f2496 64 8 8=1971307914101)

private theorem p2496k24 : fixed f2496 64 24=4834896476096 :=
  step p2496k16 (by decide +kernel : part f2496 64 16 8=2554855347682)

private theorem p2496k32 : fixed f2496 64 32=7279322048054 :=
  step p2496k24 (by decide +kernel : part f2496 64 24 8=2444425571958)

private theorem p2496k40 : fixed f2496 64 40=7540758238888 :=
  step p2496k32 (by decide +kernel : part f2496 64 32 8=261436190834)

private theorem p2496k48 : fixed f2496 64 48=7546757776224 :=
  step p2496k40 (by decide +kernel : part f2496 64 40 8=5999537336)

private theorem p2496k56 : fixed f2496 64 56=7626407838315 :=
  step p2496k48 (by decide +kernel : part f2496 64 48 8=79650062091)

private theorem p2496k57 : fixed f2496 64 57=7636558692160 :=
  step p2496k56 (by decide +kernel : part f2496 64 56 1=10150853845)

theorem n2496 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)) 64 57=7636558692160 := f2496_eq ▸ p2496k57

private def f2500 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1098825) 4096), (Rat.mk' (19663) 32), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2500_eq : frame ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)=f2500 := by decide +kernel

private theorem p2500k8 : fixed f2500 128 8=373360189593 :=
  step (rfl : fixed f2500 128 0=0) (by decide +kernel : part f2500 128 0 8=373360189593)

private theorem p2500k16 : fixed f2500 128 16=4444515951753 :=
  step p2500k8 (by decide +kernel : part f2500 128 8 8=4071155762160)

private theorem p2500k24 : fixed f2500 128 24=14458502480310 :=
  step p2500k16 (by decide +kernel : part f2500 128 16 8=10013986528557)

private theorem p2500k32 : fixed f2500 128 32=27312029554707 :=
  step p2500k24 (by decide +kernel : part f2500 128 24 8=12853527074397)

private theorem p2500k40 : fixed f2500 128 40=39791334117846 :=
  step p2500k32 (by decide +kernel : part f2500 128 32 8=12479304563139)

private theorem p2500k48 : fixed f2500 128 48=52090654113844 :=
  step p2500k40 (by decide +kernel : part f2500 128 40 8=12299319995998)

private theorem p2500k56 : fixed f2500 128 56=68560732591488 :=
  step p2500k48 (by decide +kernel : part f2500 128 48 8=16470078477644)

private theorem p2500k64 : fixed f2500 128 64=77257139123552 :=
  step p2500k56 (by decide +kernel : part f2500 128 56 8=8696406532064)

private theorem p2500k72 : fixed f2500 128 72=78380911897814 :=
  step p2500k64 (by decide +kernel : part f2500 128 64 8=1123772774262)

private theorem p2500k80 : fixed f2500 128 80=78449161060327 :=
  step p2500k72 (by decide +kernel : part f2500 128 72 8=68249162513)

private theorem p2500k88 : fixed f2500 128 88=78455963195065 :=
  step p2500k80 (by decide +kernel : part f2500 128 80 8=6802134738)

private theorem p2500k96 : fixed f2500 128 96=78464762246442 :=
  step p2500k88 (by decide +kernel : part f2500 128 88 8=8799051377)

private theorem p2500k104 : fixed f2500 128 104=78489149233611 :=
  step p2500k96 (by decide +kernel : part f2500 128 96 8=24386987169)

private theorem p2500k112 : fixed f2500 128 112=78731217837408 :=
  step p2500k104 (by decide +kernel : part f2500 128 104 8=242068603797)

private theorem p2500k116 : fixed f2500 128 116=79908399222075 :=
  step p2500k112 (by decide +kernel : part f2500 128 112 4=1177181384667)

theorem n2500 : fixed (frame ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)) 128 116=79908399222075 := f2500_eq ▸ p2500k116

private def f2506 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (9964773) 51200), (Rat.mk' (9567382969) 25000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2506_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)=f2506 := by decide +kernel

private theorem p2506k8 : fixed f2506 128 8=382931300680 :=
  step (rfl : fixed f2506 128 0=0) (by decide +kernel : part f2506 128 0 8=382931300680)

private theorem p2506k16 : fixed f2506 128 16=4925023838027 :=
  step p2506k8 (by decide +kernel : part f2506 128 8 8=4542092537347)

private theorem p2506k24 : fixed f2506 128 24=17783616666726 :=
  step p2506k16 (by decide +kernel : part f2506 128 16 8=12858592828699)

private theorem p2506k32 : fixed f2506 128 32=37156251054747 :=
  step p2506k24 (by decide +kernel : part f2506 128 24 8=19372634388021)

private theorem p2506k40 : fixed f2506 128 40=58180370286502 :=
  step p2506k32 (by decide +kernel : part f2506 128 32 8=21024119231755)

private theorem p2506k48 : fixed f2506 128 48=77962405108287 :=
  step p2506k40 (by decide +kernel : part f2506 128 40 8=19782034821785)

private theorem p2506k56 : fixed f2506 128 56=96479335463581 :=
  step p2506k48 (by decide +kernel : part f2506 128 48 8=18516930355294)

private theorem p2506k64 : fixed f2506 128 64=113234833805968 :=
  step p2506k56 (by decide +kernel : part f2506 128 56 8=16755498342387)

private theorem p2506k72 : fixed f2506 128 72=117769663321771 :=
  step p2506k64 (by decide +kernel : part f2506 128 64 8=4534829515803)

private theorem p2506k80 : fixed f2506 128 80=118239528937944 :=
  step p2506k72 (by decide +kernel : part f2506 128 72 8=469865616173)

private theorem p2506k88 : fixed f2506 128 88=118279614775178 :=
  step p2506k80 (by decide +kernel : part f2506 128 80 8=40085837234)

private theorem p2506k96 : fixed f2506 128 96=118324661701803 :=
  step p2506k88 (by decide +kernel : part f2506 128 88 8=45046926625)

private theorem p2506k104 : fixed f2506 128 104=118462838258098 :=
  step p2506k96 (by decide +kernel : part f2506 128 96 8=138176556295)

private theorem p2506k112 : fixed f2506 128 112=119362993344073 :=
  step p2506k104 (by decide +kernel : part f2506 128 104 8=900155085975)

private theorem p2506k120 : fixed f2506 128 120=119510336146301 :=
  step p2506k112 (by decide +kernel : part f2506 128 112 8=147342802228)

private theorem p2506k127 : fixed f2506 128 127=119511787277735 :=
  step p2506k120 (by decide +kernel : part f2506 128 120 7=1451131434)

theorem n2506 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)) 128 127=119511787277735 := f2506_eq ▸ p2506k127

private def f2518 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (5494125) 16384), (Rat.mk' (3656499961) 6250000), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2518_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)=f2518 := by decide +kernel

private theorem p2518k8 : fixed f2518 128 8=364403424444 :=
  step (rfl : fixed f2518 128 0=0) (by decide +kernel : part f2518 128 0 8=364403424444)

private theorem p2518k16 : fixed f2518 128 16=4027856841444 :=
  step p2518k8 (by decide +kernel : part f2518 128 8 8=3663453417000)

private theorem p2518k24 : fixed f2518 128 24=11823060925424 :=
  step p2518k16 (by decide +kernel : part f2518 128 16 8=7795204083980)

private theorem p2518k32 : fixed f2518 128 32=20067297525570 :=
  step p2518k24 (by decide +kernel : part f2518 128 24 8=8244236600146)

private theorem p2518k40 : fixed f2518 128 40=26554430852958 :=
  step p2518k32 (by decide +kernel : part f2518 128 32 8=6487133327388)

private theorem p2518k48 : fixed f2518 128 48=31903516288379 :=
  step p2518k40 (by decide +kernel : part f2518 128 40 8=5349085435421)

private theorem p2518k56 : fixed f2518 128 56=38422354191867 :=
  step p2518k48 (by decide +kernel : part f2518 128 48 8=6518837903488)

private theorem p2518k64 : fixed f2518 128 64=40878215333731 :=
  step p2518k56 (by decide +kernel : part f2518 128 56 8=2455861141864)

private theorem p2518k72 : fixed f2518 128 72=41035532436388 :=
  step p2518k64 (by decide +kernel : part f2518 128 64 8=157317102657)

private theorem p2518k80 : fixed f2518 128 80=41039301334098 :=
  step p2518k72 (by decide +kernel : part f2518 128 72 8=3768897710)

private theorem p2518k88 : fixed f2518 128 88=41039418784294 :=
  step p2518k80 (by decide +kernel : part f2518 128 80 8=117450196)

private theorem p2518k96 : fixed f2518 128 96=41039562934550 :=
  step p2518k88 (by decide +kernel : part f2518 128 88 8=144150256)

private theorem p2518k104 : fixed f2518 128 104=41040056745818 :=
  step p2518k96 (by decide +kernel : part f2518 128 96 8=493811268)

private theorem p2518k112 : fixed f2518 128 112=41049084846740 :=
  step p2518k104 (by decide +kernel : part f2518 128 104 8=9028100922)

private theorem p2518k120 : fixed f2518 128 120=42622800347288 :=
  step p2518k112 (by decide +kernel : part f2518 128 112 8=1573715500548)

private theorem p2518k123 : fixed f2518 128 123=61893429060611 :=
  step p2518k120 (by decide +kernel : part f2518 128 120 3=19270628713323)

theorem n2518 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)) 128 123=61893429060611 := f2518_eq ▸ p2518k123

private def f2519 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (3279880465017) 8000000000), (Rat.mk' (2809) 4), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2519_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)=f2519 := by decide +kernel

private theorem p2519k8 : fixed f2519 64 8=239083187042 :=
  step (rfl : fixed f2519 64 0=0) (by decide +kernel : part f2519 64 0 8=239083187042)

private theorem p2519k16 : fixed f2519 64 16=1003383799649 :=
  step p2519k8 (by decide +kernel : part f2519 64 8 8=764300612607)

private theorem p2519k24 : fixed f2519 64 24=1400723117698 :=
  step p2519k16 (by decide +kernel : part f2519 64 16 8=397339318049)

private theorem p2519k32 : fixed f2519 64 32=1667784335051 :=
  step p2519k24 (by decide +kernel : part f2519 64 24 8=267061217353)

private theorem p2519k40 : fixed f2519 64 40=1670513610894 :=
  step p2519k32 (by decide +kernel : part f2519 64 32 8=2729275843)

private theorem p2519k48 : fixed f2519 64 48=1670521856142 :=
  step p2519k40 (by decide +kernel : part f2519 64 40 8=8245248)

private theorem p2519k56 : fixed f2519 64 56=1670669147019 :=
  step p2519k48 (by decide +kernel : part f2519 64 48 8=147290877)

private theorem p2519k62 : fixed f2519 64 62=4397369444601 :=
  step p2519k56 (by decide +kernel : part f2519 64 56 6=2726700297582)

theorem n2519 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)) 64 62=4397369444601 := f2519_eq ▸ p2519k62

private def f2541 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (10004683858520614731) 62500000000000000), (Rat.mk' (62001) 256), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2541_eq : frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (4883/10000)=f2541 := by decide +kernel

private theorem p2541k8 : fixed f2541 32 8=184510577409 :=
  step (rfl : fixed f2541 32 0=0) (by decide +kernel : part f2541 32 0 8=184510577409)

private theorem p2541k16 : fixed f2541 32 16=524203298398 :=
  step p2541k8 (by decide +kernel : part f2541 32 8 8=339692720989)

private theorem p2541k20 : fixed f2541 32 20=690345476467 :=
  step p2541k16 (by decide +kernel : part f2541 32 16 4=166142178069)

theorem n2541 : fixed (frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (4883/10000)) 32 20=690345476467 := f2541_eq ▸ p2541k20

private def f2544 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (10376881078919778891) 62500000000000000), (Rat.mk' (434007) 2048), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (3876911) 4000000)⟩

private theorem f2544_eq : frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (4973/10000)=f2544 := by decide +kernel

private theorem p2544k8 : fixed f2544 128 8=387554295410 :=
  step (rfl : fixed f2544 128 0=0) (by decide +kernel : part f2544 128 0 8=387554295410)

private theorem p2544k16 : fixed f2544 128 16=5179843626845 :=
  step p2544k8 (by decide +kernel : part f2544 128 8 8=4792289331435)

private theorem p2544k24 : fixed f2544 128 24=19889434504455 :=
  step p2544k16 (by decide +kernel : part f2544 128 16 8=14709590877610)

private theorem p2544k32 : fixed f2544 128 32=45003387946988 :=
  step p2544k24 (by decide +kernel : part f2544 128 24 8=25113953442533)

private theorem p2544k40 : fixed f2544 128 40=77401819345406 :=
  step p2544k32 (by decide +kernel : part f2544 128 32 8=32398431398418)

private theorem p2544k48 : fixed f2544 128 48=115356356712724 :=
  step p2544k40 (by decide +kernel : part f2544 128 40 8=37954537367318)

private theorem p2544k56 : fixed f2544 128 56=161145039001732 :=
  step p2544k48 (by decide +kernel : part f2544 128 48 8=45788682289008)

private theorem p2544k64 : fixed f2544 128 64=213341686782326 :=
  step p2544k56 (by decide +kernel : part f2544 128 56 8=52196647780594)

private theorem p2544k72 : fixed f2544 128 72=235906773234006 :=
  step p2544k64 (by decide +kernel : part f2544 128 64 8=22565086451680)

private theorem p2544k80 : fixed f2544 128 80=241500644679529 :=
  step p2544k72 (by decide +kernel : part f2544 128 72 8=5593871445523)

theorem n2544 : fixed (frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (4973/10000)) 128 80=241500644679529 := f2544_eq ▸ p2544k80

private def f2545 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (10004683858520614731) 62500000000000000), (Rat.mk' (434007) 2048), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2545_eq : frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (4883/10000)=f2545 := by decide +kernel

private theorem p2545k8 : fixed f2545 128 8=385307301199 :=
  step (rfl : fixed f2545 128 0=0) (by decide +kernel : part f2545 128 0 8=385307301199)

private theorem p2545k16 : fixed f2545 128 16=5053269874531 :=
  step p2545k8 (by decide +kernel : part f2545 128 8 8=4667962573332)

private theorem p2545k24 : fixed f2545 128 24=18851219571863 :=
  step p2545k16 (by decide +kernel : part f2545 128 16 8=13797949697332)

private theorem p2545k32 : fixed f2545 128 32=41222665155581 :=
  step p2545k24 (by decide +kernel : part f2545 128 24 8=22371445583718)

private theorem p2545k40 : fixed f2545 128 40=68531718566201 :=
  step p2545k32 (by decide +kernel : part f2545 128 32 8=27309053410620)

private theorem p2545k48 : fixed f2545 128 48=99654681759870 :=
  step p2545k40 (by decide +kernel : part f2545 128 40 8=31122963193669)

private theorem p2545k56 : fixed f2545 128 56=140254166749059 :=
  step p2545k48 (by decide +kernel : part f2545 128 48 8=40599484989189)

private theorem p2545k64 : fixed f2545 128 64=195896388177758 :=
  step p2545k56 (by decide +kernel : part f2545 128 56 8=55642221428699)

private theorem p2545k72 : fixed f2545 128 72=222197939786283 :=
  step p2545k64 (by decide +kernel : part f2545 128 64 8=26301551608525)

private theorem p2545k80 : fixed f2545 128 80=229174890872670 :=
  step p2545k72 (by decide +kernel : part f2545 128 72 8=6976951086387)

theorem n2545 : fixed (frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (4883/10000)) 128 80=229174890872670 := f2545_eq ▸ p2545k80

private def f2546 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (234223367925231783) 1250000000000000), (Rat.mk' (62001) 256), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2546_eq : frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (4883/10000)=f2546 := by decide +kernel

private theorem p2546k8 : fixed f2546 128 8=384605257562 :=
  step (rfl : fixed f2546 128 0=0) (by decide +kernel : part f2546 128 0 8=384605257562)

private theorem p2546k16 : fixed f2546 128 16=5019904162349 :=
  step p2546k8 (by decide +kernel : part f2546 128 8 8=4635298904787)

private theorem p2546k24 : fixed f2546 128 24=18650530387359 :=
  step p2546k16 (by decide +kernel : part f2546 128 16 8=13630626225010)

private theorem p2546k32 : fixed f2546 128 32=40838956184492 :=
  step p2546k24 (by decide +kernel : part f2546 128 24 8=22188425797133)

private theorem p2546k40 : fixed f2546 128 40=68657257008887 :=
  step p2546k32 (by decide +kernel : part f2546 128 32 8=27818300824395)

private theorem p2546k48 : fixed f2546 128 48=101389448093918 :=
  step p2546k40 (by decide +kernel : part f2546 128 40 8=32732191085031)

private theorem p2546k56 : fixed f2546 128 56=142904213753330 :=
  step p2546k48 (by decide +kernel : part f2546 128 48 8=41514765659412)

private theorem p2546k64 : fixed f2546 128 64=183509841220630 :=
  step p2546k56 (by decide +kernel : part f2546 128 56 8=40605627467300)

private theorem p2546k72 : fixed f2546 128 72=196572070981480 :=
  step p2546k64 (by decide +kernel : part f2546 128 64 8=13062229760850)

private theorem p2546k80 : fixed f2546 128 80=199115456087250 :=
  step p2546k72 (by decide +kernel : part f2546 128 72 8=2543385105770)

theorem n2546 : fixed (frame ⟨⟨(37461/25000),(249/160)⟩,⟨(11719/50000),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (4883/10000)) 128 80=199115456087250 := f2546_eq ▸ p2546k80

private def f2548 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (2163763904663326979) 15625000000000000), (Rat.mk' (62001) 256), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2548_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (1181/2500)=f2548 := by decide +kernel

private theorem p2548k8 : fixed f2548 32 8=169579960136 :=
  step (rfl : fixed f2548 32 0=0) (by decide +kernel : part f2548 32 0 8=169579960136)

private theorem p2548k16 : fixed f2548 32 16=400587412575 :=
  step p2548k8 (by decide +kernel : part f2548 32 8 8=231007452439)

private theorem p2548k20 : fixed f2548 32 20=560599061629 :=
  step p2548k16 (by decide +kernel : part f2548 32 16 4=160011649054)

theorem n2548 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (1181/2500)) 32 20=560599061629 := f2548_eq ▸ p2548k20

private def f2551 : Frame := ⟨(Rat.mk' (37461) 25000), (Rat.mk' (2305247117991843779) 15625000000000000), (Rat.mk' (9823285647) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2551_eq : frame ⟨⟨(72031/50000),(37461/25000)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1219/2500)=f2551 := by decide +kernel

private theorem p2551k8 : fixed f2551 64 8=320776629342 :=
  step (rfl : fixed f2551 64 0=0) (by decide +kernel : part f2551 64 0 8=320776629342)

private theorem p2551k16 : fixed f2551 64 16=2577773136940 :=
  step p2551k8 (by decide +kernel : part f2551 64 8 8=2256996507598)

private theorem p2551k24 : fixed f2551 64 24=5910871280053 :=
  step p2551k16 (by decide +kernel : part f2551 64 16 8=3333098143113)

private theorem p2551k32 : fixed f2551 64 32=10955741077908 :=
  step p2551k24 (by decide +kernel : part f2551 64 24 8=5044869797855)

private theorem p2551k39 : fixed f2551 64 39=14025759500238 :=
  step p2551k32 (by decide +kernel : part f2551 64 32 7=3070018422330)

theorem n2551 : fixed (frame ⟨⟨(72031/50000),(37461/25000)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1219/2500)) 64 39=14025759500238 := f2551_eq ▸ p2551k39

private def f2552 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (585234225425187819) 3906250000000000), (Rat.mk' (434007) 2048), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2552_eq : frame ⟨⟨(37461/25000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1181/2500)=f2552 := by decide +kernel

private theorem p2552k8 : fixed f2552 64 8=319717539680 :=
  step (rfl : fixed f2552 64 0=0) (by decide +kernel : part f2552 64 0 8=319717539680)

private theorem p2552k16 : fixed f2552 64 16=2547157337170 :=
  step p2552k8 (by decide +kernel : part f2552 64 8 8=2227439797490)

private theorem p2552k24 : fixed f2552 64 24=5792227090666 :=
  step p2552k16 (by decide +kernel : part f2552 64 16 8=3245069753496)

private theorem p2552k32 : fixed f2552 64 32=10693364100349 :=
  step p2552k24 (by decide +kernel : part f2552 64 24 8=4901137009683)

private theorem p2552k40 : fixed f2552 64 40=13938407839625 :=
  step p2552k32 (by decide +kernel : part f2552 64 32 8=3245043739276)

theorem n2552 : fixed (frame ⟨⟨(37461/25000),(249/160)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1181/2500)) 64 40=13938407839625 := f2552_eq ▸ p2552k40

end Borcea.HighDrift.Light.Remaining299
