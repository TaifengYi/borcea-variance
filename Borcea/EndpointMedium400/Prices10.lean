import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3513 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (186003) 512), (Rat.mk' (102245) 128), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3513_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)=f3513 := by decide +kernel

private theorem p3513k8 : fixed f3513 32 8=90498056128 :=
  step (rfl : fixed f3513 32 0=0) (by decide +kernel : part f3513 32 0 8=90498056128)

private theorem p3513k16 : fixed f3513 32 16=207083223906 :=
  step p3513k8 (by decide +kernel : part f3513 32 8 8=116585167778)

private theorem p3513k24 : fixed f3513 32 24=209770139131 :=
  step p3513k16 (by decide +kernel : part f3513 32 16 8=2686915225)

private theorem p3513k29 : fixed f3513 32 29=218255739751 :=
  step p3513k24 (by decide +kernel : part f3513 32 24 5=8485600620)

theorem n3513 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)) 32 29=218255739751 := f3513_eq ▸ p3513k29

private def f3530 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (20449) 64), (Rat.mk' (1564935) 2048), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3530_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3561/10000)=f3530 := by decide +kernel

private theorem p3530k8 : fixed f3530 64 8=271243794371 :=
  step (rfl : fixed f3530 64 0=0) (by decide +kernel : part f3530 64 0 8=271243794371)

private theorem p3530k16 : fixed f3530 64 16=1491713831163 :=
  step p3530k8 (by decide +kernel : part f3530 64 8 8=1220470036792)

private theorem p3530k24 : fixed f3530 64 24=2594282148750 :=
  step p3530k16 (by decide +kernel : part f3530 64 16 8=1102568317587)

private theorem p3530k32 : fixed f3530 64 32=3965604365607 :=
  step p3530k24 (by decide +kernel : part f3530 64 24 8=1371322216857)

private theorem p3530k40 : fixed f3530 64 40=4070131562171 :=
  step p3530k32 (by decide +kernel : part f3530 64 32 8=104527196564)

private theorem p3530k48 : fixed f3530 64 48=4075821906209 :=
  step p3530k40 (by decide +kernel : part f3530 64 40 8=5690344038)

private theorem p3530k54 : fixed f3530 64 54=4096108736057 :=
  step p3530k48 (by decide +kernel : part f3530 64 48 6=20286829848)

theorem n3530 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3561/10000)) 64 54=4096108736057 := f3530_eq ▸ p3530k54

private def f3537 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (104329) 256), (Rat.mk' (30375) 32), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3537_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)=f3537 := by decide +kernel

private theorem p3537k8 : fixed f3537 32 8=78230980520 :=
  step (rfl : fixed f3537 32 0=0) (by decide +kernel : part f3537 32 0 8=78230980520)

private theorem p3537k16 : fixed f3537 32 16=165396324881 :=
  step p3537k8 (by decide +kernel : part f3537 32 8 8=87165344361)

private theorem p3537k24 : fixed f3537 32 24=168288397220 :=
  step p3537k16 (by decide +kernel : part f3537 32 16 8=2892072339)

private theorem p3537k28 : fixed f3537 32 28=170409463391 :=
  step p3537k24 (by decide +kernel : part f3537 32 24 4=2121066171)

theorem n3537 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)) 32 28=170409463391 := f3537_eq ▸ p3537k28

private def f3539 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (18342753) 51200), (Rat.mk' (521645) 512), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3539_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f3539 := by decide +kernel

private theorem p3539k8 : fixed f3539 64 8=257761819533 :=
  step (rfl : fixed f3539 64 0=0) (by decide +kernel : part f3539 64 0 8=257761819533)

private theorem p3539k16 : fixed f3539 64 16=1266399412591 :=
  step p3539k8 (by decide +kernel : part f3539 64 8 8=1008637593058)

private theorem p3539k24 : fixed f3539 64 24=2003143384524 :=
  step p3539k16 (by decide +kernel : part f3539 64 16 8=736743971933)

private theorem p3539k32 : fixed f3539 64 32=2815299317571 :=
  step p3539k24 (by decide +kernel : part f3539 64 24 8=812155933047)

private theorem p3539k40 : fixed f3539 64 40=2858780139088 :=
  step p3539k32 (by decide +kernel : part f3539 64 32 8=43480821517)

private theorem p3539k48 : fixed f3539 64 48=2860145147539 :=
  step p3539k40 (by decide +kernel : part f3539 64 40 8=1365008451)

private theorem p3539k56 : fixed f3539 64 56=2881418406097 :=
  step p3539k48 (by decide +kernel : part f3539 64 48 8=21273258558)

private theorem p3539k58 : fixed f3539 64 58=2977208074642 :=
  step p3539k56 (by decide +kernel : part f3539 64 56 2=95789668545)

theorem n3539 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 64 58=2977208074642 := f3539_eq ▸ p3539k58

private def f3540 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (93583113) 204800), (Rat.mk' (10125) 8), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3540_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3540 := by decide +kernel

private theorem p3540k8 : fixed f3540 32 8=65639971519 :=
  step (rfl : fixed f3540 32 0=0) (by decide +kernel : part f3540 32 0 8=65639971519)

private theorem p3540k16 : fixed f3540 32 16=116188573145 :=
  step p3540k8 (by decide +kernel : part f3540 32 8 8=50548601626)

private theorem p3540k24 : fixed f3540 32 24=117240936455 :=
  step p3540k16 (by decide +kernel : part f3540 32 16 8=1052363310)

private theorem p3540k29 : fixed f3540 32 29=121555042376 :=
  step p3540k24 (by decide +kernel : part f3540 32 24 5=4314105921)

theorem n3540 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 32 29=121555042376 := f3540_eq ▸ p3540k29

private def f3550 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (2809) 8), (Rat.mk' (930015) 1024), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3550_eq : frame ⟨⟨(53/40),(249/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)=f3550 := by decide +kernel

private theorem p3550k8 : fixed f3550 64 8=258811653150 :=
  step (rfl : fixed f3550 64 0=0) (by decide +kernel : part f3550 64 0 8=258811653150)

private theorem p3550k16 : fixed f3550 64 16=1282473762923 :=
  step p3550k8 (by decide +kernel : part f3550 64 8 8=1023662109773)

private theorem p3550k24 : fixed f3550 64 24=2030821998483 :=
  step p3550k16 (by decide +kernel : part f3550 64 16 8=748348235560)

private theorem p3550k32 : fixed f3550 64 32=2702892479533 :=
  step p3550k24 (by decide +kernel : part f3550 64 24 8=672070481050)

private theorem p3550k40 : fixed f3550 64 40=2722136996967 :=
  step p3550k32 (by decide +kernel : part f3550 64 32 8=19244517434)

private theorem p3550k48 : fixed f3550 64 48=2722309774056 :=
  step p3550k40 (by decide +kernel : part f3550 64 40 8=172777089)

private theorem p3550k56 : fixed f3550 64 56=2726430926544 :=
  step p3550k48 (by decide +kernel : part f3550 64 48 8=4121152488)

private theorem p3550k59 : fixed f3550 64 59=2821630714389 :=
  step p3550k56 (by decide +kernel : part f3550 64 56 3=95199787845)

theorem n3550 : fixed (frame ⟨⟨(53/40),(249/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)) 64 59=2821630714389 := f3550_eq ▸ p3550k59

private def f3553 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (62001) 128), (Rat.mk' (306735) 256), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3553_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)=f3553 := by decide +kernel

private theorem p3553k8 : fixed f3553 32 8=58776407088 :=
  step (rfl : fixed f3553 32 0=0) (by decide +kernel : part f3553 32 0 8=58776407088)

private theorem p3553k16 : fixed f3553 32 16=89799766105 :=
  step p3553k8 (by decide +kernel : part f3553 32 8 8=31023359017)

private theorem p3553k24 : fixed f3553 32 24=89990664961 :=
  step p3553k16 (by decide +kernel : part f3553 32 16 8=190898856)

private theorem p3553k30 : fixed f3553 32 30=100394612545 :=
  step p3553k24 (by decide +kernel : part f3553 32 24 6=10403947584)

theorem n3553 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)) 32 30=100394612545 := f3553_eq ▸ p3553k30

private def f3556 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (2519673) 6400), (Rat.mk' (2170035) 2048), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3556_eq : frame ⟨⟨(53/40),(249/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (279/625)=f3556 := by decide +kernel

private theorem p3556k8 : fixed f3556 32 8=80075009719 :=
  step (rfl : fixed f3556 32 0=0) (by decide +kernel : part f3556 32 0 8=80075009719)

private theorem p3556k16 : fixed f3556 32 16=156499690330 :=
  step p3556k8 (by decide +kernel : part f3556 32 8 8=76424680611)

private theorem p3556k24 : fixed f3556 32 24=157294345253 :=
  step p3556k16 (by decide +kernel : part f3556 32 16 8=794654923)

private theorem p3556k30 : fixed f3556 32 30=183724899683 :=
  step p3556k24 (by decide +kernel : part f3556 32 24 6=26430554430)

theorem n3556 : fixed (frame ⟨⟨(53/40),(249/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (279/625)) 32 30=183724899683 := f3556_eq ▸ p3556k30

private def f3557 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (55614897) 102400), (Rat.mk' (715715) 512), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3557_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)=f3557 := by decide +kernel

private theorem p3557k8 : fixed f3557 16 8=7101415694 :=
  step (rfl : fixed f3557 16 0=0) (by decide +kernel : part f3557 16 0 8=7101415694)

private theorem p3557k15 : fixed f3557 16 15=8566424982 :=
  step p3557k8 (by decide +kernel : part f3557 16 8 7=1465009288)

theorem n3557 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)) 16 15=8566424982 := f3557_eq ▸ p3557k15

private def f3559 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (5879237) 12800), (Rat.mk' (1533675) 1024), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3559_eq : frame ⟨⟨(53/40),(143/80)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)=f3559 := by decide +kernel

private theorem p3559k8 : fixed f3559 32 8=63992413441 :=
  step (rfl : fixed f3559 32 0=0) (by decide +kernel : part f3559 32 0 8=63992413441)

private theorem p3559k16 : fixed f3559 32 16=104599083702 :=
  step p3559k8 (by decide +kernel : part f3559 32 8 8=40606670261)

private theorem p3559k24 : fixed f3559 32 24=104925887311 :=
  step p3559k16 (by decide +kernel : part f3559 32 16 8=326803609)

private theorem p3559k30 : fixed f3559 32 30=120813319744 :=
  step p3559k24 (by decide +kernel : part f3559 32 24 6=15887432433)

theorem n3559 : fixed (frame ⟨⟨(53/40),(143/80)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)) 32 30=120813319744 := f3559_eq ▸ p3559k30

private def f3561 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (2519673) 5120), (Rat.mk' (310005) 256), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3561_eq : frame ⟨⟨(53/40),(249/160)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (279/625)=f3561 := by decide +kernel

private theorem p3561k8 : fixed f3561 128 8=345031485135 :=
  step (rfl : fixed f3561 128 0=0) (by decide +kernel : part f3561 128 0 8=345031485135)

private theorem p3561k16 : fixed f3561 128 16=3239629036866 :=
  step p3561k8 (by decide +kernel : part f3561 128 8 8=2894597551731)

private theorem p3561k24 : fixed f3561 128 24=7699520133967 :=
  step p3561k16 (by decide +kernel : part f3561 128 16 8=4459891097101)

private theorem p3561k32 : fixed f3561 128 32=10759790595032 :=
  step p3561k24 (by decide +kernel : part f3561 128 24 8=3060270461065)

private theorem p3561k40 : fixed f3561 128 40=12266773726702 :=
  step p3561k32 (by decide +kernel : part f3561 128 32 8=1506983131670)

private theorem p3561k48 : fixed f3561 128 48=13108383671453 :=
  step p3561k40 (by decide +kernel : part f3561 128 40 8=841609944751)

private theorem p3561k56 : fixed f3561 128 56=14031392306402 :=
  step p3561k48 (by decide +kernel : part f3561 128 48 8=923008634949)

private theorem p3561k64 : fixed f3561 128 64=14349715200855 :=
  step p3561k56 (by decide +kernel : part f3561 128 56 8=318322894453)

private theorem p3561k72 : fixed f3561 128 72=14357360072058 :=
  step p3561k64 (by decide +kernel : part f3561 128 64 8=7644871203)

private theorem p3561k80 : fixed f3561 128 80=14357442735428 :=
  step p3561k72 (by decide +kernel : part f3561 128 72 8=82663370)

private theorem p3561k88 : fixed f3561 128 88=14357499764036 :=
  step p3561k80 (by decide +kernel : part f3561 128 80 8=57028608)

private theorem p3561k96 : fixed f3561 128 96=14357574659396 :=
  step p3561k88 (by decide +kernel : part f3561 128 88 8=74895360)

private theorem p3561k104 : fixed f3561 128 104=14357670812996 :=
  step p3561k96 (by decide +kernel : part f3561 128 96 8=96153600)

private theorem p3561k112 : fixed f3561 128 112=14357971376027 :=
  step p3561k104 (by decide +kernel : part f3561 128 104 8=300563031)

private theorem p3561k120 : fixed f3561 128 120=14527958378849 :=
  step p3561k112 (by decide +kernel : part f3561 128 112 8=169987002822)

private theorem p3561k124 : fixed f3561 128 124=29450237047220 :=
  step p3561k120 (by decide +kernel : part f3561 128 120 4=14922278668371)

theorem n3561 : fixed (frame ⟨⟨(53/40),(249/160)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (279/625)) 128 124=29450237047220 := f3561_eq ▸ p3561k124

private def f3562 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (55614897) 81920), (Rat.mk' (102245) 64), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3562_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)=f3562 := by decide +kernel

private theorem p3562k8 : fixed f3562 128 8=323309583300 :=
  step (rfl : fixed f3562 128 0=0) (by decide +kernel : part f3562 128 0 8=323309583300)

private theorem p3562k16 : fixed f3562 128 16=2521712781112 :=
  step p3562k8 (by decide +kernel : part f3562 128 8 8=2198403197812)

private theorem p3562k24 : fixed f3562 128 24=4845909651755 :=
  step p3562k16 (by decide +kernel : part f3562 128 16 8=2324196870643)

private theorem p3562k32 : fixed f3562 128 32=5800992598879 :=
  step p3562k24 (by decide +kernel : part f3562 128 24 8=955082947124)

private theorem p3562k40 : fixed f3562 128 40=6068050324075 :=
  step p3562k32 (by decide +kernel : part f3562 128 32 8=267057725196)

private theorem p3562k48 : fixed f3562 128 48=6160024843993 :=
  step p3562k40 (by decide +kernel : part f3562 128 40 8=91974519918)

private theorem p3562k56 : fixed f3562 128 56=6243930974866 :=
  step p3562k48 (by decide +kernel : part f3562 128 48 8=83906130873)

private theorem p3562k64 : fixed f3562 128 64=6272624364566 :=
  step p3562k56 (by decide +kernel : part f3562 128 56 8=28693389700)

private theorem p3562k72 : fixed f3562 128 72=6272856978218 :=
  step p3562k64 (by decide +kernel : part f3562 128 64 8=232613652)

private theorem p3562k80 : fixed f3562 128 80=6272899236650 :=
  step p3562k72 (by decide +kernel : part f3562 128 72 8=42258432)

private theorem p3562k88 : fixed f3562 128 88=6272956265258 :=
  step p3562k80 (by decide +kernel : part f3562 128 80 8=57028608)

private theorem p3562k96 : fixed f3562 128 96=6273031160618 :=
  step p3562k88 (by decide +kernel : part f3562 128 88 8=74895360)

private theorem p3562k104 : fixed f3562 128 104=6273127314218 :=
  step p3562k96 (by decide +kernel : part f3562 128 96 8=96153600)

private theorem p3562k112 : fixed f3562 128 112=6273248412458 :=
  step p3562k104 (by decide +kernel : part f3562 128 104 8=121098240)

private theorem p3562k120 : fixed f3562 128 120=6284446164077 :=
  step p3562k112 (by decide +kernel : part f3562 128 112 8=11197751619)

private theorem p3562k125 : fixed f3562 128 125=22362173136104 :=
  step p3562k120 (by decide +kernel : part f3562 128 120 5=16077726972027)

theorem n3562 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (991/2500)) 128 125=22362173136104 := f3562_eq ▸ p3562k125

private def f3566 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (6114251) 12800), (Rat.mk' (2608225) 2048), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3566_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f3566 := by decide +kernel

private theorem p3566k8 : fixed f3566 32 8=60622780780 :=
  step (rfl : fixed f3566 32 0=0) (by decide +kernel : part f3566 32 0 8=60622780780)

private theorem p3566k16 : fixed f3566 32 16=97043902337 :=
  step p3566k8 (by decide +kernel : part f3566 32 8 8=36421121557)

private theorem p3566k24 : fixed f3566 32 24=97439872009 :=
  step p3566k16 (by decide +kernel : part f3566 32 16 8=395969672)

private theorem p3566k30 : fixed f3566 32 30=119078562586 :=
  step p3566k24 (by decide +kernel : part f3566 32 24 6=21638690577)

theorem n3566 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 32 30=119078562586 := f3566_eq ▸ p3566k30

private def f3567 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (6114251) 10240), (Rat.mk' (1564935) 1024), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3567_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f3567 := by decide +kernel

private theorem p3567k8 : fixed f3567 64 8=190090163165 :=
  step (rfl : fixed f3567 64 0=0) (by decide +kernel : part f3567 64 0 8=190090163165)

private theorem p3567k16 : fixed f3567 64 16=528402117274 :=
  step p3567k8 (by decide +kernel : part f3567 64 8 8=338311954109)

private theorem p3567k24 : fixed f3567 64 24=594268401290 :=
  step p3567k16 (by decide +kernel : part f3567 64 16 8=65866284016)

private theorem p3567k32 : fixed f3567 64 32=628587270789 :=
  step p3567k24 (by decide +kernel : part f3567 64 24 8=34318869499)

private theorem p3567k40 : fixed f3567 64 40=628838726330 :=
  step p3567k32 (by decide +kernel : part f3567 64 32 8=251455541)

private theorem p3567k48 : fixed f3567 64 48=628846971578 :=
  step p3567k40 (by decide +kernel : part f3567 64 40 8=8245248)

private theorem p3567k56 : fixed f3567 64 56=628878796523 :=
  step p3567k48 (by decide +kernel : part f3567 64 48 8=31824945)

private theorem p3567k61 : fixed f3567 64 61=769293556220 :=
  step p3567k56 (by decide +kernel : part f3567 64 56 5=140414759697)

theorem n3567 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 64 61=769293556220 := f3567_eq ▸ p3567k61

private def f3570 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (104329) 128), (Rat.mk' (30375) 16), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3570_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)=f3570 := by decide +kernel

private theorem p3570k8 : fixed f3570 32 8=23543631104 :=
  step (rfl : fixed f3570 32 0=0) (by decide +kernel : part f3570 32 0 8=23543631104)

private theorem p3570k16 : fixed f3570 32 16=24796721684 :=
  step p3570k8 (by decide +kernel : part f3570 32 8 8=1253090580)

private theorem p3570k24 : fixed f3570 32 24=24798455624 :=
  step p3570k16 (by decide +kernel : part f3570 32 16 8=1733940)

private theorem p3570k31 : fixed f3570 32 31=85746870422 :=
  step p3570k24 (by decide +kernel : part f3570 32 24 7=60948414798)

theorem n3570 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)) 32 31=85746870422 := f3570_eq ▸ p3570k31

private def f3573 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (18342753) 25600), (Rat.mk' (3651515) 2048), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3573_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f3573 := by decide +kernel

private theorem p3573k8 : fixed f3573 64 8=164299709136 :=
  step (rfl : fixed f3573 64 0=0) (by decide +kernel : part f3573 64 0 8=164299709136)

private theorem p3573k16 : fixed f3573 64 16=370221899908 :=
  step p3573k8 (by decide +kernel : part f3573 64 8 8=205922190772)

private theorem p3573k24 : fixed f3573 64 24=390805910645 :=
  step p3573k16 (by decide +kernel : part f3573 64 16 8=20584010737)

private theorem p3573k32 : fixed f3573 64 32=398072500422 :=
  step p3573k24 (by decide +kernel : part f3573 64 24 8=7266589777)

private theorem p3573k40 : fixed f3573 64 40=398096999154 :=
  step p3573k32 (by decide +kernel : part f3573 64 32 8=24498732)

private theorem p3573k48 : fixed f3573 64 48=398105244402 :=
  step p3573k40 (by decide +kernel : part f3573 64 40 8=8245248)

private theorem p3573k56 : fixed f3573 64 56=398118822642 :=
  step p3573k48 (by decide +kernel : part f3573 64 48 8=13578240)

private theorem p3573k61 : fixed f3573 64 61=427268446521 :=
  step p3573k56 (by decide +kernel : part f3573 64 56 5=29149623879)

theorem n3573 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 64 61=427268446521 := f3573_eq ▸ p3573k61

private def f3574 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (93583113) 102400), (Rat.mk' (70875) 32), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3574_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3574 := by decide +kernel

private theorem p3574k8 : fixed f3574 32 8=18946558993 :=
  step (rfl : fixed f3574 32 0=0) (by decide +kernel : part f3574 32 0 8=18946558993)

private theorem p3574k16 : fixed f3574 32 16=19432524041 :=
  step p3574k8 (by decide +kernel : part f3574 32 8 8=485965048)

private theorem p3574k24 : fixed f3574 32 24=19433466641 :=
  step p3574k16 (by decide +kernel : part f3574 32 16 8=942600)

private theorem p3574k31 : fixed f3574 32 31=47733992522 :=
  step p3574k24 (by decide +kernel : part f3574 32 24 7=28300525881)

theorem n3574 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 32 31=47733992522 := f3574_eq ▸ p3574k31

private def f3576 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (42799757) 51200), (Rat.mk' (151875) 64), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3576_eq : frame ⟨⟨(143/80),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3576 := by decide +kernel

private theorem p3576k8 : fixed f3576 32 8=22442694486 :=
  step (rfl : fixed f3576 32 0=0) (by decide +kernel : part f3576 32 0 8=22442694486)

private theorem p3576k16 : fixed f3576 32 16=23466206009 :=
  step p3576k8 (by decide +kernel : part f3576 32 8 8=1023511523)

private theorem p3576k24 : fixed f3576 32 24=23467652189 :=
  step p3576k16 (by decide +kernel : part f3576 32 16 8=1446180)

private theorem p3576k31 : fixed f3576 32 31=75294525620 :=
  step p3576k24 (by decide +kernel : part f3576 32 24 7=51826873431)

theorem n3576 : fixed (frame ⟨⟨(143/80),(9/4)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 32 31=75294525620 := f3576_eq ▸ p3576k31

private def f3578 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (18342753) 20480), (Rat.mk' (313875) 128), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3578_eq : frame ⟨⟨(143/80),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3578 := by decide +kernel

private theorem p3578k8 : fixed f3578 32 8=19687189241 :=
  step (rfl : fixed f3578 32 0=0) (by decide +kernel : part f3578 32 0 8=19687189241)

private theorem p3578k16 : fixed f3578 32 16=20264811509 :=
  step p3578k8 (by decide +kernel : part f3578 32 8 8=577622268)

private theorem p3578k24 : fixed f3578 32 24=20265808064 :=
  step p3578k16 (by decide +kernel : part f3578 32 16 8=996555)

private theorem p3578k31 : fixed f3578 32 31=52870146221 :=
  step p3578k24 (by decide +kernel : part f3578 32 24 7=32604338157)

theorem n3578 : fixed (frame ⟨⟨(143/80),(9/4)⟩,⟨(15/16),(31/32)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 32 31=52870146221 := f3578_eq ▸ p3578k31

private def f3580 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (189541781) 204800), (Rat.mk' (3986739) 1600), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3580_eq : frame ⟨⟨(143/80),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3580 := by decide +kernel

private theorem p3580k8 : fixed f3580 128 8=297141753617 :=
  step (rfl : fixed f3580 128 0=0) (by decide +kernel : part f3580 128 0 8=297141753617)

private theorem p3580k16 : fixed f3580 128 16=1848010156789 :=
  step p3580k8 (by decide +kernel : part f3580 128 8 8=1550868403172)

private theorem p3580k24 : fixed f3580 128 24=2864554531320 :=
  step p3580k16 (by decide +kernel : part f3580 128 16 8=1016544374531)

private theorem p3580k32 : fixed f3580 128 32=3079925650202 :=
  step p3580k24 (by decide +kernel : part f3580 128 24 8=215371118882)

private theorem p3580k40 : fixed f3580 128 40=3108610936311 :=
  step p3580k32 (by decide +kernel : part f3580 128 32 8=28685286109)

private theorem p3580k48 : fixed f3580 128 48=3113812392705 :=
  step p3580k40 (by decide +kernel : part f3580 128 40 8=5201456394)

private theorem p3580k56 : fixed f3580 128 56=3117556617266 :=
  step p3580k48 (by decide +kernel : part f3580 128 48 8=3744224561)

private theorem p3580k64 : fixed f3580 128 64=3119661985093 :=
  step p3580k56 (by decide +kernel : part f3580 128 56 8=2105367827)

private theorem p3580k72 : fixed f3580 128 72=3119694421831 :=
  step p3580k64 (by decide +kernel : part f3580 128 64 8=32436738)

private theorem p3580k80 : fixed f3580 128 80=3119736680263 :=
  step p3580k72 (by decide +kernel : part f3580 128 72 8=42258432)

private theorem p3580k88 : fixed f3580 128 88=3119793708871 :=
  step p3580k80 (by decide +kernel : part f3580 128 80 8=57028608)

private theorem p3580k96 : fixed f3580 128 96=3119868604231 :=
  step p3580k88 (by decide +kernel : part f3580 128 88 8=74895360)

private theorem p3580k104 : fixed f3580 128 104=3119964757831 :=
  step p3580k96 (by decide +kernel : part f3580 128 96 8=96153600)

private theorem p3580k112 : fixed f3580 128 112=3120085856071 :=
  step p3580k104 (by decide +kernel : part f3580 128 104 8=121098240)

private theorem p3580k120 : fixed f3580 128 120=3121456944517 :=
  step p3580k112 (by decide +kernel : part f3580 128 112 8=1371088446)

private theorem p3580k125 : fixed f3580 128 125=9433445509402 :=
  step p3580k120 (by decide +kernel : part f3580 128 120 5=6311988564885)

theorem n3580 : fixed (frame ⟨⟨(143/80),(9/4)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 128 125=9433445509402 := f3580_eq ▸ p3580k125

end Borcea.HighDrift.Light.Medium400
