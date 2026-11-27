import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2372 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (10969499883) 50000000), (Rat.mk' (14045) 32), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2372_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (539/1000)=f2372 := by decide +kernel

private theorem p2372k8 : fixed f2372 32 8=118266015354 :=
  step (rfl : fixed f2372 32 0=0) (by decide +kernel : part f2372 32 0 8=118266015354)

private theorem p2372k16 : fixed f2372 32 16=300953000068 :=
  step p2372k8 (by decide +kernel : part f2372 32 8 8=182686984714)

private theorem p2372k24 : fixed f2372 32 24=335183269369 :=
  step p2372k16 (by decide +kernel : part f2372 32 16 8=34230269301)

private theorem p2372k27 : fixed f2372 32 27=344584333471 :=
  step p2372k24 (by decide +kernel : part f2372 32 24 3=9401064102)

theorem n2372 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (539/1000)) 32 27=344584333471 := f2372_eq ▸ p2372k27

private def f2373 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (91875) 512), (Rat.mk' (14045) 32), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2373_eq : frame ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)=f2373 := by decide +kernel

private theorem p2373k8 : fixed f2373 32 8=116004934148 :=
  step (rfl : fixed f2373 32 0=0) (by decide +kernel : part f2373 32 0 8=116004934148)

private theorem p2373k16 : fixed f2373 32 16=236097090903 :=
  step p2373k8 (by decide +kernel : part f2373 32 8 8=120092156755)

private theorem p2373k24 : fixed f2373 32 24=306365605618 :=
  step p2373k16 (by decide +kernel : part f2373 32 16 8=70268514715)

private theorem p2373k27 : fixed f2373 32 27=351649537201 :=
  step p2373k24 (by decide +kernel : part f2373 32 24 3=45283931583)

theorem n2373 : fixed (frame ⟨⟨(35/32),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)) 32 27=351649537201 := f2373_eq ▸ p2373k27

private def f2425 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (247702303809) 1600000000), (Rat.mk' (4135688) 15625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2425_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7213/10000)=f2425 := by decide +kernel

private theorem p2425k8 : fixed f2425 64 8=333095727427 :=
  step (rfl : fixed f2425 64 0=0) (by decide +kernel : part f2425 64 0 8=333095727427)

private theorem p2425k16 : fixed f2425 64 16=2907445325670 :=
  step p2425k8 (by decide +kernel : part f2425 64 8 8=2574349598243)

private theorem p2425k24 : fixed f2425 64 24=6760582257748 :=
  step p2425k16 (by decide +kernel : part f2425 64 16 8=3853136932078)

private theorem p2425k32 : fixed f2425 64 32=10053881408818 :=
  step p2425k24 (by decide +kernel : part f2425 64 24 8=3293299151070)

private theorem p2425k40 : fixed f2425 64 40=11149461122889 :=
  step p2425k32 (by decide +kernel : part f2425 64 32 8=1095579714071)

private theorem p2425k48 : fixed f2425 64 48=11209418858185 :=
  step p2425k40 (by decide +kernel : part f2425 64 40 8=59957735296)

private theorem p2425k55 : fixed f2425 64 55=11364498033043 :=
  step p2425k48 (by decide +kernel : part f2425 64 48 7=155079174858)

theorem n2425 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7213/10000)) 64 55=11364498033043 := f2425_eq ▸ p2425k55

private def f2426 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (66171008) 390625), (Rat.mk' (9567382969) 32000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2426_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6943/10000)=f2426 := by decide +kernel

private theorem p2426k8 : fixed f2426 64 8=326820453230 :=
  step (rfl : fixed f2426 64 0=0) (by decide +kernel : part f2426 64 0 8=326820453230)

private theorem p2426k16 : fixed f2426 64 16=2719947709352 :=
  step p2426k8 (by decide +kernel : part f2426 64 8 8=2393127256122)

private theorem p2426k24 : fixed f2426 64 24=6063032505881 :=
  step p2426k16 (by decide +kernel : part f2426 64 16 8=3343084796529)

private theorem p2426k32 : fixed f2426 64 32=8839313653202 :=
  step p2426k24 (by decide +kernel : part f2426 64 24 8=2776281147321)

private theorem p2426k40 : fixed f2426 64 40=9624237971931 :=
  step p2426k32 (by decide +kernel : part f2426 64 32 8=784924318729)

private theorem p2426k48 : fixed f2426 64 48=9659879462713 :=
  step p2426k40 (by decide +kernel : part f2426 64 40 8=35641490782)

private theorem p2426k56 : fixed f2426 64 56=9792243194313 :=
  step p2426k48 (by decide +kernel : part f2426 64 48 8=132363731600)

theorem n2426 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6943/10000)) 64 56=9792243194313 := f2426_eq ▸ p2426k56

private def f2427 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (4761) 32), (Rat.mk' (9567382969) 32000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2427_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)=f2427 := by decide +kernel

private theorem p2427k8 : fixed f2427 64 8=318137800413 :=
  step (rfl : fixed f2427 64 0=0) (by decide +kernel : part f2427 64 0 8=318137800413)

private theorem p2427k16 : fixed f2427 64 16=2503024891370 :=
  step p2427k8 (by decide +kernel : part f2427 64 8 8=2184887090957)

private theorem p2427k24 : fixed f2427 64 24=5482231080565 :=
  step p2427k16 (by decide +kernel : part f2427 64 16 8=2979206189195)

private theorem p2427k32 : fixed f2427 64 32=8477358155593 :=
  step p2427k24 (by decide +kernel : part f2427 64 24 8=2995127075028)

private theorem p2427k40 : fixed f2427 64 40=9890267826793 :=
  step p2427k32 (by decide +kernel : part f2427 64 32 8=1412909671200)

private theorem p2427k48 : fixed f2427 64 48=10004413558819 :=
  step p2427k40 (by decide +kernel : part f2427 64 40 8=114145732026)

private theorem p2427k56 : fixed f2427 64 56=10910935679571 :=
  step p2427k48 (by decide +kernel : part f2427 64 48 8=906522120752)

theorem n2427 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)) 64 56=10910935679571 := f2427_eq ▸ p2427k56

private def f2428 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (23805) 128), (Rat.mk' (28702148907) 80000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2428_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)=f2428 := by decide +kernel

private theorem p2428k8 : fixed f2428 128 8=384123123258 :=
  step (rfl : fixed f2428 128 0=0) (by decide +kernel : part f2428 128 0 8=384123123258)

private theorem p2428k16 : fixed f2428 128 16=4989082210013 :=
  step p2428k8 (by decide +kernel : part f2428 128 8 8=4604959086755)

private theorem p2428k24 : fixed f2428 128 24=18279879249442 :=
  step p2428k16 (by decide +kernel : part f2428 128 16 8=13290797039429)

private theorem p2428k32 : fixed f2428 128 32=38842700108712 :=
  step p2428k24 (by decide +kernel : part f2428 128 24 8=20562820859270)

private theorem p2428k40 : fixed f2428 128 40=61857096104951 :=
  step p2428k32 (by decide +kernel : part f2428 128 32 8=23014395996239)

private theorem p2428k48 : fixed f2428 128 48=84198774813381 :=
  step p2428k40 (by decide +kernel : part f2428 128 40 8=22341678708430)

private theorem p2428k56 : fixed f2428 128 56=105698852691637 :=
  step p2428k48 (by decide +kernel : part f2428 128 48 8=21500077878256)

private theorem p2428k64 : fixed f2428 128 64=125649027407282 :=
  step p2428k56 (by decide +kernel : part f2428 128 56 8=19950174715645)

private theorem p2428k72 : fixed f2428 128 72=131441592229648 :=
  step p2428k64 (by decide +kernel : part f2428 128 64 8=5792564822366)

private theorem p2428k80 : fixed f2428 128 80=132114257078184 :=
  step p2428k72 (by decide +kernel : part f2428 128 72 8=672664848536)

private theorem p2428k88 : fixed f2428 128 88=132180201026388 :=
  step p2428k80 (by decide +kernel : part f2428 128 80 8=65943948204)

private theorem p2428k96 : fixed f2428 128 96=132255556158909 :=
  step p2428k88 (by decide +kernel : part f2428 128 88 8=75355132521)

private theorem p2428k104 : fixed f2428 128 104=132479702212431 :=
  step p2428k96 (by decide +kernel : part f2428 128 96 8=224146053522)

private theorem p2428k112 : fixed f2428 128 112=133850248510249 :=
  step p2428k104 (by decide +kernel : part f2428 128 104 8=1370546297818)

theorem n2428 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)) 128 112=133850248510249 := f2428_eq ▸ p2428k112

private def f2429 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (4761) 32), (Rat.mk' (28702148907) 80000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2429_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3189/5000)=f2429 := by decide +kernel

private theorem p2429k8 : fixed f2429 64 8=300374408593 :=
  step (rfl : fixed f2429 64 0=0) (by decide +kernel : part f2429 64 0 8=300374408593)

private theorem p2429k16 : fixed f2429 64 16=2008114792084 :=
  step p2429k8 (by decide +kernel : part f2429 64 8 8=1707740383491)

private theorem p2429k24 : fixed f2429 64 24=3642169826419 :=
  step p2429k16 (by decide +kernel : part f2429 64 16 8=1634055034335)

private theorem p2429k32 : fixed f2429 64 32=4813607357811 :=
  step p2429k24 (by decide +kernel : part f2429 64 24 8=1171437531392)

private theorem p2429k40 : fixed f2429 64 40=5837759341681 :=
  step p2429k32 (by decide +kernel : part f2429 64 32 8=1024151983870)

private theorem p2429k48 : fixed f2429 64 48=5951905073707 :=
  step p2429k40 (by decide +kernel : part f2429 64 40 8=114145732026)

private theorem p2429k56 : fixed f2429 64 56=6988519290918 :=
  step p2429k48 (by decide +kernel : part f2429 64 48 8=1036614217211)

theorem n2429 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3189/5000)) 64 56=6988519290918 := f2429_eq ▸ p2429k56

private def f2447 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (9567382969) 50000000), (Rat.mk' (765625) 2048), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2447_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3219/5000)=f2447 := by decide +kernel

private theorem p2447k8 : fixed f2447 64 8=317867285454 :=
  step (rfl : fixed f2447 64 0=0) (by decide +kernel : part f2447 64 0 8=317867285454)

private theorem p2447k16 : fixed f2447 64 16=2478904324010 :=
  step p2447k8 (by decide +kernel : part f2447 64 8 8=2161037038556)

private theorem p2447k24 : fixed f2447 64 24=5275444885974 :=
  step p2447k16 (by decide +kernel : part f2447 64 16 8=2796540561964)

private theorem p2447k32 : fixed f2447 64 32=7651843473843 :=
  step p2447k24 (by decide +kernel : part f2447 64 24 8=2376398587869)

private theorem p2447k40 : fixed f2447 64 40=8152677588160 :=
  step p2447k32 (by decide +kernel : part f2447 64 32 8=500834114317)

private theorem p2447k48 : fixed f2447 64 48=8173372250474 :=
  step p2447k40 (by decide +kernel : part f2447 64 40 8=20694662314)

private theorem p2447k56 : fixed f2447 64 56=8255965993014 :=
  step p2447k48 (by decide +kernel : part f2447 64 48 8=82593742540)

private theorem p2447k57 : fixed f2447 64 57=8256903228009 :=
  step p2447k56 (by decide +kernel : part f2447 64 56 1=937234995)

theorem n2447 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3219/5000)) 64 57=8256903228009 := f2447_eq ▸ p2447k57

private def f2448 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (9567382969) 50000000), (Rat.mk' (765625) 2048), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2448_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)=f2448 := by decide +kernel

private theorem p2448k8 : fixed f2448 32 8=136179732372 :=
  step (rfl : fixed f2448 32 0=0) (by decide +kernel : part f2448 32 0 8=136179732372)

private theorem p2448k16 : fixed f2448 32 16=406478345947 :=
  step p2448k8 (by decide +kernel : part f2448 32 8 8=270298613575)

private theorem p2448k24 : fixed f2448 32 24=454002363093 :=
  step p2448k16 (by decide +kernel : part f2448 32 16 8=47524017146)

private theorem p2448k29 : fixed f2448 32 29=494067721668 :=
  step p2448k24 (by decide +kernel : part f2448 32 24 5=40065358575)

theorem n2448 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)) 32 29=494067721668 := f2448_eq ▸ p2448k29

private def f2449 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (9567382969) 50000000), (Rat.mk' (765625) 2048), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2449_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5897/10000)=f2449 := by decide +kernel

private theorem p2449k8 : fixed f2449 16 8=18061177665 :=
  step (rfl : fixed f2449 16 0=0) (by decide +kernel : part f2449 16 0 8=18061177665)

private theorem p2449k14 : fixed f2449 16 14=31163717759 :=
  step p2449k8 (by decide +kernel : part f2449 16 8 6=13102540094)

theorem n2449 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5897/10000)) 16 14=31163717759 := f2449_eq ▸ p2449k14

private def f2455 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (9567382969) 40000000), (Rat.mk' (459375) 1024), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2455_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)=f2455 := by decide +kernel

private theorem p2455k8 : fixed f2455 64 8=298665660806 :=
  step (rfl : fixed f2455 64 0=0) (by decide +kernel : part f2455 64 0 8=298665660806)

private theorem p2455k16 : fixed f2455 64 16=2031698235759 :=
  step p2455k8 (by decide +kernel : part f2455 64 8 8=1733032574953)

private theorem p2455k24 : fixed f2455 64 24=3972873816434 :=
  step p2455k16 (by decide +kernel : part f2455 64 16 8=1941175580675)

private theorem p2455k32 : fixed f2455 64 32=5603814975675 :=
  step p2455k24 (by decide +kernel : part f2455 64 24 8=1630941159241)

private theorem p2455k40 : fixed f2455 64 40=5736601756350 :=
  step p2455k32 (by decide +kernel : part f2455 64 32 8=132786780675)

private theorem p2455k48 : fixed f2455 64 48=5738219906262 :=
  step p2455k40 (by decide +kernel : part f2455 64 40 8=1618149912)

private theorem p2455k56 : fixed f2455 64 56=5764615582929 :=
  step p2455k48 (by decide +kernel : part f2455 64 48 8=26395676667)

private theorem p2455k57 : fixed f2455 64 57=5767547057744 :=
  step p2455k56 (by decide +kernel : part f2455 64 56 1=2931474815)

theorem n2455 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)) 64 57=5767547057744 := f2455_eq ▸ p2455k57

private def f2456 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2860647507731) 16000000000), (Rat.mk' (459375) 1024), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2456_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)=f2456 := by decide +kernel

private theorem p2456k8 : fixed f2456 32 8=115396567670 :=
  step (rfl : fixed f2456 32 0=0) (by decide +kernel : part f2456 32 0 8=115396567670)

private theorem p2456k16 : fixed f2456 32 16=232205714628 :=
  step p2456k8 (by decide +kernel : part f2456 32 8 8=116809146958)

private theorem p2456k24 : fixed f2456 32 24=277682739552 :=
  step p2456k16 (by decide +kernel : part f2456 32 16 8=45477024924)

private theorem p2456k29 : fixed f2456 32 29=454484397300 :=
  step p2456k24 (by decide +kernel : part f2456 32 24 5=176801657748)

theorem n2456 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)) 32 29=454484397300 := f2456_eq ▸ p2456k29

private def f2481 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (30625) 128), (Rat.mk' (10969499883) 20000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2481_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2893/5000)=f2481 := by decide +kernel

private theorem p2481k8 : fixed f2481 128 8=377128345455 :=
  step (rfl : fixed f2481 128 0=0) (by decide +kernel : part f2481 128 0 8=377128345455)

private theorem p2481k16 : fixed f2481 128 16=4631683728579 :=
  step p2481k8 (by decide +kernel : part f2481 128 8 8=4254555383124)

private theorem p2481k24 : fixed f2481 128 24=15729121008722 :=
  step p2481k16 (by decide +kernel : part f2481 128 16 8=11097437280143)

private theorem p2481k32 : fixed f2481 128 32=30993360846219 :=
  step p2481k24 (by decide +kernel : part f2481 128 24 8=15264239837497)

private theorem p2481k40 : fixed f2481 128 40=46559445964528 :=
  step p2481k32 (by decide +kernel : part f2481 128 32 8=15566085118309)

private theorem p2481k48 : fixed f2481 128 48=61345271994107 :=
  step p2481k40 (by decide +kernel : part f2481 128 40 8=14785826029579)

private theorem p2481k56 : fixed f2481 128 56=76875281798367 :=
  step p2481k48 (by decide +kernel : part f2481 128 48 8=15530009804260)

private theorem p2481k64 : fixed f2481 128 64=88774778251919 :=
  step p2481k56 (by decide +kernel : part f2481 128 56 8=11899496453552)

private theorem p2481k72 : fixed f2481 128 72=90732183998249 :=
  step p2481k64 (by decide +kernel : part f2481 128 64 8=1957405746330)

private theorem p2481k80 : fixed f2481 128 80=90879480785120 :=
  step p2481k72 (by decide +kernel : part f2481 128 72 8=147296786871)

private theorem p2481k88 : fixed f2481 128 88=90893344988003 :=
  step p2481k80 (by decide +kernel : part f2481 128 80 8=13864202883)

private theorem p2481k96 : fixed f2481 128 96=90912063100253 :=
  step p2481k88 (by decide +kernel : part f2481 128 88 8=18718112250)

private theorem p2481k104 : fixed f2481 128 104=90965380383050 :=
  step p2481k96 (by decide +kernel : part f2481 128 96 8=53317282797)

private theorem p2481k112 : fixed f2481 128 112=91414166537751 :=
  step p2481k104 (by decide +kernel : part f2481 128 104 8=448786154701)

private theorem p2481k115 : fixed f2481 128 115=91603666195649 :=
  step p2481k112 (by decide +kernel : part f2481 128 112 3=189499657898)

theorem n2481 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2893/5000)) 128 115=91603666195649 := f2481_eq ▸ p2481k115

private def f2482 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (3656499961) 12500000), (Rat.mk' (42135) 64), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2482_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (539/1000)=f2482 := by decide +kernel

private theorem p2482k8 : fixed f2482 64 8=278880755073 :=
  step (rfl : fixed f2482 64 0=0) (by decide +kernel : part f2482 64 0 8=278880755073)

private theorem p2482k16 : fixed f2482 64 16=1633446361148 :=
  step p2482k8 (by decide +kernel : part f2482 64 8 8=1354565606075)

private theorem p2482k24 : fixed f2482 64 24=2973071209302 :=
  step p2482k16 (by decide +kernel : part f2482 64 16 8=1339624848154)

private theorem p2482k32 : fixed f2482 64 32=4206585210678 :=
  step p2482k24 (by decide +kernel : part f2482 64 24 8=1233514001376)

private theorem p2482k40 : fixed f2482 64 40=4257324192812 :=
  step p2482k32 (by decide +kernel : part f2482 64 32 8=50738982134)

private theorem p2482k48 : fixed f2482 64 48=4257879940578 :=
  step p2482k40 (by decide +kernel : part f2482 64 40 8=555747766)

private theorem p2482k56 : fixed f2482 64 56=4269215261259 :=
  step p2482k48 (by decide +kernel : part f2482 64 48 8=11335320681)

private theorem p2482k58 : fixed f2482 64 58=4327344251934 :=
  step p2482k56 (by decide +kernel : part f2482 64 56 2=58128990675)

theorem n2482 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (539/1000)) 64 58=4327344251934 := f2482_eq ▸ p2482k58

private def f2483 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (30625) 128), (Rat.mk' (42135) 64), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2483_eq : frame ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)=f2483 := by decide +kernel

private theorem p2483k8 : fixed f2483 32 8=79957483129 :=
  step (rfl : fixed f2483 32 0=0) (by decide +kernel : part f2483 32 0 8=79957483129)

private theorem p2483k16 : fixed f2483 32 16=115998543302 :=
  step p2483k8 (by decide +kernel : part f2483 32 8 8=36041060173)

private theorem p2483k24 : fixed f2483 32 24=126001481044 :=
  step p2483k16 (by decide +kernel : part f2483 32 16 8=10002937742)

private theorem p2483k29 : fixed f2483 32 29=179162719237 :=
  step p2483k24 (by decide +kernel : part f2483 32 24 5=53161238193)

theorem n2483 : fixed (frame ⟨⟨(35/32),(53/40)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)) 32 29=179162719237 := f2483_eq ▸ p2483k29

private def f2492 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (14283) 64), (Rat.mk' (66971680783) 160000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2492_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)=f2492 := by decide +kernel

private theorem p2492k8 : fixed f2492 32 8=152120200632 :=
  step (rfl : fixed f2492 32 0=0) (by decide +kernel : part f2492 32 0 8=152120200632)

private theorem p2492k16 : fixed f2492 32 16=470388983543 :=
  step p2492k8 (by decide +kernel : part f2492 32 8 8=318268782911)

private theorem p2492k24 : fixed f2492 32 24=486162322087 :=
  step p2492k16 (by decide +kernel : part f2492 32 16 8=15773338544)

private theorem p2492k28 : fixed f2492 32 28=491953395538 :=
  step p2492k24 (by decide +kernel : part f2492 32 24 4=5791073451)

theorem n2492 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)) 32 28=491953395538 := f2492_eq ▸ p2492k28

private def f2493 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (4270617) 25600), (Rat.mk' (66971680783) 160000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2493_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3189/5000)=f2493 := by decide +kernel

private theorem p2493k8 : fixed f2493 32 8=124254954381 :=
  step (rfl : fixed f2493 32 0=0) (by decide +kernel : part f2493 32 0 8=124254954381)

private theorem p2493k16 : fixed f2493 32 16=271604983326 :=
  step p2493k8 (by decide +kernel : part f2493 32 8 8=147350028945)

private theorem p2493k24 : fixed f2493 32 24=326696487258 :=
  step p2493k16 (by decide +kernel : part f2493 32 16 8=55091503932)

private theorem p2493k28 : fixed f2493 32 28=385940777920 :=
  step p2493k24 (by decide +kernel : part f2493 32 24 4=59244290662)

theorem n2493 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3189/5000)) 32 28=385940777920 := f2493_eq ▸ p2493k28

private def f2497 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (28702148907) 100000000), (Rat.mk' (1071875) 2048), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2497_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)=f2497 := by decide +kernel

private theorem p2497k8 : fixed f2497 32 8=118488312355 :=
  step (rfl : fixed f2497 32 0=0) (by decide +kernel : part f2497 32 0 8=118488312355)

private theorem p2497k16 : fixed f2497 32 16=295289470307 :=
  step p2497k8 (by decide +kernel : part f2497 32 8 8=176801157952)

private theorem p2497k24 : fixed f2497 32 24=298983752173 :=
  step p2497k16 (by decide +kernel : part f2497 32 16 8=3694281866)

private theorem p2497k29 : fixed f2497 32 29=299870866846 :=
  step p2497k24 (by decide +kernel : part f2497 32 24 5=887114673)

theorem n2497 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)) 32 29=299870866846 := f2497_eq ▸ p2497k29

private def f2498 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (8581942523193) 40000000000), (Rat.mk' (1071875) 2048), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2498_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)=f2498 := by decide +kernel

private theorem p2498k8 : fixed f2498 32 8=91999336797 :=
  step (rfl : fixed f2498 32 0=0) (by decide +kernel : part f2498 32 0 8=91999336797)

private theorem p2498k16 : fixed f2498 32 16=148336933269 :=
  step p2498k8 (by decide +kernel : part f2498 32 8 8=56337596472)

private theorem p2498k24 : fixed f2498 32 24=162458863291 :=
  step p2498k16 (by decide +kernel : part f2498 32 16 8=14121930022)

private theorem p2498k29 : fixed f2498 32 29=217215616774 :=
  step p2498k24 (by decide +kernel : part f2498 32 24 5=54756753483)

theorem n2498 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (5897/10000)) 32 29=217215616774 := f2498_eq ▸ p2498k29

private def f2501 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (91875) 256), (Rat.mk' (98315) 128), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2501_eq : frame ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)=f2501 := by decide +kernel

private theorem p2501k8 : fixed f2501 32 8=90333303518 :=
  step (rfl : fixed f2501 32 0=0) (by decide +kernel : part f2501 32 0 8=90333303518)

private theorem p2501k16 : fixed f2501 32 16=194244384178 :=
  step p2501k8 (by decide +kernel : part f2501 32 8 8=103911080660)

private theorem p2501k24 : fixed f2501 32 24=195288828667 :=
  step p2501k16 (by decide +kernel : part f2501 32 16 8=1044444489)

private theorem p2501k29 : fixed f2501 32 29=197044623178 :=
  step p2501k24 (by decide +kernel : part f2501 32 24 5=1755794511)

theorem n2501 : fixed (frame ⟨⟨(35/32),(53/40)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)) 32 29=197044623178 := f2501_eq ▸ p2501k29

end Borcea.HighDrift.Light.Medium400
