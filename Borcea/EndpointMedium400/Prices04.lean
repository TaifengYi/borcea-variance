import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2002 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (292668943398166449) 2500000000000000), (Rat.mk' (16342668) 78125), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f2002_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7851/10000)=f2002 := by decide +kernel

private theorem p2002k8 : fixed f2002 64 8=334975315344 :=
  step (rfl : fixed f2002 64 0=0) (by decide +kernel : part f2002 64 0 8=334975315344)

private theorem p2002k16 : fixed f2002 64 16=2975775298059 :=
  step p2002k8 (by decide +kernel : part f2002 64 8 8=2640799982715)

private theorem p2002k24 : fixed f2002 64 24=7096884207704 :=
  step p2002k16 (by decide +kernel : part f2002 64 16 8=4121108909645)

private theorem p2002k32 : fixed f2002 64 32=10939853475822 :=
  step p2002k24 (by decide +kernel : part f2002 64 24 8=3842969268118)

private theorem p2002k40 : fixed f2002 64 40=13253840886709 :=
  step p2002k32 (by decide +kernel : part f2002 64 32 8=2313987410887)

private theorem p2002k48 : fixed f2002 64 48=13500673815218 :=
  step p2002k40 (by decide +kernel : part f2002 64 40 8=246832928509)

private theorem p2002k53 : fixed f2002 64 53=13939176685459 :=
  step p2002k48 (by decide +kernel : part f2002 64 48 5=438502870241)

theorem n2002 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7851/10000)) 64 53=13939176685459 := f2002_eq ▸ p2002k53

private def f2003 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (267156051374159649) 2500000000000000), (Rat.mk' (16342668) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2003_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7501/10000)=f2003 := by decide +kernel

private theorem p2003k8 : fixed f2003 64 8=327495890489 :=
  step (rfl : fixed f2003 64 0=0) (by decide +kernel : part f2003 64 0 8=327495890489)

private theorem p2003k16 : fixed f2003 64 16=2743799713302 :=
  step p2003k8 (by decide +kernel : part f2003 64 8 8=2416303822813)

private theorem p2003k24 : fixed f2003 64 24=6260441636450 :=
  step p2003k16 (by decide +kernel : part f2003 64 16 8=3516641923148)

private theorem p2003k32 : fixed f2003 64 32=9984513641711 :=
  step p2003k24 (by decide +kernel : part f2003 64 24 8=3724072005261)

private theorem p2003k40 : fixed f2003 64 40=13339211840511 :=
  step p2003k32 (by decide +kernel : part f2003 64 32 8=3354698198800)

private theorem p2003k48 : fixed f2003 64 48=13810536890925 :=
  step p2003k40 (by decide +kernel : part f2003 64 40 8=471325050414)

private theorem p2003k53 : fixed f2003 64 53=14615641093682 :=
  step p2003k48 (by decide +kernel : part f2003 64 48 5=805104202757)

theorem n2003 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7501/10000)) 64 53=14615641093682 := f2003_eq ▸ p2003k53

private def f2036 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (30603) 256), (Rat.mk' (33237222543) 160000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f2036_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1669/2000)=f2036 := by decide +kernel

private theorem p2036k8 : fixed f2036 64 8=348410580234 :=
  step (rfl : fixed f2036 64 0=0) (by decide +kernel : part f2036 64 0 8=348410580234)

private theorem p2036k16 : fixed f2036 64 16=3403926523652 :=
  step p2036k8 (by decide +kernel : part f2036 64 8 8=3055515943418)

private theorem p2036k24 : fixed f2036 64 24=8696740163812 :=
  step p2036k16 (by decide +kernel : part f2036 64 16 8=5292813640160)

private theorem p2036k32 : fixed f2036 64 32=13274569522721 :=
  step p2036k24 (by decide +kernel : part f2036 64 24 8=4577829358909)

private theorem p2036k40 : fixed f2036 64 40=15312079782371 :=
  step p2036k32 (by decide +kernel : part f2036 64 32 8=2037510259650)

private theorem p2036k48 : fixed f2036 64 48=15473139384117 :=
  step p2036k40 (by decide +kernel : part f2036 64 40 8=161059601746)

private theorem p2036k52 : fixed f2036 64 52=15595707074302 :=
  step p2036k48 (by decide +kernel : part f2036 64 48 4=122567690185)

theorem n2036 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1669/2000)) 64 52=15595707074302 := f2036_eq ▸ p2036k52

private def f2037 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (30603) 256), (Rat.mk' (33237222543) 160000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f2037_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1629/2000)=f2037 := by decide +kernel

private theorem p2037k8 : fixed f2037 32 8=196799235863 :=
  step (rfl : fixed f2037 32 0=0) (by decide +kernel : part f2037 32 0 8=196799235863)

private theorem p2037k16 : fixed f2037 32 16=745495204168 :=
  step p2037k8 (by decide +kernel : part f2037 32 8 8=548695968305)

private theorem p2037k24 : fixed f2037 32 24=922706582425 :=
  step p2037k16 (by decide +kernel : part f2037 32 16 8=177211378257)

private theorem p2037k26 : fixed f2037 32 26=944949138395 :=
  step p2037k24 (by decide +kernel : part f2037 32 24 2=22242555970)

theorem n2037 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1629/2000)) 32 26=944949138395 := f2037_eq ▸ p2037k26

private def f2038 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (14244523947) 100000000), (Rat.mk' (19066446) 78125), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f2038_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7851/10000)=f2038 := by decide +kernel

private theorem p2038k8 : fixed f2038 64 8=338431410236 :=
  step (rfl : fixed f2038 64 0=0) (by decide +kernel : part f2038 64 0 8=338431410236)

private theorem p2038k16 : fixed f2038 64 16=3086857213144 :=
  step p2038k8 (by decide +kernel : part f2038 64 8 8=2748425802908)

private theorem p2038k24 : fixed f2038 64 24=7576927181365 :=
  step p2038k16 (by decide +kernel : part f2038 64 16 8=4490069968221)

private theorem p2038k32 : fixed f2038 64 32=11896824154743 :=
  step p2038k24 (by decide +kernel : part f2038 64 24 8=4319896973378)

private theorem p2038k40 : fixed f2038 64 40=13153248726351 :=
  step p2038k32 (by decide +kernel : part f2038 64 32 8=1256424571608)

private theorem p2038k48 : fixed f2038 64 48=13202889244047 :=
  step p2038k40 (by decide +kernel : part f2038 64 40 8=49640517696)

private theorem p2038k53 : fixed f2038 64 53=13300067608780 :=
  step p2038k48 (by decide +kernel : part f2038 64 48 5=97178364733)

theorem n2038 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7851/10000)) 64 53=13300067608780 := f2038_eq ▸ p2038k53

private def f2039 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (30603) 256), (Rat.mk' (19066446) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2039_eq : frame ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7501/10000)=f2039 := by decide +kernel

private theorem p2039k8 : fixed f2039 32 8=170211559563 :=
  step (rfl : fixed f2039 32 0=0) (by decide +kernel : part f2039 32 0 8=170211559563)

private theorem p2039k16 : fixed f2039 32 16=568593660395 :=
  step p2039k8 (by decide +kernel : part f2039 32 8 8=398382100832)

private theorem p2039k24 : fixed f2039 32 24=765861716234 :=
  step p2039k16 (by decide +kernel : part f2039 32 16 8=197268055839)

private theorem p2039k27 : fixed f2039 32 27=834552472147 :=
  step p2039k24 (by decide +kernel : part f2039 32 24 3=68690755913)

theorem n2039 : fixed (frame ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7501/10000)) 32 27=834552472147 := f2039_eq ▸ p2039k27

private def f2052 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (71407) 512), (Rat.mk' (4748174649) 20000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f2052_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1629/2000)=f2052 := by decide +kernel

private theorem p2052k8 : fixed f2052 64 8=339465947111 :=
  step (rfl : fixed f2052 64 0=0) (by decide +kernel : part f2052 64 0 8=339465947111)

private theorem p2052k16 : fixed f2052 64 16=3110153001093 :=
  step p2052k8 (by decide +kernel : part f2052 64 8 8=2770687053982)

private theorem p2052k24 : fixed f2052 64 24=7585195782962 :=
  step p2052k16 (by decide +kernel : part f2052 64 16 8=4475042781869)

private theorem p2052k32 : fixed f2052 64 32=11629074234610 :=
  step p2052k24 (by decide +kernel : part f2052 64 24 8=4043878451648)

private theorem p2052k40 : fixed f2052 64 40=12897264065767 :=
  step p2052k32 (by decide +kernel : part f2052 64 32 8=1268189831157)

private theorem p2052k48 : fixed f2052 64 48=12941468583400 :=
  step p2052k40 (by decide +kernel : part f2052 64 40 8=44204517633)

private theorem p2052k56 : fixed f2052 64 56=13080777362530 :=
  step p2052k48 (by decide +kernel : part f2052 64 48 8=139308779130)

private theorem p2052k64 : fixed f2052 64 64=13092156895239 :=
  step p2052k56 (by decide +kernel : part f2052 64 56 8=11379532709)

theorem n2052 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1629/2000)) 64 64=13092156895239 := f2052_eq ▸ p2052k64

private def f2053 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (33237222543) 200000000), (Rat.mk' (21790224) 78125), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f2053_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7851/10000)=f2053 := by decide +kernel

private theorem p2053k8 : fixed f2053 64 8=327530310472 :=
  step (rfl : fixed f2053 64 0=0) (by decide +kernel : part f2053 64 0 8=327530310472)

private theorem p2053k16 : fixed f2053 64 16=2731492706023 :=
  step p2053k8 (by decide +kernel : part f2053 64 8 8=2403962395551)

private theorem p2053k24 : fixed f2053 64 24=6057518790212 :=
  step p2053k16 (by decide +kernel : part f2053 64 16 8=3326026084189)

private theorem p2053k32 : fixed f2053 64 32=8712706624181 :=
  step p2053k24 (by decide +kernel : part f2053 64 24 8=2655187833969)

private theorem p2053k40 : fixed f2053 64 40=9313058440334 :=
  step p2053k32 (by decide +kernel : part f2053 64 32 8=600351816153)

private theorem p2053k48 : fixed f2053 64 48=9324199600241 :=
  step p2053k40 (by decide +kernel : part f2053 64 40 8=11141159907)

private theorem p2053k56 : fixed f2053 64 56=9374464787804 :=
  step p2053k48 (by decide +kernel : part f2053 64 48 8=50265187563)

private theorem p2053k64 : fixed f2053 64 64=9378347364396 :=
  step p2053k56 (by decide +kernel : part f2053 64 56 8=3882576592)

theorem n2053 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7851/10000)) 64 64=9378347364396 := f2053_eq ▸ p2053k64

private def f2060 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (71407) 512), (Rat.mk' (21790224) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2060_eq : frame ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7501/10000)=f2060 := by decide +kernel

private theorem p2060k8 : fixed f2060 64 8=305533000900 :=
  step (rfl : fixed f2060 64 0=0) (by decide +kernel : part f2060 64 0 8=305533000900)

private theorem p2060k16 : fixed f2060 64 16=2133743040268 :=
  step p2060k8 (by decide +kernel : part f2060 64 8 8=1828210039368)

private theorem p2060k24 : fixed f2060 64 24=4029536431809 :=
  step p2060k16 (by decide +kernel : part f2060 64 16 8=1895793391541)

private theorem p2060k32 : fixed f2060 64 32=5478500470276 :=
  step p2060k24 (by decide +kernel : part f2060 64 24 8=1448964038467)

private theorem p2060k40 : fixed f2060 64 40=6544246211212 :=
  step p2060k32 (by decide +kernel : part f2060 64 32 8=1065745740936)

private theorem p2060k48 : fixed f2060 64 48=6604146804672 :=
  step p2060k40 (by decide +kernel : part f2060 64 40 8=59900593460)

private theorem p2060k56 : fixed f2060 64 56=7110348375094 :=
  step p2060k48 (by decide +kernel : part f2060 64 48 8=506201570422)

private theorem p2060k64 : fixed f2060 64 64=10229263911114 :=
  step p2060k56 (by decide +kernel : part f2060 64 56 8=3118915536020)

theorem n2060 : fixed (frame ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7501/10000)) 64 64=10229263911114 := f2060_eq ▸ p2060k64

private def f2068 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (3703162391363993571) 40000000000000000), (Rat.mk' (23805) 128), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2068_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(30417/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (1383/2000)=f2068 := by decide +kernel

private theorem p2068k8 : fixed f2068 32 8=182133003704 :=
  step (rfl : fixed f2068 32 0=0) (by decide +kernel : part f2068 32 0 8=182133003704)

private theorem p2068k16 : fixed f2068 32 16=606415256583 :=
  step p2068k8 (by decide +kernel : part f2068 32 8 8=424282252879)

private theorem p2068k24 : fixed f2068 32 24=1056119538318 :=
  step p2068k16 (by decide +kernel : part f2068 32 16 8=449704281735)

theorem n2068 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(30417/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (1383/2000)) 32 24=1056119538318 := f2068_eq ▸ p2068k24

private def f2114 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (20587054991616) 152587890625), (Rat.mk' (6475259961) 32000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3067973) 4000000)⟩

private theorem f2114_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (486/625)=f2114 := by decide +kernel

private theorem p2114k8 : fixed f2114 64 8=341695825250 :=
  step (rfl : fixed f2114 64 0=0) (by decide +kernel : part f2114 64 0 8=341695825250)

private theorem p2114k16 : fixed f2114 64 16=3178430913832 :=
  step p2114k8 (by decide +kernel : part f2114 64 8 8=2836735088582)

private theorem p2114k24 : fixed f2114 64 24=7795716630144 :=
  step p2114k16 (by decide +kernel : part f2114 64 16 8=4617285716312)

private theorem p2114k32 : fixed f2114 64 32=11786750359331 :=
  step p2114k24 (by decide +kernel : part f2114 64 24 8=3991033729187)

private theorem p2114k40 : fixed f2114 64 40=13386968895553 :=
  step p2114k32 (by decide +kernel : part f2114 64 32 8=1600218536222)

private theorem p2114k48 : fixed f2114 64 48=13494623360793 :=
  step p2114k40 (by decide +kernel : part f2114 64 40 8=107654465240)

private theorem p2114k54 : fixed f2114 64 54=13646701568912 :=
  step p2114k48 (by decide +kernel : part f2114 64 48 6=152078208119)

theorem n2114 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (486/625)) 64 54=13646701568912 := f2114_eq ▸ p2114k54

private def f2115 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (77816268750609) 610351562500), (Rat.mk' (6475259961) 32000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2115_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7559/10000)=f2115 := by decide +kernel

private theorem p2115k8 : fixed f2115 32 8=190923902224 :=
  step (rfl : fixed f2115 32 0=0) (by decide +kernel : part f2115 32 0 8=190923902224)

private theorem p2115k16 : fixed f2115 32 16=745675994578 :=
  step p2115k8 (by decide +kernel : part f2115 32 8 8=554752092354)

private theorem p2115k24 : fixed f2115 32 24=928618570906 :=
  step p2115k16 (by decide +kernel : part f2115 32 16 8=182942576328)

private theorem p2115k27 : fixed f2115 32 27=989618309833 :=
  step p2115k24 (by decide +kernel : part f2115 32 24 3=60999738927)

theorem n2115 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7559/10000)) 32 27=989618309833 := f2115_eq ▸ p2115k27

private def f2117 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (22716047251722969) 156250000000000), (Rat.mk' (119025) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2117_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1873/2500)=f2117 := by decide +kernel

private theorem p2117k8 : fixed f2117 64 8=337113829691 :=
  step (rfl : fixed f2117 64 0=0) (by decide +kernel : part f2117 64 0 8=337113829691)

private theorem p2117k16 : fixed f2117 64 16=3030183055395 :=
  step p2117k8 (by decide +kernel : part f2117 64 8 8=2693069225704)

private theorem p2117k24 : fixed f2117 64 24=7210922193678 :=
  step p2117k16 (by decide +kernel : part f2117 64 16 8=4180739138283)

private theorem p2117k32 : fixed f2117 64 32=10773495015754 :=
  step p2117k24 (by decide +kernel : part f2117 64 24 8=3562572822076)

private theorem p2117k40 : fixed f2117 64 40=12065903605448 :=
  step p2117k32 (by decide +kernel : part f2117 64 32 8=1292408589694)

private theorem p2117k48 : fixed f2117 64 48=12142894633347 :=
  step p2117k40 (by decide +kernel : part f2117 64 40 8=76991027899)

private theorem p2117k55 : fixed f2117 64 55=12291558253144 :=
  step p2117k48 (by decide +kernel : part f2117 64 48 7=148663619797)

theorem n2117 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1873/2500)) 64 55=12291558253144 := f2117_eq ▸ p2117k55

private def f2118 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (5350384275835041) 39062500000000), (Rat.mk' (119025) 512), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2118_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)=f2118 := by decide +kernel

private theorem p2118k8 : fixed f2118 64 8=324160586923 :=
  step (rfl : fixed f2118 64 0=0) (by decide +kernel : part f2118 64 0 8=324160586923)

private theorem p2118k16 : fixed f2118 64 16=2656226022742 :=
  step p2118k8 (by decide +kernel : part f2118 64 8 8=2332065435819)

private theorem p2118k24 : fixed f2118 64 24=5919792986530 :=
  step p2118k16 (by decide +kernel : part f2118 64 16 8=3263566963788)

private theorem p2118k32 : fixed f2118 64 32=8921136912105 :=
  step p2118k24 (by decide +kernel : part f2118 64 24 8=3001343925575)

private theorem p2118k40 : fixed f2118 64 40=10502968228685 :=
  step p2118k32 (by decide +kernel : part f2118 64 32 8=1581831316580)

private theorem p2118k48 : fixed f2118 64 48=10630189953888 :=
  step p2118k40 (by decide +kernel : part f2118 64 40 8=127221725203)

private theorem p2118k54 : fixed f2118 64 54=11039880626923 :=
  step p2118k48 (by decide +kernel : part f2118 64 48 6=409690673035)

theorem n2118 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)) 64 54=11039880626923 := f2118_eq ▸ p2118k54

private def f2119 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (43580448) 390625), (Rat.mk' (119025) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2119_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1383/2000)=f2119 := by decide +kernel

private theorem p2119k8 : fixed f2119 128 8=385727196491 :=
  step (rfl : fixed f2119 128 0=0) (by decide +kernel : part f2119 128 0 8=385727196491)

private theorem p2119k16 : fixed f2119 128 16=5072376899624 :=
  step p2119k8 (by decide +kernel : part f2119 128 8 8=4686649703133)

private theorem p2119k24 : fixed f2119 128 24=18885925297395 :=
  step p2119k16 (by decide +kernel : part f2119 128 16 8=13813548397771)

private theorem p2119k32 : fixed f2119 128 32=40710578728778 :=
  step p2119k24 (by decide +kernel : part f2119 128 24 8=21824653431383)

private theorem p2119k40 : fixed f2119 128 40=65394230508957 :=
  step p2119k32 (by decide +kernel : part f2119 128 32 8=24683651780179)

private theorem p2119k48 : fixed f2119 128 48=89233998787842 :=
  step p2119k40 (by decide +kernel : part f2119 128 40 8=23839768278885)

private theorem p2119k56 : fixed f2119 128 56=112117334303307 :=
  step p2119k48 (by decide +kernel : part f2119 128 48 8=22883335515465)

private theorem p2119k64 : fixed f2119 128 64=137618103234723 :=
  step p2119k56 (by decide +kernel : part f2119 128 56 8=25500768931416)

private theorem p2119k72 : fixed f2119 128 72=170299106354544 :=
  step p2119k64 (by decide +kernel : part f2119 128 64 8=32681003119821)

private theorem p2119k80 : fixed f2119 128 80=182956186694864 :=
  step p2119k72 (by decide +kernel : part f2119 128 72 8=12657080340320)

private theorem p2119k88 : fixed f2119 128 88=186145802926549 :=
  step p2119k80 (by decide +kernel : part f2119 128 80 8=3189616231685)

private theorem p2119k96 : fixed f2119 128 96=189888389342327 :=
  step p2119k88 (by decide +kernel : part f2119 128 88 8=3742586415778)

private theorem p2119k104 : fixed f2119 128 104=198229028776182 :=
  step p2119k96 (by decide +kernel : part f2119 128 96 8=8340639433855)

private theorem p2119k108 : fixed f2119 128 108=208902309993530 :=
  step p2119k104 (by decide +kernel : part f2119 128 104 4=10673281217348)

theorem n2119 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1383/2000)) 128 108=208902309993530 := f2119_eq ▸ p2119k108

private def f2146 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (10895112) 78125), (Rat.mk' (19425779883) 80000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2146_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7559/10000)=f2146 := by decide +kernel

private theorem p2146k8 : fixed f2146 128 8=390376101626 :=
  step (rfl : fixed f2146 128 0=0) (by decide +kernel : part f2146 128 0 8=390376101626)

private theorem p2146k16 : fixed f2146 128 16=5333939815415 :=
  step p2146k8 (by decide +kernel : part f2146 128 8 8=4943563713789)

private theorem p2146k24 : fixed f2146 128 24=21032489293990 :=
  step p2146k16 (by decide +kernel : part f2146 128 16 8=15698549478575)

private theorem p2146k32 : fixed f2146 128 32=48444904556107 :=
  step p2146k24 (by decide +kernel : part f2146 128 24 8=27412415262117)

private theorem p2146k40 : fixed f2146 128 40=83029912974986 :=
  step p2146k32 (by decide +kernel : part f2146 128 32 8=34585008418879)

private theorem p2146k48 : fixed f2146 128 48=119634070333242 :=
  step p2146k40 (by decide +kernel : part f2146 128 40 8=36604157358256)

private theorem p2146k56 : fixed f2146 128 56=155693623826782 :=
  step p2146k48 (by decide +kernel : part f2146 128 48 8=36059553493540)

private theorem p2146k64 : fixed f2146 128 64=191007617367130 :=
  step p2146k56 (by decide +kernel : part f2146 128 56 8=35313993540348)

private theorem p2146k72 : fixed f2146 128 72=208530182388139 :=
  step p2146k64 (by decide +kernel : part f2146 128 64 8=17522565021009)

private theorem p2146k80 : fixed f2146 128 80=211819751167010 :=
  step p2146k72 (by decide +kernel : part f2146 128 72 8=3289568778871)

private theorem p2146k88 : fixed f2146 128 88=212273799801493 :=
  step p2146k80 (by decide +kernel : part f2146 128 80 8=454048634483)

private theorem p2146k96 : fixed f2146 128 96=212729271624872 :=
  step p2146k88 (by decide +kernel : part f2146 128 88 8=455471823379)

private theorem p2146k104 : fixed f2146 128 104=213847080943360 :=
  step p2146k96 (by decide +kernel : part f2146 128 96 8=1117809318488)

private theorem p2146k108 : fixed f2146 128 108=215520433376124 :=
  step p2146k104 (by decide +kernel : part f2146 128 104 4=1673352432764)

theorem n2146 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7559/10000)) 128 108=215520433376124 := f2146_eq ▸ p2146k108

private def f2147 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (6475259961) 40000000), (Rat.mk' (71415) 256), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2147_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)=f2147 := by decide +kernel

private theorem p2147k8 : fixed f2147 64 8=330217395180 :=
  step (rfl : fixed f2147 64 0=0) (by decide +kernel : part f2147 64 0 8=330217395180)

private theorem p2147k16 : fixed f2147 64 16=2841118119743 :=
  step p2147k8 (by decide +kernel : part f2147 64 8 8=2510900724563)

private theorem p2147k24 : fixed f2147 64 24=6689980489233 :=
  step p2147k16 (by decide +kernel : part f2147 64 16 8=3848862369490)

private theorem p2147k32 : fixed f2147 64 32=10462046246615 :=
  step p2147k24 (by decide +kernel : part f2147 64 24 8=3772065757382)

private theorem p2147k40 : fixed f2147 64 40=11283055975064 :=
  step p2147k32 (by decide +kernel : part f2147 64 32 8=821009728449)

private theorem p2147k48 : fixed f2147 64 48=11311848186468 :=
  step p2147k40 (by decide +kernel : part f2147 64 40 8=28792211404)

private theorem p2147k55 : fixed f2147 64 55=11481860892508 :=
  step p2147k48 (by decide +kernel : part f2147 64 48 7=170012706040)

theorem n2147 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)) 64 55=11481860892508 := f2147_eq ▸ p2147k55

private def f2148 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (10895112) 78125), (Rat.mk' (71415) 256), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2148_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1383/2000)=f2148 := by decide +kernel

private theorem p2148k8 : fixed f2148 32 8=148811037064 :=
  step (rfl : fixed f2148 32 0=0) (by decide +kernel : part f2148 32 0 8=148811037064)

private theorem p2148k16 : fixed f2148 32 16=409758582265 :=
  step p2148k8 (by decide +kernel : part f2148 32 8 8=260947545201)

private theorem p2148k24 : fixed f2148 32 24=526124908487 :=
  step p2148k16 (by decide +kernel : part f2148 32 16 8=116366326222)

private theorem p2148k28 : fixed f2148 32 28=646309463225 :=
  step p2148k24 (by decide +kernel : part f2148 32 24 4=120184554738)

theorem n2148 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1383/2000)) 32 28=646309463225 := f2148_eq ▸ p2148k28

private def f2161 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (65370672) 390625), (Rat.mk' (166635) 512), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2161_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)=f2161 := by decide +kernel

private theorem p2161k8 : fixed f2161 128 8=386549229734 :=
  step (rfl : fixed f2161 128 0=0) (by decide +kernel : part f2161 128 0 8=386549229734)

private theorem p2161k16 : fixed f2161 128 16=5119010792243 :=
  step p2161k8 (by decide +kernel : part f2161 128 8 8=4732461562509)

private theorem p2161k24 : fixed f2161 128 24=19265007760715 :=
  step p2161k16 (by decide +kernel : part f2161 128 16 8=14145996968472)

private theorem p2161k32 : fixed f2161 128 32=42047255898959 :=
  step p2161k24 (by decide +kernel : part f2161 128 24 8=22782248138244)

private theorem p2161k40 : fixed f2161 128 40=68336274257770 :=
  step p2161k32 (by decide +kernel : part f2161 128 32 8=26289018358811)

private theorem p2161k48 : fixed f2161 128 48=93951155990554 :=
  step p2161k40 (by decide +kernel : part f2161 128 40 8=25614881732784)

private theorem p2161k56 : fixed f2161 128 56=117678658997755 :=
  step p2161k48 (by decide +kernel : part f2161 128 48 8=23727503007201)

private theorem p2161k64 : fixed f2161 128 64=139752524138111 :=
  step p2161k56 (by decide +kernel : part f2161 128 56 8=22073865140356)

private theorem p2161k72 : fixed f2161 128 72=148076321290707 :=
  step p2161k64 (by decide +kernel : part f2161 128 64 8=8323797152596)

private theorem p2161k80 : fixed f2161 128 80=149188929793189 :=
  step p2161k72 (by decide +kernel : part f2161 128 72 8=1112608502482)

private theorem p2161k88 : fixed f2161 128 88=149297004517234 :=
  step p2161k80 (by decide +kernel : part f2161 128 80 8=108074724045)

private theorem p2161k96 : fixed f2161 128 96=149406209259854 :=
  step p2161k88 (by decide +kernel : part f2161 128 88 8=109204742620)

private theorem p2161k104 : fixed f2161 128 104=149705002488625 :=
  step p2161k96 (by decide +kernel : part f2161 128 96 8=298793228771)

private theorem p2161k109 : fixed f2161 128 109=150475821441538 :=
  step p2161k104 (by decide +kernel : part f2161 128 104 5=770818952913)

theorem n2161 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)) 128 109=150475821441538 := f2161_eq ▸ p2161k109

private def f2162 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (1221614433) 9765625), (Rat.mk' (166635) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2162_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (1383/2000)=f2162 := by decide +kernel

private theorem p2162k8 : fixed f2162 128 8=382825434018 :=
  step (rfl : fixed f2162 128 0=0) (by decide +kernel : part f2162 128 0 8=382825434018)

private theorem p2162k16 : fixed f2162 128 16=4914729590871 :=
  step p2162k8 (by decide +kernel : part f2162 128 8 8=4531904156853)

private theorem p2162k24 : fixed f2162 128 24=17651302246526 :=
  step p2162k16 (by decide +kernel : part f2162 128 16 8=12736572655655)

private theorem p2162k32 : fixed f2162 128 32=36483165501581 :=
  step p2162k24 (by decide +kernel : part f2162 128 24 8=18831863255055)

private theorem p2162k40 : fixed f2162 128 40=56174392302900 :=
  step p2162k32 (by decide +kernel : part f2162 128 32 8=19691226801319)

private theorem p2162k48 : fixed f2162 128 48=73707471489153 :=
  step p2162k40 (by decide +kernel : part f2162 128 40 8=17533079186253)

private theorem p2162k56 : fixed f2162 128 56=89370642214863 :=
  step p2162k48 (by decide +kernel : part f2162 128 48 8=15663170725710)

private theorem p2162k64 : fixed f2162 128 64=106029177304262 :=
  step p2162k56 (by decide +kernel : part f2162 128 56 8=16658535089399)

private theorem p2162k72 : fixed f2162 128 72=126924073449925 :=
  step p2162k64 (by decide +kernel : part f2162 128 64 8=20894896145663)

private theorem p2162k80 : fixed f2162 128 80=133900260541291 :=
  step p2162k72 (by decide +kernel : part f2162 128 72 8=6976187091366)

private theorem p2162k88 : fixed f2162 128 88=135299547515310 :=
  step p2162k80 (by decide +kernel : part f2162 128 80 8=1399286974019)

private theorem p2162k96 : fixed f2162 128 96=136886039416599 :=
  step p2162k88 (by decide +kernel : part f2162 128 88 8=1586491901289)

private theorem p2162k104 : fixed f2162 128 104=140599772373378 :=
  step p2162k96 (by decide +kernel : part f2162 128 96 8=3713732956779)

private theorem p2162k109 : fixed f2162 128 109=147915855095493 :=
  step p2162k104 (by decide +kernel : part f2162 128 104 5=7316082722115)

theorem n2162 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (1383/2000)) 128 109=147915855095493 := f2162_eq ▸ p2162k109

end Borcea.HighDrift.Light.Medium400
