import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (107939) 5625), (Rat.mk' (199) 4), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4_eq : frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4 := by decide +kernel

private theorem p4k4 : fixed f4 8 4=8152640797 :=
  step (rfl : fixed f4 8 0=0) (by decide +kernel : part f4 8 0 4=8152640797)

theorem n4 : fixed (frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 8 4=8152640797 := f4_eq ▸ p4k4

private def f15 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (513897579) 16000000), (Rat.mk' (72237) 1250), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f15_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (69/80)=f15 := by decide +kernel

private theorem p15k8 : fixed f15 16 8=107315496587 :=
  step (rfl : fixed f15 16 0=0) (by decide +kernel : part f15 16 0 8=107315496587)

private theorem p15k11 : fixed f15 16 11=206486115890 :=
  step p15k8 (by decide +kernel : part f15 16 8 3=99170619303)

theorem n15 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (69/80)) 16 11=206486115890 := f15_eq ▸ p15k11

private def f16 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (484538171) 16000000), (Rat.mk' (72237) 1250), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f16_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (67/80)=f16 := by decide +kernel

private theorem p16k8 : fixed f16 16 8=83004257135 :=
  step (rfl : fixed f16 16 0=0) (by decide +kernel : part f16 16 0 8=83004257135)

private theorem p16k11 : fixed f16 16 11=126202687280 :=
  step p16k8 (by decide +kernel : part f16 16 8 3=43198430145)

theorem n16 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(11/16),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (67/80)) 16 11=126202687280 := f16_eq ▸ p16k11

private def f26 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (172248219) 4000000), (Rat.mk' (1318773) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f26_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (69/80)=f26 := by decide +kernel

private theorem p26k8 : fixed f26 64 8=362130675303 :=
  step (rfl : fixed f26 64 0=0) (by decide +kernel : part f26 64 0 8=362130675303)

private theorem p26k16 : fixed f26 64 16=3975494905019 :=
  step p26k8 (by decide +kernel : part f26 64 8 8=3613364229716)

private theorem p26k24 : fixed f26 64 24=12019146604834 :=
  step p26k16 (by decide +kernel : part f26 64 16 8=8043651699815)

private theorem p26k32 : fixed f26 64 32=22638824899259 :=
  step p26k24 (by decide +kernel : part f26 64 24 8=10619678294425)

private theorem p26k40 : fixed f26 64 40=37963657532789 :=
  step p26k32 (by decide +kernel : part f26 64 32 8=15324832633530)

private theorem p26k45 : fixed f26 64 45=46434734909937 :=
  step p26k40 (by decide +kernel : part f26 64 40 5=8471077377148)

theorem n26 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (69/80)) 64 45=46434734909937 := f26_eq ▸ p26k45

private def f27 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (190881899) 4000000), (Rat.mk' (597) 8), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f27_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (17/20)=f27 := by decide +kernel

private theorem p27k8 : fixed f27 64 8=357295128183 :=
  step (rfl : fixed f27 64 0=0) (by decide +kernel : part f27 64 0 8=357295128183)

private theorem p27k16 : fixed f27 64 16=3770933194350 :=
  step p27k8 (by decide +kernel : part f27 64 8 8=3413638066167)

private theorem p27k24 : fixed f27 64 24=10842863578717 :=
  step p27k16 (by decide +kernel : part f27 64 16 8=7071930384367)

private theorem p27k32 : fixed f27 64 32=19465191360521 :=
  step p27k24 (by decide +kernel : part f27 64 24 8=8622327781804)

private theorem p27k40 : fixed f27 64 40=31409202127555 :=
  step p27k32 (by decide +kernel : part f27 64 32 8=11944010767034)

private theorem p27k47 : fixed f27 64 47=40726564614096 :=
  step p27k40 (by decide +kernel : part f27 64 40 7=9317362486541)

theorem n27 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(23/32),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (17/20)) 64 47=40726564614096 := f27_eq ▸ p27k47

private def f28 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (39398931) 1000000), (Rat.mk' (597) 8), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f28_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (33/40)=f28 := by decide +kernel

private theorem p28k8 : fixed f28 32 8=238634260110 :=
  step (rfl : fixed f28 32 0=0) (by decide +kernel : part f28 32 0 8=238634260110)

private theorem p28k16 : fixed f28 32 16=1086737723488 :=
  step p28k8 (by decide +kernel : part f28 32 8 8=848103463378)

private theorem p28k24 : fixed f28 32 24=2164408692486 :=
  step p28k16 (by decide +kernel : part f28 32 16 8=1077670968998)

theorem n28 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (33/40)) 32 24=2164408692486 := f28_eq ▸ p28k24

private def f29 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (143594451) 4000000), (Rat.mk' (597) 8), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f29_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (63/80)=f29 := by decide +kernel

private theorem p29k6 : fixed f29 8 6=10068644557 :=
  step (rfl : fixed f29 8 0=0) (by decide +kernel : part f29 8 0 6=10068644557)

theorem n29 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (63/80)) 8 6=10068644557 := f29_eq ▸ p29k6

private def f35 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5289011) 160000), (Rat.mk' (168553) 2500), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f35_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ : Slab).box) (7/8)=f35 := by decide +kernel

private theorem p35k8 : fixed f35 16 8=107761086715 :=
  step (rfl : fixed f35 16 0=0) (by decide +kernel : part f35 16 0 8=107761086715)

private theorem p35k11 : fixed f35 16 11=150770605951 :=
  step p35k8 (by decide +kernel : part f35 16 8 3=43009519236)

theorem n35 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,0⟩ : Slab).box) (7/8)) 16 11=150770605951 := f35_eq ▸ p35k11

private def f38 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (8743059) 250000), (Rat.mk' (4106683) 80000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f38_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (9/10)=f38 := by decide +kernel

private theorem p38k8 : fixed f38 64 8=370670700818 :=
  step (rfl : fixed f38 64 0=0) (by decide +kernel : part f38 64 0 8=370670700818)

private theorem p38k16 : fixed f38 64 16=4360479337009 :=
  step p38k8 (by decide +kernel : part f38 64 8 8=3989808636191)

private theorem p38k24 : fixed f38 64 24=14425034064345 :=
  step p38k16 (by decide +kernel : part f38 64 16 8=10064554727336)

private theorem p38k32 : fixed f38 64 32=29666483828646 :=
  step p38k24 (by decide +kernel : part f38 64 24 8=15241449764301)

private theorem p38k40 : fixed f38 64 40=53259207774066 :=
  step p38k32 (by decide +kernel : part f38 64 32 8=23592723945420)

private theorem p38k42 : fixed f38 64 42=59373213471640 :=
  step p38k40 (by decide +kernel : part f38 64 40 2=6114005697574)

theorem n38 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (9/10)) 64 42=59373213471640 := f38_eq ▸ p38k42

private def f39 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10205109) 250000), (Rat.mk' (2341633) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f39_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (9/10)=f39 := by decide +kernel

private theorem p39k8 : fixed f39 32 8=266220052966 :=
  step (rfl : fixed f39 32 0=0) (by decide +kernel : part f39 32 0 8=266220052966)

private theorem p39k16 : fixed f39 32 16=1639361346500 :=
  step p39k8 (by decide +kernel : part f39 32 8 8=1373141293534)

private theorem p39k21 : fixed f39 32 21=3147525811610 :=
  step p39k16 (by decide +kernel : part f39 32 16 5=1508164465110)

theorem n39 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (9/10)) 32 21=3147525811610 := f39_eq ▸ p39k21

private def f41 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (24628331) 640000), (Rat.mk' (295603) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f41_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (7/8)=f41 := by decide +kernel

private theorem p41k8 : fixed f41 128 8=398267584997 :=
  step (rfl : fixed f41 128 0=0) (by decide +kernel : part f41 128 0 8=398267584997)

private theorem p41k16 : fixed f41 128 16=5805190447810 :=
  step p41k8 (by decide +kernel : part f41 128 8 8=5406922862813)

private theorem p41k24 : fixed f41 128 24=25276563911016 :=
  step p41k16 (by decide +kernel : part f41 128 16 8=19471373463206)

private theorem p41k32 : fixed f41 128 32=65614362065180 :=
  step p41k24 (by decide +kernel : part f41 128 24 8=40337798154164)

private theorem p41k40 : fixed f41 128 40=127442951534911 :=
  step p41k32 (by decide +kernel : part f41 128 32 8=61828589469731)

private theorem p41k48 : fixed f41 128 48=206823609679650 :=
  step p41k40 (by decide +kernel : part f41 128 40 8=79380658144739)

private theorem p41k56 : fixed f41 128 56=299668423255352 :=
  step p41k48 (by decide +kernel : part f41 128 48 8=92844813575702)

private theorem p41k64 : fixed f41 128 64=405842307177309 :=
  step p41k56 (by decide +kernel : part f41 128 56 8=106173883921957)

private theorem p41k72 : fixed f41 128 72=532896468173474 :=
  step p41k64 (by decide +kernel : part f41 128 64 8=127054160996165)

private theorem p41k80 : fixed f41 128 80=700819034367005 :=
  step p41k72 (by decide +kernel : part f41 128 72 8=167922566193531)

private theorem p41k87 : fixed f41 128 87=818329449350531 :=
  step p41k80 (by decide +kernel : part f41 128 80 7=117510414983526)

theorem n41 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (7/8)) 128 87=818329449350531 := f41_eq ▸ p41k87

private def f42 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (28746781) 640000), (Rat.mk' (168553) 2500), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f42_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (7/8)=f42 := by decide +kernel

private theorem p42k8 : fixed f42 32 8=255214001957 :=
  step (rfl : fixed f42 32 0=0) (by decide +kernel : part f42 32 0 8=255214001957)

private theorem p42k16 : fixed f42 32 16=1443333448981 :=
  step p42k8 (by decide +kernel : part f42 32 8 8=1188119447024)

private theorem p42k22 : fixed f42 32 22=2865165282353 :=
  step p42k16 (by decide +kernel : part f42 32 16 6=1421831833372)

theorem n42 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (7/8)) 32 22=2865165282353 := f42_eq ▸ p42k22

private def f43 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (323817) 10000), (Rat.mk' (168553) 2500), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f43_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f43 := by decide +kernel

private theorem p43k8 : fixed f43 32 8=262216361468 :=
  step (rfl : fixed f43 32 0=0) (by decide +kernel : part f43 32 0 8=262216361468)

private theorem p43k16 : fixed f43 32 16=1448322884066 :=
  step p43k8 (by decide +kernel : part f43 32 8 8=1186106522598)

private theorem p43k22 : fixed f43 32 22=2645714985206 :=
  step p43k16 (by decide +kernel : part f43 32 16 6=1197392101140)

theorem n43 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 32 22=2645714985206 := f43_eq ▸ p43k22

private def f44 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (323817) 10000), (Rat.mk' (168553) 2500), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f44_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f44 := by decide +kernel

private theorem p44k8 : fixed f44 16 8=75218545121 :=
  step (rfl : fixed f44 16 0=0) (by decide +kernel : part f44 16 0 8=75218545121)

private theorem p44k11 : fixed f44 16 11=109493255278 :=
  step p44k8 (by decide +kernel : part f44 16 8 3=34274710157)

theorem n44 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 16 11=109493255278 := f44_eq ▸ p44k11

private def f48 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (108537) 2500), (Rat.mk' (5396587) 80000), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f48_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,349⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f48 := by decide +kernel

private theorem p48k8 : fixed f48 64 8=361752964304 :=
  step (rfl : fixed f48 64 0=0) (by decide +kernel : part f48 64 0 8=361752964304)

private theorem p48k16 : fixed f48 64 16=3959173204405 :=
  step p48k8 (by decide +kernel : part f48 64 8 8=3597420240101)

private theorem p48k24 : fixed f48 64 24=11922572196044 :=
  step p48k16 (by decide +kernel : part f48 64 16 8=7963398991639)

private theorem p48k32 : fixed f48 64 32=22370545857907 :=
  step p48k24 (by decide +kernel : part f48 64 24 8=10447973661863)

private theorem p48k40 : fixed f48 64 40=37390155848556 :=
  step p48k32 (by decide +kernel : part f48 64 32 8=15019609990649)

private theorem p48k45 : fixed f48 64 45=45648211600569 :=
  step p48k40 (by decide +kernel : part f48 64 40 5=8258055752013)

theorem n48 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,349⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 64 45=45648211600569 := f48_eq ▸ p48k45

private def f49 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (126687) 2500), (Rat.mk' (3077137) 40000), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f49_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨349,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f49 := by decide +kernel

private theorem p49k8 : fixed f49 32 8=240495065828 :=
  step (rfl : fixed f49 32 0=0) (by decide +kernel : part f49 32 0 8=240495065828)

private theorem p49k16 : fixed f49 32 16=1210239800464 :=
  step p49k8 (by decide +kernel : part f49 32 8 8=969744734636)

private theorem p49k23 : fixed f49 32 23=2423676412256 :=
  step p49k16 (by decide +kernel : part f49 32 16 7=1213436611792)

theorem n49 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨349,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 32 23=2423676412256 := f49_eq ▸ p49k23

end Borcea.HighDrift.Light.Ninety299
