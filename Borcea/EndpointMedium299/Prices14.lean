import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2315 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1093293488339) 8000000000), (Rat.mk' (8427) 32), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2315_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(5/16),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)=f2315 := by decide +kernel

private theorem p2315k8 : fixed f2315 32 8=154792360440 :=
  step (rfl : fixed f2315 32 0=0) (by decide +kernel : part f2315 32 0 8=154792360440)

private theorem p2315k16 : fixed f2315 32 16=458246925044 :=
  step p2315k8 (by decide +kernel : part f2315 32 8 8=303454564604)

private theorem p2315k24 : fixed f2315 32 24=769825291235 :=
  step p2315k16 (by decide +kernel : part f2315 32 16 8=311578366191)

theorem n2315 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(5/16),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)) 32 24=769825291235 := f2315_eq ▸ p2315k24

private def f2322 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1098825) 8192), (Rat.mk' (25595499727) 100000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2322_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2893/5000)=f2322 := by decide +kernel

private theorem p2322k8 : fixed f2322 64 8=342330886344 :=
  step (rfl : fixed f2322 64 0=0) (by decide +kernel : part f2322 64 0 8=342330886344)

private theorem p2322k16 : fixed f2322 64 16=3083469178987 :=
  step p2322k8 (by decide +kernel : part f2322 64 8 8=2741138292643)

private theorem p2322k24 : fixed f2322 64 24=6863990395206 :=
  step p2322k16 (by decide +kernel : part f2322 64 16 8=3780521216219)

private theorem p2322k32 : fixed f2322 64 32=9382838339893 :=
  step p2322k24 (by decide +kernel : part f2322 64 24 8=2518847944687)

private theorem p2322k40 : fixed f2322 64 40=11365556057220 :=
  step p2322k32 (by decide +kernel : part f2322 64 32 8=1982717717327)

private theorem p2322k48 : fixed f2322 64 48=12099450532387 :=
  step p2322k40 (by decide +kernel : part f2322 64 40 8=733894475167)

private theorem p2322k50 : fixed f2322 64 50=12449246295241 :=
  step p2322k48 (by decide +kernel : part f2322 64 48 2=349795762854)

theorem n2322 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2893/5000)) 64 50=12449246295241 := f2322_eq ▸ p2322k50

private def f2327 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (584640668339) 4096000000), (Rat.mk' (649795597801) 3200000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (2039473203) 2500000000)⟩

private theorem f2327_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6317/10000)=f2327 := by decide +kernel

private theorem p2327k8 : fixed f2327 64 8=339648708500 :=
  step (rfl : fixed f2327 64 0=0) (by decide +kernel : part f2327 64 0 8=339648708500)

private theorem p2327k16 : fixed f2327 64 16=3149657194038 :=
  step p2327k8 (by decide +kernel : part f2327 64 8 8=2810008485538)

private theorem p2327k24 : fixed f2327 64 24=8052312475851 :=
  step p2327k16 (by decide +kernel : part f2327 64 16 8=4902655281813)

private theorem p2327k32 : fixed f2327 64 32=13471641173171 :=
  step p2327k24 (by decide +kernel : part f2327 64 24 8=5419328697320)

private theorem p2327k40 : fixed f2327 64 40=15699106960004 :=
  step p2327k32 (by decide +kernel : part f2327 64 32 8=2227465786833)

private theorem p2327k48 : fixed f2327 64 48=16061520259648 :=
  step p2327k40 (by decide +kernel : part f2327 64 40 8=362413299644)

private theorem p2327k49 : fixed f2327 64 49=16106651715913 :=
  step p2327k48 (by decide +kernel : part f2327 64 48 1=45131456265)

theorem n2327 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6317/10000)) 64 49=16106651715913 := f2327_eq ▸ p2327k49

private def f2328 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (563729589059) 4096000000), (Rat.mk' (649795597801) 3200000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (3657669) 4000000)⟩

private theorem f2328_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6203/10000)=f2328 := by decide +kernel

private theorem p2328k8 : fixed f2328 64 8=333483254260 :=
  step (rfl : fixed f2328 64 0=0) (by decide +kernel : part f2328 64 0 8=333483254260)

private theorem p2328k16 : fixed f2328 64 16=2966576704477 :=
  step p2328k8 (by decide +kernel : part f2328 64 8 8=2633093450217)

private theorem p2328k24 : fixed f2328 64 24=7402402835210 :=
  step p2328k16 (by decide +kernel : part f2328 64 16 8=4435826130733)

private theorem p2328k32 : fixed f2328 64 32=12666942499770 :=
  step p2328k24 (by decide +kernel : part f2328 64 24 8=5264539664560)

private theorem p2328k40 : fixed f2328 64 40=15258540828690 :=
  step p2328k32 (by decide +kernel : part f2328 64 32 8=2591598328920)

private theorem p2328k48 : fixed f2328 64 48=15736174344761 :=
  step p2328k40 (by decide +kernel : part f2328 64 40 8=477633516071)

private theorem p2328k49 : fixed f2328 64 49=15846985535531 :=
  step p2328k48 (by decide +kernel : part f2328 64 48 1=110811190770)

theorem n2328 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6203/10000)) 64 49=15846985535531 := f2328_eq ▸ p2328k49

private def f2329 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (13197682687) 81920000), (Rat.mk' (92827942543) 400000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (3657669) 4000000)⟩

private theorem f2329_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (6203/10000)=f2329 := by decide +kernel

private theorem p2329k8 : fixed f2329 64 8=331699408722 :=
  step (rfl : fixed f2329 64 0=0) (by decide +kernel : part f2329 64 0 8=331699408722)

private theorem p2329k16 : fixed f2329 64 16=2907032346516 :=
  step p2329k8 (by decide +kernel : part f2329 64 8 8=2575332937794)

private theorem p2329k24 : fixed f2329 64 24=7109744156922 :=
  step p2329k16 (by decide +kernel : part f2329 64 16 8=4202711810406)

private theorem p2329k32 : fixed f2329 64 32=11807892136327 :=
  step p2329k24 (by decide +kernel : part f2329 64 24 8=4698147979405)

private theorem p2329k40 : fixed f2329 64 40=13109645026821 :=
  step p2329k32 (by decide +kernel : part f2329 64 32 8=1301752890494)

private theorem p2329k48 : fixed f2329 64 48=13250106620565 :=
  step p2329k40 (by decide +kernel : part f2329 64 40 8=140461593744)

private theorem p2329k49 : fixed f2329 64 49=13283170344660 :=
  step p2329k48 (by decide +kernel : part f2329 64 48 1=33063724095)

theorem n2329 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (6203/10000)) 64 49=13283170344660 := f2329_eq ▸ p2329k49

private def f2332 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (11895237780153) 80000000000), (Rat.mk' (179168498089) 800000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1047135651) 1250000000)⟩

private theorem f2332_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6091/10000)=f2332 := by decide +kernel

private theorem p2332k8 : fixed f2332 128 8=389524504527 :=
  step (rfl : fixed f2332 128 0=0) (by decide +kernel : part f2332 128 0 8=389524504527)

private theorem p2332k16 : fixed f2332 128 16=5283854970573 :=
  step p2332k8 (by decide +kernel : part f2332 128 8 8=4894330466046)

private theorem p2332k24 : fixed f2332 128 24=20637857278733 :=
  step p2332k16 (by decide +kernel : part f2332 128 16 8=15354002308160)

private theorem p2332k32 : fixed f2332 128 32=47116275954309 :=
  step p2332k24 (by decide +kernel : part f2332 128 24 8=26478418675576)

private theorem p2332k40 : fixed f2332 128 40=80366557187250 :=
  step p2332k32 (by decide +kernel : part f2332 128 32 8=33250281232941)

private theorem p2332k48 : fixed f2332 128 48=115964277121578 :=
  step p2332k40 (by decide +kernel : part f2332 128 40 8=35597719934328)

private theorem p2332k56 : fixed f2332 128 56=152169920620442 :=
  step p2332k48 (by decide +kernel : part f2332 128 48 8=36205643498864)

private theorem p2332k64 : fixed f2332 128 64=189582148521368 :=
  step p2332k56 (by decide +kernel : part f2332 128 56 8=37412227900926)

private theorem p2332k72 : fixed f2332 128 72=212313145101753 :=
  step p2332k64 (by decide +kernel : part f2332 128 64 8=22730996580385)

private theorem p2332k80 : fixed f2332 128 80=217531565786832 :=
  step p2332k72 (by decide +kernel : part f2332 128 72 8=5218420685079)

private theorem p2332k88 : fixed f2332 128 88=219119328246752 :=
  step p2332k80 (by decide +kernel : part f2332 128 80 8=1587762459920)

private theorem p2332k96 : fixed f2332 128 96=221439186850026 :=
  step p2332k88 (by decide +kernel : part f2332 128 88 8=2319858603274)

private theorem p2332k100 : fixed f2332 128 100=222354226545591 :=
  step p2332k96 (by decide +kernel : part f2332 128 96 4=915039695565)

theorem n2332 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6091/10000)) 128 100=222354226545591 := f2332_eq ▸ p2332k100

private def f2333 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (11895237780153) 80000000000), (Rat.mk' (179168498089) 800000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1877973) 2000000)⟩

private theorem f2333_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (5981/10000)=f2333 := by decide +kernel

private theorem p2333k8 : fixed f2333 64 8=328109932607 :=
  step (rfl : fixed f2333 64 0=0) (by decide +kernel : part f2333 64 0 8=328109932607)

private theorem p2333k16 : fixed f2333 64 16=2806953076277 :=
  step p2333k8 (by decide +kernel : part f2333 64 8 8=2478843143670)

private theorem p2333k24 : fixed f2333 64 24=6781654396493 :=
  step p2333k16 (by decide +kernel : part f2333 64 16 8=3974701320216)

private theorem p2333k32 : fixed f2333 64 32=11509798955775 :=
  step p2333k24 (by decide +kernel : part f2333 64 24 8=4728144559282)

private theorem p2333k40 : fixed f2333 64 40=13540233595918 :=
  step p2333k32 (by decide +kernel : part f2333 64 32 8=2030434640143)

private theorem p2333k48 : fixed f2333 64 48=13890498909625 :=
  step p2333k40 (by decide +kernel : part f2333 64 40 8=350265313707)

private theorem p2333k50 : fixed f2333 64 50=14060148249436 :=
  step p2333k48 (by decide +kernel : part f2333 64 48 2=169649339811)

theorem n2333 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (5981/10000)) 64 50=14060148249436 := f2333_eq ▸ p2333k50

private def f2334 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (278483827629) 1600000000), (Rat.mk' (25595499727) 100000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1877973) 2000000)⟩

private theorem f2334_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (5981/10000)=f2334 := by decide +kernel

private theorem p2334k8 : fixed f2334 64 8=326240766765 :=
  step (rfl : fixed f2334 64 0=0) (by decide +kernel : part f2334 64 0 8=326240766765)

private theorem p2334k16 : fixed f2334 64 16=2747361426265 :=
  step p2334k8 (by decide +kernel : part f2334 64 8 8=2421120659500)

private theorem p2334k24 : fixed f2334 64 24=6510057352101 :=
  step p2334k16 (by decide +kernel : part f2334 64 16 8=3762695925836)

private theorem p2334k32 : fixed f2334 64 32=10674956390008 :=
  step p2334k24 (by decide +kernel : part f2334 64 24 8=4164899037907)

private theorem p2334k40 : fixed f2334 64 40=11655986313426 :=
  step p2334k32 (by decide +kernel : part f2334 64 32 8=981029923418)

private theorem p2334k48 : fixed f2334 64 48=11752669545212 :=
  step p2334k40 (by decide +kernel : part f2334 64 40 8=96683231786)

private theorem p2334k50 : fixed f2334 64 50=11800820703545 :=
  step p2334k48 (by decide +kernel : part f2334 64 48 2=48151158333)

theorem n2334 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (5981/10000)) 64 50=11800820703545 := f2334_eq ▸ p2334k50

private def f2337 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (1098825) 8192), (Rat.mk' (649795597801) 3200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2337_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (3001/5000)=f2337 := by decide +kernel

private theorem p2337k8 : fixed f2337 64 8=327046017226 :=
  step (rfl : fixed f2337 64 0=0) (by decide +kernel : part f2337 64 0 8=327046017226)

private theorem p2337k16 : fixed f2337 64 16=2765839708087 :=
  step p2337k8 (by decide +kernel : part f2337 64 8 8=2438793690861)

private theorem p2337k24 : fixed f2337 64 24=6667517656680 :=
  step p2337k16 (by decide +kernel : part f2337 64 16 8=3901677948593)

private theorem p2337k32 : fixed f2337 64 32=12496120131963 :=
  step p2337k24 (by decide +kernel : part f2337 64 24 8=5828602475283)

private theorem p2337k40 : fixed f2337 64 40=15372436470030 :=
  step p2337k32 (by decide +kernel : part f2337 64 32 8=2876316338067)

private theorem p2337k48 : fixed f2337 64 48=15945634249509 :=
  step p2337k40 (by decide +kernel : part f2337 64 40 8=573197779479)

private theorem p2337k49 : fixed f2337 64 49=16078325906334 :=
  step p2337k48 (by decide +kernel : part f2337 64 48 1=132691656825)

theorem n2337 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (3001/5000)) 64 49=16078325906334 := f2337_eq ▸ p2337k49

private def f2338 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (11895237780153) 80000000000), (Rat.mk' (179168498089) 800000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2338_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2893/5000)=f2338 := by decide +kernel

private theorem p2338k8 : fixed f2338 64 8=319047255450 :=
  step (rfl : fixed f2338 64 0=0) (by decide +kernel : part f2338 64 0 8=319047255450)

private theorem p2338k16 : fixed f2338 64 16=2528499196048 :=
  step p2338k8 (by decide +kernel : part f2338 64 8 8=2209451940598)

private theorem p2338k24 : fixed f2338 64 24=5690424146226 :=
  step p2338k16 (by decide +kernel : part f2338 64 16 8=3161924950178)

private theorem p2338k32 : fixed f2338 64 32=10145020928793 :=
  step p2338k24 (by decide +kernel : part f2338 64 24 8=4454596782567)

private theorem p2338k40 : fixed f2338 64 40=12175455568936 :=
  step p2338k32 (by decide +kernel : part f2338 64 32 8=2030434640143)

private theorem p2338k48 : fixed f2338 64 48=12525720882643 :=
  step p2338k40 (by decide +kernel : part f2338 64 40 8=350265313707)

private theorem p2338k50 : fixed f2338 64 50=12695370222454 :=
  step p2338k48 (by decide +kernel : part f2338 64 48 2=169649339811)

theorem n2338 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2893/5000)) 64 50=12695370222454 := f2338_eq ▸ p2338k50

private def f2339 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (643125) 4096), (Rat.mk' (25595499727) 100000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2339_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2893/5000)=f2339 := by decide +kernel

private theorem p2339k8 : fixed f2339 64 8=314456682390 :=
  step (rfl : fixed f2339 64 0=0) (by decide +kernel : part f2339 64 0 8=314456682390)

private theorem p2339k16 : fixed f2339 64 16=2400380305212 :=
  step p2339k8 (by decide +kernel : part f2339 64 8 8=2085923622822)

private theorem p2339k24 : fixed f2339 64 24=5194601434681 :=
  step p2339k16 (by decide +kernel : part f2339 64 16 8=2794221129469)

private theorem p2339k32 : fixed f2339 64 32=8947911363978 :=
  step p2339k24 (by decide +kernel : part f2339 64 24 8=3753309929297)

private theorem p2339k40 : fixed f2339 64 40=10543544167454 :=
  step p2339k32 (by decide +kernel : part f2339 64 32 8=1595632803476)

private theorem p2339k48 : fixed f2339 64 48=10773083000043 :=
  step p2339k40 (by decide +kernel : part f2339 64 40 8=229538832589)

private theorem p2339k50 : fixed f2339 64 50=10885282368240 :=
  step p2339k48 (by decide +kernel : part f2339 64 48 2=112199368197)

theorem n2339 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2893/5000)) 64 50=10885282368240 := f2339_eq ▸ p2339k50

private def f2343 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (2563925) 16384), (Rat.mk' (92827942543) 400000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3657669) 4000000)⟩

private theorem f2343_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6203/10000)=f2343 := by decide +kernel

private theorem p2343k8 : fixed f2343 128 8=388395881256 :=
  step (rfl : fixed f2343 128 0=0) (by decide +kernel : part f2343 128 0 8=388395881256)

private theorem p2343k16 : fixed f2343 128 16=5222511133257 :=
  step p2343k8 (by decide +kernel : part f2343 128 8 8=4834115252001)

private theorem p2343k24 : fixed f2343 128 24=20139798072268 :=
  step p2343k16 (by decide +kernel : part f2343 128 16 8=14917286939011)

private theorem p2343k32 : fixed f2343 128 32=45379852136570 :=
  step p2343k24 (by decide +kernel : part f2343 128 24 8=25240054064302)

private theorem p2343k40 : fixed f2343 128 40=76576526277906 :=
  step p2343k32 (by decide +kernel : part f2343 128 32 8=31196674141336)

private theorem p2343k48 : fixed f2343 128 48=109787503170961 :=
  step p2343k40 (by decide +kernel : part f2343 128 40 8=33210976893055)

private theorem p2343k56 : fixed f2343 128 56=143945699097889 :=
  step p2343k48 (by decide +kernel : part f2343 128 48 8=34158195926928)

private theorem p2343k64 : fixed f2343 128 64=179719360971012 :=
  step p2343k56 (by decide +kernel : part f2343 128 56 8=35773661873123)

private theorem p2343k72 : fixed f2343 128 72=196704739249797 :=
  step p2343k64 (by decide +kernel : part f2343 128 64 8=16985378278785)

private theorem p2343k80 : fixed f2343 128 80=200078977939700 :=
  step p2343k72 (by decide +kernel : part f2343 128 72 8=3374238689903)

private theorem p2343k88 : fixed f2343 128 88=200890793205890 :=
  step p2343k80 (by decide +kernel : part f2343 128 80 8=811815266190)

private theorem p2343k96 : fixed f2343 128 96=202033448278154 :=
  step p2343k88 (by decide +kernel : part f2343 128 88 8=1142655072264)

private theorem p2343k104 : fixed f2343 128 104=204786451971333 :=
  step p2343k96 (by decide +kernel : part f2343 128 96 8=2753003693179)

private theorem p2343k105 : fixed f2343 128 105=205422374505492 :=
  step p2343k104 (by decide +kernel : part f2343 128 104 1=635922534159)

theorem n2343 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6203/10000)) 128 105=205422374505492 := f2343_eq ▸ p2343k105

private def f2344 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (27755554820357) 160000000000), (Rat.mk' (25595499727) 100000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1877973) 2000000)⟩

private theorem f2344_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (5981/10000)=f2344 := by decide +kernel

private theorem p2344k8 : fixed f2344 64 8=326499281116 :=
  step (rfl : fixed f2344 64 0=0) (by decide +kernel : part f2344 64 0 8=326499281116)

private theorem p2344k16 : fixed f2344 64 16=2755283011990 :=
  step p2344k8 (by decide +kernel : part f2344 64 8 8=2428783730874)

private theorem p2344k24 : fixed f2344 64 24=6543701655011 :=
  step p2344k16 (by decide +kernel : part f2344 64 16 8=3788418643021)

private theorem p2344k32 : fixed f2344 64 32=10751715813336 :=
  step p2344k24 (by decide +kernel : part f2344 64 24 8=4208014158325)

private theorem p2344k40 : fixed f2344 64 40=11748982153951 :=
  step p2344k32 (by decide +kernel : part f2344 64 32 8=997266340615)

private theorem p2344k48 : fixed f2344 64 48=11848554472148 :=
  step p2344k40 (by decide +kernel : part f2344 64 40 8=99572318197)

private theorem p2344k53 : fixed f2344 64 53=12053301993452 :=
  step p2344k48 (by decide +kernel : part f2344 64 48 5=204747521304)

theorem n2344 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (5981/10000)) 64 53=12053301993452 := f2344_eq ▸ p2344k53

private def f2345 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1500625) 8192), (Rat.mk' (3656499961) 12500000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1877973) 2000000)⟩

private theorem f2345_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (5981/10000)=f2345 := by decide +kernel

private theorem p2345k8 : fixed f2345 64 8=322198004538 :=
  step (rfl : fixed f2345 64 0=0) (by decide +kernel : part f2345 64 0 8=322198004538)

private theorem p2345k16 : fixed f2345 64 16=2626143495566 :=
  step p2345k8 (by decide +kernel : part f2345 64 8 8=2303945491028)

private theorem p2345k24 : fixed f2345 64 24=6006954701455 :=
  step p2345k16 (by decide +kernel : part f2345 64 16 8=3380811205889)

private theorem p2345k32 : fixed f2345 64 32=9549113027034 :=
  step p2345k24 (by decide +kernel : part f2345 64 24 8=3542158325579)

private theorem p2345k40 : fixed f2345 64 40=10307762225418 :=
  step p2345k32 (by decide +kernel : part f2345 64 32 8=758649198384)

private theorem p2345k48 : fixed f2345 64 48=10368620484770 :=
  step p2345k40 (by decide +kernel : part f2345 64 40 8=60858259352)

private theorem p2345k53 : fixed f2345 64 53=10498403438870 :=
  step p2345k48 (by decide +kernel : part f2345 64 48 5=129782954100)

theorem n2345 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (5981/10000)) 64 53=10498403438870 := f2345_eq ▸ p2345k53

private def f2346 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (2563925) 16384), (Rat.mk' (3656499961) 12500000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2346_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2893/5000)=f2346 := by decide +kernel

private theorem p2346k8 : fixed f2346 128 8=382479178850 :=
  step (rfl : fixed f2346 128 0=0) (by decide +kernel : part f2346 128 0 8=382479178850)

private theorem p2346k16 : fixed f2346 128 16=4899498795387 :=
  step p2346k8 (by decide +kernel : part f2346 128 8 8=4517019616537)

private theorem p2346k24 : fixed f2346 128 24=17604692384413 :=
  step p2346k16 (by decide +kernel : part f2346 128 16 8=12705193589026)

private theorem p2346k32 : fixed f2346 128 32=36672437531495 :=
  step p2346k24 (by decide +kernel : part f2346 128 24 8=19067745147082)

private theorem p2346k40 : fixed f2346 128 40=57556317730964 :=
  step p2346k32 (by decide +kernel : part f2346 128 32 8=20883880199469)

private theorem p2346k48 : fixed f2346 128 48=78151921744607 :=
  step p2346k40 (by decide +kernel : part f2346 128 40 8=20595604013643)

private theorem p2346k56 : fixed f2346 128 56=100414950170080 :=
  step p2346k48 (by decide +kernel : part f2346 128 48 8=22263028425473)

private theorem p2346k64 : fixed f2346 128 64=131904071663013 :=
  step p2346k56 (by decide +kernel : part f2346 128 56 8=31489121492933)

private theorem p2346k72 : fixed f2346 128 72=150247329925595 :=
  step p2346k64 (by decide +kernel : part f2346 128 64 8=18343258262582)

private theorem p2346k80 : fixed f2346 128 80=154066325581090 :=
  step p2346k72 (by decide +kernel : part f2346 128 72 8=3818995655495)

private theorem p2346k88 : fixed f2346 128 88=155120572282668 :=
  step p2346k80 (by decide +kernel : part f2346 128 80 8=1054246701578)

private theorem p2346k96 : fixed f2346 128 96=156662003235435 :=
  step p2346k88 (by decide +kernel : part f2346 128 88 8=1541430952767)

private theorem p2346k104 : fixed f2346 128 104=160069325768757 :=
  step p2346k96 (by decide +kernel : part f2346 128 96 8=3407322533322)

private theorem p2346k106 : fixed f2346 128 106=161778185319816 :=
  step p2346k104 (by decide +kernel : part f2346 128 104 2=1708859551059)

theorem n2346 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2893/5000)) 128 106=161778185319816 := f2346_eq ▸ p2346k106

private def f2347 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1098825) 8192), (Rat.mk' (3656499961) 12500000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2347_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)=f2347 := by decide +kernel

private theorem p2347k8 : fixed f2347 64 8=310669891693 :=
  step (rfl : fixed f2347 64 0=0) (by decide +kernel : part f2347 64 0 8=310669891693)

private theorem p2347k16 : fixed f2347 64 16=2262732653393 :=
  step p2347k8 (by decide +kernel : part f2347 64 8 8=1952062761700)

private theorem p2347k24 : fixed f2347 64 24=4471814734642 :=
  step p2347k16 (by decide +kernel : part f2347 64 16 8=2209082081249)

private theorem p2347k32 : fixed f2347 64 32=6371218240319 :=
  step p2347k24 (by decide +kernel : part f2347 64 24 8=1899403505677)

private theorem p2347k40 : fixed f2347 64 40=8527227227984 :=
  step p2347k32 (by decide +kernel : part f2347 64 32 8=2156008987665)

private theorem p2347k48 : fixed f2347 64 48=9261121703151 :=
  step p2347k40 (by decide +kernel : part f2347 64 40 8=733894475167)

private theorem p2347k53 : fixed f2347 64 53=10566861143532 :=
  step p2347k48 (by decide +kernel : part f2347 64 48 5=1305739440381)

theorem n2347 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)) 64 53=10566861143532 := f2347_eq ▸ p2347k53

private def f2350 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (3279880465017) 20000000000), (Rat.mk' (2809) 8), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2350_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (539/1000)=f2350 := by decide +kernel

private theorem p2350k8 : fixed f2350 64 8=328561755479 :=
  step (rfl : fixed f2350 64 0=0) (by decide +kernel : part f2350 64 0 8=328561755479)

private theorem p2350k16 : fixed f2350 64 16=2625869915221 :=
  step p2350k8 (by decide +kernel : part f2350 64 8 8=2297308159742)

private theorem p2350k24 : fixed f2350 64 24=5113078046709 :=
  step p2350k16 (by decide +kernel : part f2350 64 16 8=2487208131488)

private theorem p2350k32 : fixed f2350 64 32=6390921173884 :=
  step p2350k24 (by decide +kernel : part f2350 64 24 8=1277843127175)

private theorem p2350k40 : fixed f2350 64 40=7332496573144 :=
  step p2350k32 (by decide +kernel : part f2350 64 32 8=941575399260)

private theorem p2350k48 : fixed f2350 64 48=7598908821541 :=
  step p2350k40 (by decide +kernel : part f2350 64 40 8=266412248397)

private theorem p2350k54 : fixed f2350 64 54=8296633285165 :=
  step p2350k48 (by decide +kernel : part f2350 64 48 6=697724463624)

theorem n2350 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (539/1000)) 64 54=8296633285165 := f2350_eq ▸ p2350k54

private def f2355 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (3279880465017) 20000000000), (Rat.mk' (786827543089) 3200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (3854223) 4000000)⟩

private theorem f2355_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (577/1000)=f2355 := by decide +kernel

private theorem p2355k8 : fixed f2355 128 8=387502121349 :=
  step (rfl : fixed f2355 128 0=0) (by decide +kernel : part f2355 128 0 8=387502121349)

private theorem p2355k16 : fixed f2355 128 16=5174634081167 :=
  step p2355k8 (by decide +kernel : part f2355 128 8 8=4787131959818)

private theorem p2355k24 : fixed f2355 128 24=19787559178809 :=
  step p2355k16 (by decide +kernel : part f2355 128 16 8=14612925097642)

private theorem p2355k32 : fixed f2355 128 32=44317966117855 :=
  step p2355k24 (by decide +kernel : part f2355 128 24 8=24530406939046)

private theorem p2355k40 : fixed f2355 128 40=74776946449794 :=
  step p2355k32 (by decide +kernel : part f2355 128 32 8=30458980331939)

private theorem p2355k48 : fixed f2355 128 48=108101859264556 :=
  step p2355k40 (by decide +kernel : part f2355 128 40 8=33324912814762)

private theorem p2355k56 : fixed f2355 128 56=144408081833833 :=
  step p2355k48 (by decide +kernel : part f2355 128 48 8=36306222569277)

private theorem p2355k64 : fixed f2355 128 64=183372176513859 :=
  step p2355k56 (by decide +kernel : part f2355 128 56 8=38964094680026)

private theorem p2355k72 : fixed f2355 128 72=199524686714198 :=
  step p2355k64 (by decide +kernel : part f2355 128 64 8=16152510200339)

private theorem p2355k80 : fixed f2355 128 80=202737045770605 :=
  step p2355k72 (by decide +kernel : part f2355 128 72 8=3212359056407)

private theorem p2355k88 : fixed f2355 128 88=203667510435237 :=
  step p2355k80 (by decide +kernel : part f2355 128 80 8=930464664632)

private theorem p2355k96 : fixed f2355 128 96=205022900062415 :=
  step p2355k88 (by decide +kernel : part f2355 128 88 8=1355389627178)

private theorem p2355k101 : fixed f2355 128 101=206401013903330 :=
  step p2355k96 (by decide +kernel : part f2355 128 96 5=1378113840915)

theorem n2355 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (577/1000)) 128 101=206401013903330 := f2355_eq ▸ p2355k101

private def f2356 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (14403761350017) 80000000000), (Rat.mk' (137641) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1581) 1600)⟩

private theorem f2356_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1393/2500)=f2356 := by decide +kernel

private theorem p2356k8 : fixed f2356 128 8=385350483094 :=
  step (rfl : fixed f2356 128 0=0) (by decide +kernel : part f2356 128 0 8=385350483094)

private theorem p2356k16 : fixed f2356 128 16=5057116218245 :=
  step p2356k8 (by decide +kernel : part f2356 128 8 8=4671765735151)

private theorem p2356k24 : fixed f2356 128 24=18861123038659 :=
  step p2356k16 (by decide +kernel : part f2356 128 16 8=13804006820414)

private theorem p2356k32 : fixed f2356 128 32=41113354648317 :=
  step p2356k24 (by decide +kernel : part f2356 128 24 8=22252231609658)

private theorem p2356k40 : fixed f2356 128 40=67694041370978 :=
  step p2356k32 (by decide +kernel : part f2356 128 32 8=26580686722661)

private theorem p2356k48 : fixed f2356 128 48=96035625405237 :=
  step p2356k40 (by decide +kernel : part f2356 128 40 8=28341584034259)

private theorem p2356k56 : fixed f2356 128 56=126796675232151 :=
  step p2356k48 (by decide +kernel : part f2356 128 48 8=30761049826914)

private theorem p2356k64 : fixed f2356 128 64=158840306566820 :=
  step p2356k56 (by decide +kernel : part f2356 128 56 8=32043631334669)

private theorem p2356k72 : fixed f2356 128 72=170212651371441 :=
  step p2356k64 (by decide +kernel : part f2356 128 64 8=11372344804621)

private theorem p2356k80 : fixed f2356 128 80=172167823047199 :=
  step p2356k72 (by decide +kernel : part f2356 128 72 8=1955171675758)

private theorem p2356k88 : fixed f2356 128 88=172713512501315 :=
  step p2356k80 (by decide +kernel : part f2356 128 80 8=545689454116)

private theorem p2356k96 : fixed f2356 128 96=173477038124321 :=
  step p2356k88 (by decide +kernel : part f2356 128 88 8=763525623006)

private theorem p2356k103 : fixed f2356 128 103=174587311981711 :=
  step p2356k96 (by decide +kernel : part f2356 128 96 7=1110273857390)

theorem n2356 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1393/2500)) 128 103=174587311981711 := f2356_eq ▸ p2356k103

private def f2357 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (76786499181) 400000000), (Rat.mk' (19663) 64), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1581) 1600)⟩

private theorem f2357_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (1393/2500)=f2357 := by decide +kernel

private theorem p2357k8 : fixed f2357 64 8=319133266795 :=
  step (rfl : fixed f2357 64 0=0) (by decide +kernel : part f2357 64 0 8=319133266795)

private theorem p2357k16 : fixed f2357 64 16=2560449495107 :=
  step p2357k8 (by decide +kernel : part f2357 64 8 8=2241316228312)

private theorem p2357k24 : fixed f2357 64 24=5914301075264 :=
  step p2357k16 (by decide +kernel : part f2357 64 16 8=3353851580157)

private theorem p2357k32 : fixed f2357 64 32=9713890023826 :=
  step p2357k24 (by decide +kernel : part f2357 64 24 8=3799588948562)

private theorem p2357k40 : fixed f2357 64 40=10428577595882 :=
  step p2357k32 (by decide +kernel : part f2357 64 32 8=714687572056)

private theorem p2357k48 : fixed f2357 64 48=10497744036921 :=
  step p2357k40 (by decide +kernel : part f2357 64 40 8=69166441039)

private theorem p2357k51 : fixed f2357 64 51=10549359416304 :=
  step p2357k48 (by decide +kernel : part f2357 64 48 3=51615379383)

theorem n2357 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (1393/2500)) 64 51=10549359416304 := f2357_eq ▸ p2357k51

end Borcea.HighDrift.Light.Remaining299
