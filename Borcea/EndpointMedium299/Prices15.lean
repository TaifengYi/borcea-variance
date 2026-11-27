import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2358 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (7653054418373) 40000000000), (Rat.mk' (2809) 8), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1581) 1600)⟩

private theorem f2358_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (1393/2500)=f2358 := by decide +kernel

private theorem p2358k8 : fixed f2358 128 8=383792277819 :=
  step (rfl : fixed f2358 128 0=0) (by decide +kernel : part f2358 128 0 8=383792277819)

private theorem p2358k16 : fixed f2358 128 16=4972707589850 :=
  step p2358k8 (by decide +kernel : part f2358 128 8 8=4588915312031)

private theorem p2358k24 : fixed f2358 128 24=18197694712596 :=
  step p2358k16 (by decide +kernel : part f2358 128 16 8=13224987122746)

private theorem p2358k32 : fixed f2358 128 32=38806663341011 :=
  step p2358k24 (by decide +kernel : part f2358 128 24 8=20608968628415)

private theorem p2358k40 : fixed f2358 128 40=62498041851724 :=
  step p2358k32 (by decide +kernel : part f2358 128 32 8=23691378510713)

private theorem p2358k48 : fixed f2358 128 48=86831966886466 :=
  step p2358k40 (by decide +kernel : part f2358 128 40 8=24333925034742)

private theorem p2358k56 : fixed f2358 128 56=112429767334427 :=
  step p2358k48 (by decide +kernel : part f2358 128 48 8=25597800447961)

private theorem p2358k64 : fixed f2358 128 64=138342478173006 :=
  step p2358k56 (by decide +kernel : part f2358 128 56 8=25912710838579)

private theorem p2358k72 : fixed f2358 128 72=146768344678170 :=
  step p2358k64 (by decide +kernel : part f2358 128 64 8=8425866505164)

private theorem p2358k80 : fixed f2358 128 80=148034142452339 :=
  step p2358k72 (by decide +kernel : part f2358 128 72 8=1265797774169)

private theorem p2358k88 : fixed f2358 128 88=148345062734548 :=
  step p2358k80 (by decide +kernel : part f2358 128 80 8=310920282209)

private theorem p2358k96 : fixed f2358 128 96=148775883520875 :=
  step p2358k88 (by decide +kernel : part f2358 128 88 8=430820786327)

private theorem p2358k104 : fixed f2358 128 104=149463016383316 :=
  step p2358k96 (by decide +kernel : part f2358 128 96 8=687132862441)

private theorem p2358k108 : fixed f2358 128 108=149615779700161 :=
  step p2358k104 (by decide +kernel : part f2358 128 104 4=152763316845)

theorem n2358 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (1393/2500)) 128 108=149615779700161 := f2358_eq ▸ p2358k108

private def f2360 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (3279880465017) 20000000000), (Rat.mk' (19663) 64), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2360_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (539/1000)=f2360 := by decide +kernel

private theorem p2360k8 : fixed f2360 64 8=311082675459 :=
  step (rfl : fixed f2360 64 0=0) (by decide +kernel : part f2360 64 0 8=311082675459)

private theorem p2360k16 : fixed f2360 64 16=2309639796359 :=
  step p2360k8 (by decide +kernel : part f2360 64 8 8=1998557120900)

private theorem p2360k24 : fixed f2360 64 24=4864701599443 :=
  step p2360k16 (by decide +kernel : part f2360 64 16 8=2555061803084)

private theorem p2360k32 : fixed f2360 64 32=8269591220492 :=
  step p2360k24 (by decide +kernel : part f2360 64 24 8=3404889621049)

private theorem p2360k40 : fixed f2360 64 40=9821228527417 :=
  step p2360k32 (by decide +kernel : part f2360 64 32 8=1551637306925)

private theorem p2360k48 : fixed f2360 64 48=10087640775814 :=
  step p2360k40 (by decide +kernel : part f2360 64 40 8=266412248397)

private theorem p2360k51 : fixed f2360 64 51=10290053335873 :=
  step p2360k48 (by decide +kernel : part f2360 64 48 3=202412560059)

theorem n2360 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (539/1000)) 64 51=10290053335873 := f2360_eq ▸ p2360k51

private def f2361 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (7653054418373) 40000000000), (Rat.mk' (2809) 8), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2361_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (539/1000)=f2361 := by decide +kernel

private theorem p2361k8 : fixed f2361 32 8=137550148265 :=
  step (rfl : fixed f2361 32 0=0) (by decide +kernel : part f2361 32 0 8=137550148265)

private theorem p2361k16 : fixed f2361 32 16=428292688090 :=
  step p2361k8 (by decide +kernel : part f2361 32 8 8=290742539825)

private theorem p2361k24 : fixed f2361 32 24=502754026480 :=
  step p2361k16 (by decide +kernel : part f2361 32 16 8=74461338390)

private theorem p2361k27 : fixed f2361 32 27=531094602508 :=
  step p2361k24 (by decide +kernel : part f2361 32 24 3=28340576028)

theorem n2361 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (539/1000)) 32 27=531094602508 := f2361_eq ▸ p2361k27

private def f2362 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (3279880465017) 20000000000), (Rat.mk' (2809) 8), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2362_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)=f2362 := by decide +kernel

private theorem p2362k8 : fixed f2362 32 8=128467009300 :=
  step (rfl : fixed f2362 32 0=0) (by decide +kernel : part f2362 32 0 8=128467009300)

private theorem p2362k16 : fixed f2362 32 16=295227930123 :=
  step p2362k8 (by decide +kernel : part f2362 32 8 8=166760920823)

private theorem p2362k24 : fixed f2362 32 24=414324660172 :=
  step p2362k16 (by decide +kernel : part f2362 32 16 8=119096730049)

private theorem p2362k27 : fixed f2362 32 27=497718179626 :=
  step p2362k24 (by decide +kernel : part f2362 32 24 3=83393519454)

theorem n2362 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)) 32 27=497718179626 := f2362_eq ▸ p2362k27

private def f2385 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (76631337902691) 640000000000), (Rat.mk' (65137086) 390625), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (56883479) 78125000)⟩

private theorem f2385_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7337/10000)=f2385 := by decide +kernel

private theorem p2385k8 : fixed f2385 64 8=349319671549 :=
  step (rfl : fixed f2385 64 0=0) (by decide +kernel : part f2385 64 0 8=349319671549)

private theorem p2385k16 : fixed f2385 64 16=3454821882526 :=
  step p2385k8 (by decide +kernel : part f2385 64 8 8=3105502210977)

private theorem p2385k24 : fixed f2385 64 24=9198107919561 :=
  step p2385k16 (by decide +kernel : part f2385 64 16 8=5743286037035)

private theorem p2385k32 : fixed f2385 64 32=15018267494849 :=
  step p2385k24 (by decide +kernel : part f2385 64 24 8=5820159575288)

private theorem p2385k40 : fixed f2385 64 40=18007195209060 :=
  step p2385k32 (by decide +kernel : part f2385 64 32 8=2988927714211)

private theorem p2385k48 : fixed f2385 64 48=18467485958951 :=
  step p2385k40 (by decide +kernel : part f2385 64 40 8=460290749891)

private theorem p2385k53 : fixed f2385 64 53=19008993748715 :=
  step p2385k48 (by decide +kernel : part f2385 64 48 5=541507789764)

theorem n2385 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7337/10000)) 64 53=19008993748715 := f2385_eq ▸ p2385k53

private def f2386 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (74062988838891) 640000000000), (Rat.mk' (65137086) 390625), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2386_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7213/10000)=f2386 := by decide +kernel

private theorem p2386k8 : fixed f2386 64 8=343790815002 :=
  step (rfl : fixed f2386 64 0=0) (by decide +kernel : part f2386 64 0 8=343790815002)

private theorem p2386k16 : fixed f2386 64 16=3273928459175 :=
  step p2386k8 (by decide +kernel : part f2386 64 8 8=2930137644173)

private theorem p2386k24 : fixed f2386 64 24=8495021748846 :=
  step p2386k16 (by decide +kernel : part f2386 64 16 8=5221093289671)

private theorem p2386k32 : fixed f2386 64 32=14024774395578 :=
  step p2386k24 (by decide +kernel : part f2386 64 24 8=5529752646732)

private theorem p2386k40 : fixed f2386 64 40=17342934883199 :=
  step p2386k32 (by decide +kernel : part f2386 64 32 8=3318160487621)

private theorem p2386k48 : fixed f2386 64 48=17924334366173 :=
  step p2386k40 (by decide +kernel : part f2386 64 40 8=581399482974)

private theorem p2386k52 : fixed f2386 64 52=18669912113832 :=
  step p2386k48 (by decide +kernel : part f2386 64 48 4=745577747659)

theorem n2386 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7213/10000)) 64 52=18669912113832 := f2386_eq ▸ p2386k52

private def f2387 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (1733916126663) 12800000000), (Rat.mk' (74442384) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2387_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7213/10000)=f2387 := by decide +kernel

private theorem p2387k8 : fixed f2387 64 8=342160543394 :=
  step (rfl : fixed f2387 64 0=0) (by decide +kernel : part f2387 64 0 8=342160543394)

private theorem p2387k16 : fixed f2387 64 16=3216327423184 :=
  step p2387k8 (by decide +kernel : part f2387 64 8 8=2874166879790)

private theorem p2387k24 : fixed f2387 64 24=8151876263287 :=
  step p2387k16 (by decide +kernel : part f2387 64 16 8=4935548840103)

private theorem p2387k32 : fixed f2387 64 32=13087085559754 :=
  step p2387k24 (by decide +kernel : part f2387 64 24 8=4935209296467)

private theorem p2387k40 : fixed f2387 64 40=15071969451807 :=
  step p2387k32 (by decide +kernel : part f2387 64 32 8=1984883892053)

private theorem p2387k48 : fixed f2387 64 48=15256409323944 :=
  step p2387k40 (by decide +kernel : part f2387 64 40 8=184439872137)

private theorem p2387k52 : fixed f2387 64 52=15506222526656 :=
  step p2387k48 (by decide +kernel : part f2387 64 48 4=249813202712)

theorem n2387 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7213/10000)) 64 52=15506222526656 := f2387_eq ▸ p2387k52

private def f2389 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (1423539) 12800), (Rat.mk' (65137086) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (155023833) 156250000)⟩

private theorem f2389_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3497/5000)=f2389 := by decide +kernel

private theorem p2389k8 : fixed f2389 128 8=390178354392 :=
  step (rfl : fixed f2389 128 0=0) (by decide +kernel : part f2389 128 0 8=390178354392)

private theorem p2389k16 : fixed f2389 128 16=5324867697027 :=
  step p2389k8 (by decide +kernel : part f2389 128 8 8=4934689342635)

private theorem p2389k24 : fixed f2389 128 24=20994234923797 :=
  step p2389k16 (by decide +kernel : part f2389 128 16 8=15669367226770)

private theorem p2389k32 : fixed f2389 128 32=48525681503620 :=
  step p2389k24 (by decide +kernel : part f2389 128 24 8=27531446579823)

private theorem p2389k40 : fixed f2389 128 40=83964211490493 :=
  step p2389k32 (by decide +kernel : part f2389 128 32 8=35438529986873)

private theorem p2389k48 : fixed f2389 128 48=123125300513016 :=
  step p2389k40 (by decide +kernel : part f2389 128 40 8=39161089022523)

private theorem p2389k56 : fixed f2389 128 56=164730542782513 :=
  step p2389k48 (by decide +kernel : part f2389 128 48 8=41605242269497)

private theorem p2389k64 : fixed f2389 128 64=210676489978401 :=
  step p2389k56 (by decide +kernel : part f2389 128 56 8=45945947195888)

private theorem p2389k72 : fixed f2389 128 72=253595532430961 :=
  step p2389k64 (by decide +kernel : part f2389 128 64 8=42919042452560)

private theorem p2389k80 : fixed f2389 128 80=267870654090175 :=
  step p2389k72 (by decide +kernel : part f2389 128 72 8=14275121659214)

private theorem p2389k88 : fixed f2389 128 88=271902113854120 :=
  step p2389k80 (by decide +kernel : part f2389 128 80 8=4031459763945)

private theorem p2389k96 : fixed f2389 128 96=276916293816934 :=
  step p2389k88 (by decide +kernel : part f2389 128 88 8=5014179962814)

private theorem p2389k104 : fixed f2389 128 104=288216840242454 :=
  step p2389k96 (by decide +kernel : part f2389 128 96 8=11300546425520)

theorem n2389 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3497/5000)) 128 104=288216840242454 := f2389_eq ▸ p2389k104

private def f2390 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (33327) 256), (Rat.mk' (74442384) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (155023833) 156250000)⟩

private theorem f2390_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3497/5000)=f2390 := by decide +kernel

private theorem p2390k8 : fixed f2390 64 8=328408172640 :=
  step (rfl : fixed f2390 64 0=0) (by decide +kernel : part f2390 64 0 8=328408172640)

private theorem p2390k16 : fixed f2390 64 16=2796944457898 :=
  step p2390k8 (by decide +kernel : part f2390 64 8 8=2468536285258)

private theorem p2390k24 : fixed f2390 64 24=6578660534059 :=
  step p2390k16 (by decide +kernel : part f2390 64 16 8=3781716076161)

private theorem p2390k32 : fixed f2390 64 32=10600405965674 :=
  step p2390k24 (by decide +kernel : part f2390 64 24 8=4021745431615)

private theorem p2390k40 : fixed f2390 64 40=12833197990943 :=
  step p2390k32 (by decide +kernel : part f2390 64 32 8=2232792025269)

private theorem p2390k48 : fixed f2390 64 48=13083873553803 :=
  step p2390k40 (by decide +kernel : part f2390 64 40 8=250675562860)

private theorem p2390k52 : fixed f2390 64 52=13418470576055 :=
  step p2390k48 (by decide +kernel : part f2390 64 48 4=334597022252)

theorem n2390 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3497/5000)) 64 52=13418470576055 := f2390_eq ▸ p2390k52

private def f2394 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1236570712) 9765625), (Rat.mk' (602745127047) 3200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2394_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (6943/10000)=f2394 := by decide +kernel

private theorem p2394k8 : fixed f2394 32 8=212882973932 :=
  step (rfl : fixed f2394 32 0=0) (by decide +kernel : part f2394 32 0 8=212882973932)

private theorem p2394k16 : fixed f2394 32 16=686697622085 :=
  step p2394k8 (by decide +kernel : part f2394 32 8 8=473814648153)

private theorem p2394k24 : fixed f2394 32 24=860375235793 :=
  step p2394k16 (by decide +kernel : part f2394 32 16 8=173677613708)

private theorem p2394k27 : fixed f2394 32 27=998588137974 :=
  step p2394k24 (by decide +kernel : part f2394 32 24 3=138212902181)

theorem n2394 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (6943/10000)) 32 27=998588137974 := f2394_eq ▸ p2394k27

private def f2395 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1236570712) 9765625), (Rat.mk' (602745127047) 3200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (3362821) 4000000)⟩

private theorem f2395_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6943/10000)=f2395 := by decide +kernel

private theorem p2395k8 : fixed f2395 128 8=392372176712 :=
  step (rfl : fixed f2395 128 0=0) (by decide +kernel : part f2395 128 0 8=392372176712)

private theorem p2395k16 : fixed f2395 128 16=5448185385914 :=
  step p2395k8 (by decide +kernel : part f2395 128 8 8=5055813209202)

private theorem p2395k24 : fixed f2395 128 24=22012384148536 :=
  step p2395k16 (by decide +kernel : part f2395 128 16 8=16564198762622)

private theorem p2395k32 : fixed f2395 128 32=52197725316614 :=
  step p2395k24 (by decide +kernel : part f2395 128 24 8=30185341168078)

private theorem p2395k40 : fixed f2395 128 40=92210904104208 :=
  step p2395k32 (by decide +kernel : part f2395 128 32 8=40013178787594)

private theorem p2395k48 : fixed f2395 128 48=136725558854487 :=
  step p2395k40 (by decide +kernel : part f2395 128 40 8=44514654750279)

private theorem p2395k56 : fixed f2395 128 56=182476587558152 :=
  step p2395k48 (by decide +kernel : part f2395 128 48 8=45751028703665)

private theorem p2395k64 : fixed f2395 128 64=228683870639122 :=
  step p2395k56 (by decide +kernel : part f2395 128 56 8=46207283080970)

private theorem p2395k72 : fixed f2395 128 72=260211461735823 :=
  step p2395k64 (by decide +kernel : part f2395 128 64 8=31527591096701)

private theorem p2395k80 : fixed f2395 128 80=268394254821965 :=
  step p2395k72 (by decide +kernel : part f2395 128 72 8=8182793086142)

private theorem p2395k88 : fixed f2395 128 88=270433817681462 :=
  step p2395k80 (by decide +kernel : part f2395 128 80 8=2039562859497)

private theorem p2395k96 : fixed f2395 128 96=273026324890581 :=
  step p2395k88 (by decide +kernel : part f2395 128 88 8=2592507209119)

private theorem p2395k104 : fixed f2395 128 104=275748393840966 :=
  step p2395k96 (by decide +kernel : part f2395 128 96 8=2722068950385)

private theorem p2395k107 : fixed f2395 128 107=276069046171825 :=
  step p2395k104 (by decide +kernel : part f2395 128 104 3=320652330859)

theorem n2395 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6943/10000)) 128 107=276069046171825 := f2395_eq ▸ p2395k107

private def f2396 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (57899632) 390625), (Rat.mk' (86106446721) 400000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2396_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (6943/10000)=f2396 := by decide +kernel

private theorem p2396k8 : fixed f2396 64 8=336519660825 :=
  step (rfl : fixed f2396 64 0=0) (by decide +kernel : part f2396 64 0 8=336519660825)

private theorem p2396k16 : fixed f2396 64 16=3031918526082 :=
  step p2396k8 (by decide +kernel : part f2396 64 8 8=2695398865257)

private theorem p2396k24 : fixed f2396 64 24=7391107877349 :=
  step p2396k16 (by decide +kernel : part f2396 64 16 8=4359189351267)

private theorem p2396k32 : fixed f2396 64 32=11649083230244 :=
  step p2396k24 (by decide +kernel : part f2396 64 24 8=4257975352895)

private theorem p2396k40 : fixed f2396 64 40=13124265001756 :=
  step p2396k32 (by decide +kernel : part f2396 64 32 8=1475181771512)

private theorem p2396k48 : fixed f2396 64 48=13242067361550 :=
  step p2396k40 (by decide +kernel : part f2396 64 40 8=117802359794)

private theorem p2396k53 : fixed f2396 64 53=13514515142334 :=
  step p2396k48 (by decide +kernel : part f2396 64 48 5=272447780784)

theorem n2396 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (6943/10000)) 64 53=13514515142334 := f2396_eq ▸ p2396k53

private def f2397 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1236570712) 9765625), (Rat.mk' (86106446721) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2397_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)=f2397 := by decide +kernel

private theorem p2397k8 : fixed f2397 128 8=387494261380 :=
  step (rfl : fixed f2397 128 0=0) (by decide +kernel : part f2397 128 0 8=387494261380)

private theorem p2397k16 : fixed f2397 128 16=5174187950080 :=
  step p2397k8 (by decide +kernel : part f2397 128 8 8=4786693688700)

private theorem p2397k24 : fixed f2397 128 24=19755191783085 :=
  step p2397k16 (by decide +kernel : part f2397 128 16 8=14581003833005)

private theorem p2397k32 : fixed f2397 128 32=44023594946079 :=
  step p2397k24 (by decide +kernel : part f2397 128 24 8=24268403162994)

private theorem p2397k40 : fixed f2397 128 40=73536243154925 :=
  step p2397k32 (by decide +kernel : part f2397 128 32 8=29512648208846)

private theorem p2397k48 : fixed f2397 128 48=104639400047760 :=
  step p2397k40 (by decide +kernel : part f2397 128 40 8=31103156892835)

private theorem p2397k56 : fixed f2397 128 56=136818985975685 :=
  step p2397k48 (by decide +kernel : part f2397 128 48 8=32179585927925)

private theorem p2397k64 : fixed f2397 128 64=172402871233045 :=
  step p2397k56 (by decide +kernel : part f2397 128 56 8=35583885257360)

private theorem p2397k72 : fixed f2397 128 72=202618624320295 :=
  step p2397k64 (by decide +kernel : part f2397 128 64 8=30215753087250)

private theorem p2397k80 : fixed f2397 128 80=210801417406437 :=
  step p2397k72 (by decide +kernel : part f2397 128 72 8=8182793086142)

private theorem p2397k88 : fixed f2397 128 88=212840980265934 :=
  step p2397k80 (by decide +kernel : part f2397 128 80 8=2039562859497)

private theorem p2397k96 : fixed f2397 128 96=215433487475053 :=
  step p2397k88 (by decide +kernel : part f2397 128 88 8=2592507209119)

private theorem p2397k104 : fixed f2397 128 104=221699849208310 :=
  step p2397k96 (by decide +kernel : part f2397 128 96 8=6266361733257)

private theorem p2397k106 : fixed f2397 128 106=225132990047540 :=
  step p2397k104 (by decide +kernel : part f2397 128 104 2=3433140839230)

theorem n2397 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)) 128 106=225132990047540 := f2397_eq ▸ p2397k106

private def f2401 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (12811851) 102400), (Rat.mk' (14474908) 78125), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2401_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7213/10000)=f2401 := by decide +kernel

private theorem p2401k8 : fixed f2401 128 8=392510018578 :=
  step (rfl : fixed f2401 128 0=0) (by decide +kernel : part f2401 128 0 8=392510018578)

private theorem p2401k16 : fixed f2401 128 16=5455506259331 :=
  step p2401k8 (by decide +kernel : part f2401 128 8 8=5062996240753)

private theorem p2401k24 : fixed f2401 128 24=22058373959845 :=
  step p2401k16 (by decide +kernel : part f2401 128 16 8=16602867700514)

private theorem p2401k32 : fixed f2401 128 32=52270432724435 :=
  step p2401k24 (by decide +kernel : part f2401 128 24 8=30212058764590)

private theorem p2401k40 : fixed f2401 128 40=92036667191385 :=
  step p2401k32 (by decide +kernel : part f2401 128 32 8=39766234466950)

private theorem p2401k48 : fixed f2401 128 48=135555698493907 :=
  step p2401k40 (by decide +kernel : part f2401 128 40 8=43519031302522)

private theorem p2401k56 : fixed f2401 128 56=179010578551444 :=
  step p2401k48 (by decide +kernel : part f2401 128 48 8=43454880057537)

private theorem p2401k64 : fixed f2401 128 64=221069217992792 :=
  step p2401k56 (by decide +kernel : part f2401 128 56 8=42058639441348)

private theorem p2401k72 : fixed f2401 128 72=251073110900401 :=
  step p2401k64 (by decide +kernel : part f2401 128 64 8=30003892907609)

private theorem p2401k80 : fixed f2401 128 80=258877670634322 :=
  step p2401k72 (by decide +kernel : part f2401 128 72 8=7804559733921)

private theorem p2401k88 : fixed f2401 128 88=260640462326668 :=
  step p2401k80 (by decide +kernel : part f2401 128 80 8=1762791692346)

private theorem p2401k96 : fixed f2401 128 96=262771523265896 :=
  step p2401k88 (by decide +kernel : part f2401 128 88 8=2131060939228)

private theorem p2401k104 : fixed f2401 128 104=267815798432927 :=
  step p2401k96 (by decide +kernel : part f2401 128 96 8=5044275167031)

private theorem p2401k111 : fixed f2401 128 111=272427706324550 :=
  step p2401k104 (by decide +kernel : part f2401 128 104 7=4611907891623)

theorem n2401 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7213/10000)) 128 111=272427706324550 := f2401_eq ▸ p2401k111

private def f2402 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (299943) 2048), (Rat.mk' (16542752) 78125), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2402_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7213/10000)=f2402 := by decide +kernel

private theorem p2402k8 : fixed f2402 64 8=336976353015 :=
  step (rfl : fixed f2402 64 0=0) (by decide +kernel : part f2402 64 0 8=336976353015)

private theorem p2402k16 : fixed f2402 64 16=3036373431965 :=
  step p2402k8 (by decide +kernel : part f2402 64 8 8=2699397078950)

private theorem p2402k24 : fixed f2402 64 24=7323164157544 :=
  step p2402k16 (by decide +kernel : part f2402 64 16 8=4286790725579)

private theorem p2402k32 : fixed f2402 64 32=11244105375907 :=
  step p2402k24 (by decide +kernel : part f2402 64 24 8=3920941218363)

private theorem p2402k40 : fixed f2402 64 40=12657845507146 :=
  step p2402k32 (by decide +kernel : part f2402 64 32 8=1413740131239)

private theorem p2402k48 : fixed f2402 64 48=12755231438528 :=
  step p2402k40 (by decide +kernel : part f2402 64 40 8=97385931382)

private theorem p2402k55 : fixed f2402 64 55=13003029865880 :=
  step p2402k48 (by decide +kernel : part f2402 64 48 7=247798427352)

theorem n2402 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7213/10000)) 64 55=13003029865880 := f2402_eq ▸ p2402k55

private def f2403 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (12811851) 102400), (Rat.mk' (16542752) 78125), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (155023833) 156250000)⟩

private theorem f2403_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3497/5000)=f2403 := by decide +kernel

private theorem p2403k8 : fixed f2403 128 8=387691963346 :=
  step (rfl : fixed f2403 128 0=0) (by decide +kernel : part f2403 128 0 8=387691963346)

private theorem p2403k16 : fixed f2403 128 16=5184094785624 :=
  step p2403k8 (by decide +kernel : part f2403 128 8 8=4796402822278)

private theorem p2403k24 : fixed f2403 128 24=19814515681696 :=
  step p2403k16 (by decide +kernel : part f2403 128 16 8=14630420896072)

private theorem p2403k32 : fixed f2403 128 32=44129984118826 :=
  step p2403k24 (by decide +kernel : part f2403 128 24 8=24315468437130)

private theorem p2403k40 : fixed f2403 128 40=73452632256691 :=
  step p2403k32 (by decide +kernel : part f2403 128 32 8=29322648137865)

private theorem p2403k48 : fixed f2403 128 48=103746929507974 :=
  step p2403k40 (by decide +kernel : part f2403 128 40 8=30294297251283)

private theorem p2403k56 : fixed f2403 128 56=134015688970878 :=
  step p2403k48 (by decide +kernel : part f2403 128 48 8=30268759462904)

private theorem p2403k64 : fixed f2403 128 64=165836879943022 :=
  step p2403k56 (by decide +kernel : part f2403 128 56 8=31821190972144)

private theorem p2403k72 : fixed f2403 128 72=193885512189773 :=
  step p2403k64 (by decide +kernel : part f2403 128 64 8=28048632246751)

private theorem p2403k80 : fixed f2403 128 80=201690071923694 :=
  step p2403k72 (by decide +kernel : part f2403 128 72 8=7804559733921)

private theorem p2403k88 : fixed f2403 128 88=203452863616040 :=
  step p2403k80 (by decide +kernel : part f2403 128 80 8=1762791692346)

private theorem p2403k96 : fixed f2403 128 96=205583924555268 :=
  step p2403k88 (by decide +kernel : part f2403 128 88 8=2131060939228)

private theorem p2403k104 : fixed f2403 128 104=210628199722299 :=
  step p2403k96 (by decide +kernel : part f2403 128 96 8=5044275167031)

private theorem p2403k110 : fixed f2403 128 110=223789859142249 :=
  step p2403k104 (by decide +kernel : part f2403 128 104 6=13161659419950)

theorem n2403 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3497/5000)) 128 110=223789859142249 := f2403_eq ▸ p2403k110

private def f2405 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1391142051) 9765625), (Rat.mk' (9567382969) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2405_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)=f2405 := by decide +kernel

private theorem p2405k8 : fixed f2405 128 8=390133842284 :=
  step (rfl : fixed f2405 128 0=0) (by decide +kernel : part f2405 128 0 8=390133842284)

private theorem p2405k16 : fixed f2405 128 16=5318457316297 :=
  step p2405k8 (by decide +kernel : part f2405 128 8 8=4928323474013)

private theorem p2405k24 : fixed f2405 128 24=20886450418277 :=
  step p2405k16 (by decide +kernel : part f2405 128 16 8=15567993101980)

private theorem p2405k32 : fixed f2405 128 32=47837991398400 :=
  step p2405k24 (by decide +kernel : part f2405 128 24 8=26951540980123)

private theorem p2405k40 : fixed f2405 128 40=81425300386216 :=
  step p2405k32 (by decide +kernel : part f2405 128 32 8=33587308987816)

private theorem p2405k48 : fixed f2405 128 48=116383207137648 :=
  step p2405k40 (by decide +kernel : part f2405 128 40 8=34957906751432)

private theorem p2405k56 : fixed f2405 128 56=150026581846452 :=
  step p2405k48 (by decide +kernel : part f2405 128 48 8=33643374708804)

private theorem p2405k64 : fixed f2405 128 64=182003563782860 :=
  step p2405k56 (by decide +kernel : part f2405 128 56 8=31976981936408)

private theorem p2405k72 : fixed f2405 128 72=201898830500449 :=
  step p2405k64 (by decide +kernel : part f2405 128 64 8=19895266717589)

private theorem p2405k80 : fixed f2405 128 80=206074182814732 :=
  step p2405k72 (by decide +kernel : part f2405 128 72 8=4175352314283)

private theorem p2405k88 : fixed f2405 128 88=206888964420009 :=
  step p2405k80 (by decide +kernel : part f2405 128 80 8=814781605277)

private theorem p2405k96 : fixed f2405 128 96=207896638376319 :=
  step p2405k88 (by decide +kernel : part f2405 128 88 8=1007673956310)

private theorem p2405k104 : fixed f2405 128 104=210469503378097 :=
  step p2405k96 (by decide +kernel : part f2405 128 96 8=2572865001778)

private theorem p2405k112 : fixed f2405 128 112=213984336512712 :=
  step p2405k104 (by decide +kernel : part f2405 128 104 8=3514833134615)

theorem n2405 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)) 128 112=213984336512712 := f2405_eq ▸ p2405k112

private def f2406 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1391142051) 9765625), (Rat.mk' (9567382969) 40000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2406_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)=f2406 := by decide +kernel

private theorem p2406k8 : fixed f2406 64 8=321670047095 :=
  step (rfl : fixed f2406 64 0=0) (by decide +kernel : part f2406 64 0 8=321670047095)

private theorem p2406k16 : fixed f2406 64 16=2604650223508 :=
  step p2406k8 (by decide +kernel : part f2406 64 8 8=2282980176413)

private theorem p2406k24 : fixed f2406 64 24=5881156465367 :=
  step p2406k16 (by decide +kernel : part f2406 64 16 8=3276506241859)

private theorem p2406k32 : fixed f2406 64 32=9337847586904 :=
  step p2406k24 (by decide +kernel : part f2406 64 24 8=3456691121537)

private theorem p2406k40 : fixed f2406 64 40=11052340838682 :=
  step p2406k32 (by decide +kernel : part f2406 64 32 8=1714493251778)

private theorem p2406k48 : fixed f2406 64 48=11215566341073 :=
  step p2406k40 (by decide +kernel : part f2406 64 40 8=163225502391)

private theorem p2406k56 : fixed f2406 64 56=12444540217448 :=
  step p2406k48 (by decide +kernel : part f2406 64 48 8=1228973876375)

theorem n2406 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)) 64 56=12444540217448 := f2406_eq ▸ p2406k56

private def f2408 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1423539) 12800), (Rat.mk' (86106446721) 400000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2408_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)=f2408 := by decide +kernel

private theorem p2408k8 : fixed f2408 128 8=385937377269 :=
  step (rfl : fixed f2408 128 0=0) (by decide +kernel : part f2408 128 0 8=385937377269)

private theorem p2408k16 : fixed f2408 128 16=5082982347449 :=
  step p2408k8 (by decide +kernel : part f2408 128 8 8=4697044970180)

private theorem p2408k24 : fixed f2408 128 24=18970495962967 :=
  step p2408k16 (by decide +kernel : part f2408 128 16 8=13887513615518)

private theorem p2408k32 : fixed f2408 128 32=41013941343113 :=
  step p2408k24 (by decide +kernel : part f2408 128 24 8=22043445380146)

private theorem p2408k40 : fixed f2408 128 40=66098492410780 :=
  step p2408k32 (by decide +kernel : part f2408 128 32 8=25084551067667)

private theorem p2408k48 : fixed f2408 128 48=90511630362467 :=
  step p2408k40 (by decide +kernel : part f2408 128 40 8=24413137951687)

private theorem p2408k56 : fixed f2408 128 56=114162403895167 :=
  step p2408k48 (by decide +kernel : part f2408 128 48 8=23650773532700)

private theorem p2408k64 : fixed f2408 128 64=140808529436980 :=
  step p2408k56 (by decide +kernel : part f2408 128 56 8=26646125541813)

private theorem p2408k72 : fixed f2408 128 72=176737853796688 :=
  step p2408k64 (by decide +kernel : part f2408 128 64 8=35929324359708)

private theorem p2408k80 : fixed f2408 128 80=192570061420042 :=
  step p2408k72 (by decide +kernel : part f2408 128 72 8=15832207623354)

private theorem p2408k88 : fixed f2408 128 88=197561437837552 :=
  step p2408k80 (by decide +kernel : part f2408 128 80 8=4991376417510)

private theorem p2408k96 : fixed f2408 128 96=204072891060392 :=
  step p2408k88 (by decide +kernel : part f2408 128 88 8=6511453222840)

private theorem p2408k104 : fixed f2408 128 104=219000752690464 :=
  step p2408k96 (by decide +kernel : part f2408 128 96 8=14927861630072)

private theorem p2408k106 : fixed f2408 128 106=226724920628350 :=
  step p2408k104 (by decide +kernel : part f2408 128 104 2=7724167937886)

theorem n2408 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)) 128 106=226724920628350 := f2408_eq ▸ p2408k106

private def f2409 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (12811851) 102400), (Rat.mk' (9567382969) 40000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2409_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)=f2409 := by decide +kernel

private theorem p2409k8 : fixed f2409 64 8=315832358507 :=
  step (rfl : fixed f2409 64 0=0) (by decide +kernel : part f2409 64 0 8=315832358507)

private theorem p2409k16 : fixed f2409 64 16=2402087418161 :=
  step p2409k8 (by decide +kernel : part f2409 64 8 8=2086255059654)

private theorem p2409k24 : fixed f2409 64 24=4952436716130 :=
  step p2409k16 (by decide +kernel : part f2409 64 16 8=2550349297969)

private theorem p2409k32 : fixed f2409 64 32=7274405571781 :=
  step p2409k24 (by decide +kernel : part f2409 64 24 8=2321968855651)

private theorem p2409k40 : fixed f2409 64 40=9570301022266 :=
  step p2409k32 (by decide +kernel : part f2409 64 32 8=2295895450485)

private theorem p2409k48 : fixed f2409 64 48=10005510258872 :=
  step p2409k40 (by decide +kernel : part f2409 64 40 8=435209236606)

private theorem p2409k56 : fixed f2409 64 56=13111639978119 :=
  step p2409k48 (by decide +kernel : part f2409 64 48 8=3106129719247)

theorem n2409 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)) 64 56=13111639978119 := f2409_eq ▸ p2409k56

end Borcea.HighDrift.Light.Remaining299
