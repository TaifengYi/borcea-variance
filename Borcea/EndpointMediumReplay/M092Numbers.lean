import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2686 : Frame := ⟨(Rat.mk' (41797) 25000), (Rat.mk' (327130234209) 1600000000), (Rat.mk' (1746989209) 5000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2686_eq : frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2297/5000)=f2686 := by decide +kernel

private theorem p2686k8 : fixed f2686 32 8=149034306272 :=
  step (rfl : fixed f2686 32 0=0) (by decide +kernel : part f2686 32 0 8=149034306272)

private theorem p2686k16 : fixed f2686 32 16=318676417300 :=
  step p2686k8 (by decide +kernel : part f2686 32 8 8=169642111028)

private theorem p2686k21 : fixed f2686 32 21=391615885738 :=
  step p2686k16 (by decide +kernel : part f2686 32 16 5=72939468438)

theorem n2686 : fixed (frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2297/5000)) 32 21=391615885738 := f2686_eq ▸ p2686k21

private def f2688 : Frame := ⟨(Rat.mk' (41797) 25000), (Rat.mk' (1356230272329) 6400000000), (Rat.mk' (1746989209) 5000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2688_eq : frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4677/10000)=f2688 := by decide +kernel

private theorem p2688k8 : fixed f2688 128 8=381365742340 :=
  step (rfl : fixed f2688 128 0=0) (by decide +kernel : part f2688 128 0 8=381365742340)

private theorem p2688k16 : fixed f2688 128 16=4846662531602 :=
  step p2688k8 (by decide +kernel : part f2688 128 8 8=4465296789262)

private theorem p2688k24 : fixed f2688 128 24=17320529978538 :=
  step p2688k16 (by decide +kernel : part f2688 128 16 8=12473867446936)

private theorem p2688k32 : fixed f2688 128 32=36274264215603 :=
  step p2688k24 (by decide +kernel : part f2688 128 24 8=18953734237065)

private theorem p2688k40 : fixed f2688 128 40=58099834874246 :=
  step p2688k32 (by decide +kernel : part f2688 128 32 8=21825570658643)

private theorem p2688k48 : fixed f2688 128 48=81709646272516 :=
  step p2688k40 (by decide +kernel : part f2688 128 40 8=23609811398270)

private theorem p2688k56 : fixed f2688 128 56=109567288698288 :=
  step p2688k48 (by decide +kernel : part f2688 128 48 8=27857642425772)

private theorem p2688k64 : fixed f2688 128 64=137749984132885 :=
  step p2688k56 (by decide +kernel : part f2688 128 56 8=28182695434597)

private theorem p2688k72 : fixed f2688 128 72=146110023594409 :=
  step p2688k64 (by decide +kernel : part f2688 128 64 8=8360039461524)

private theorem p2688k80 : fixed f2688 128 80=147504471264119 :=
  step p2688k72 (by decide +kernel : part f2688 128 72 8=1394447669710)

private theorem p2688k84 : fixed f2688 128 84=147792371576360 :=
  step p2688k80 (by decide +kernel : part f2688 128 80 4=287900312241)

theorem n2688 : fixed (frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4677/10000)) 128 84=147792371576360 := f2688_eq ▸ p2688k84

private def f2689 : Frame := ⟨(Rat.mk' (41797) 25000), (Rat.mk' (327130234209) 1600000000), (Rat.mk' (1746989209) 5000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2689_eq : frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2297/5000)=f2689 := by decide +kernel

private theorem p2689k8 : fixed f2689 64 8=302901047318 :=
  step (rfl : fixed f2689 64 0=0) (by decide +kernel : part f2689 64 0 8=302901047318)

private theorem p2689k16 : fixed f2689 64 16=2127034955042 :=
  step p2689k8 (by decide +kernel : part f2689 64 8 8=1824133907724)

private theorem p2689k24 : fixed f2689 64 24=4400631185650 :=
  step p2689k16 (by decide +kernel : part f2689 64 16 8=2273596230608)

private theorem p2689k32 : fixed f2689 64 32=7794117357313 :=
  step p2689k24 (by decide +kernel : part f2689 64 24 8=3393486171663)

private theorem p2689k40 : fixed f2689 64 40=8697559281277 :=
  step p2689k32 (by decide +kernel : part f2689 64 32 8=903441923964)

private theorem p2689k42 : fixed f2689 64 42=8734084028635 :=
  step p2689k40 (by decide +kernel : part f2689 64 40 2=36524747358)

theorem n2689 : fixed (frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2297/5000)) 64 42=8734084028635 := f2689_eq ▸ p2689k42

private def f2690 : Frame := ⟨(Rat.mk' (41797) 25000), (Rat.mk' (49000692321) 256000000), (Rat.mk' (1746989209) 5000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2690_eq : frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (889/2000)=f2690 := by decide +kernel

private theorem p2690k8 : fixed f2690 32 8=139580039421 :=
  step (rfl : fixed f2690 32 0=0) (by decide +kernel : part f2690 32 0 8=139580039421)

private theorem p2690k16 : fixed f2690 32 16=454847920664 :=
  step p2690k8 (by decide +kernel : part f2690 32 8 8=315267881243)

private theorem p2690k21 : fixed f2690 32 21=576644939994 :=
  step p2690k16 (by decide +kernel : part f2690 32 16 5=121797019330)

theorem n2690 : fixed (frame ⟨⟨(249/160),(41797/25000)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (889/2000)) 32 21=576644939994 := f2690_eq ▸ p2690k21

private def f2692 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (5240967627) 25000000), (Rat.mk' (102245) 256), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2692_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2097/5000)=f2692 := by decide +kernel

private theorem p2692k8 : fixed f2692 32 8=146208385795 :=
  step (rfl : fixed f2692 32 0=0) (by decide +kernel : part f2692 32 0 8=146208385795)

private theorem p2692k16 : fixed f2692 32 16=315708684330 :=
  step p2692k8 (by decide +kernel : part f2692 32 8 8=169500298535)

private theorem p2692k22 : fixed f2692 32 22=414922261757 :=
  step p2692k16 (by decide +kernel : part f2692 32 16 6=99213577427)

theorem n2692 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2097/5000)) 32 22=414922261757 := f2692_eq ▸ p2692k22

private def f2697 : Frame := ⟨(Rat.mk' (172969) 100000), (Rat.mk' (36024107189231329) 156250000000000), (Rat.mk' (209427924727) 640000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2697_eq : frame ⟨⟨(41797/25000),(172969/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4541/10000)=f2697 := by decide +kernel

private theorem p2697k8 : fixed f2697 64 8=304395679532 :=
  step (rfl : fixed f2697 64 0=0) (by decide +kernel : part f2697 64 0 8=304395679532)

private theorem p2697k16 : fixed f2697 64 16=2197263341630 :=
  step p2697k8 (by decide +kernel : part f2697 64 8 8=1892867662098)

private theorem p2697k24 : fixed f2697 64 24=4901863220679 :=
  step p2697k16 (by decide +kernel : part f2697 64 16 8=2704599879049)

private theorem p2697k32 : fixed f2697 64 32=8410313913634 :=
  step p2697k24 (by decide +kernel : part f2697 64 24 8=3508450692955)

private theorem p2697k39 : fixed f2697 64 39=8914353266292 :=
  step p2697k32 (by decide +kernel : part f2697 64 32 7=504039352658)

theorem n2697 : fixed (frame ⟨⟨(41797/25000),(172969/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4541/10000)) 64 39=8914353266292 := f2697_eq ▸ p2697k39

private def f2698 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (582645510088966809) 2500000000000000), (Rat.mk' (715715) 2048), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2698_eq : frame ⟨⟨(172969/100000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4413/10000)=f2698 := by decide +kernel

private theorem p2698k8 : fixed f2698 64 8=303576835916 :=
  step (rfl : fixed f2698 64 0=0) (by decide +kernel : part f2698 64 0 8=303576835916)

private theorem p2698k16 : fixed f2698 64 16=2177013564434 :=
  step p2698k8 (by decide +kernel : part f2698 64 8 8=1873436728518)

private theorem p2698k24 : fixed f2698 64 24=4835573192734 :=
  step p2698k16 (by decide +kernel : part f2698 64 16 8=2658559628300)

private theorem p2698k32 : fixed f2698 64 32=8572647771628 :=
  step p2698k24 (by decide +kernel : part f2698 64 24 8=3737074578894)

private theorem p2698k40 : fixed f2698 64 40=9105421022527 :=
  step p2698k32 (by decide +kernel : part f2698 64 32 8=532773250899)

theorem n2698 : fixed (frame ⟨⟨(172969/100000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4413/10000)) 64 40=9105421022527 := f2698_eq ▸ p2698k40

private def f2699 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (8203667409661801) 39062500000000), (Rat.mk' (715715) 2048), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2699_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2167/5000)=f2699 := by decide +kernel

private theorem p2699k8 : fixed f2699 64 8=300731038144 :=
  step (rfl : fixed f2699 64 0=0) (by decide +kernel : part f2699 64 0 8=300731038144)

private theorem p2699k16 : fixed f2699 64 16=2074621729889 :=
  step p2699k8 (by decide +kernel : part f2699 64 8 8=1773890691745)

private theorem p2699k24 : fixed f2699 64 24=4225306582394 :=
  step p2699k16 (by decide +kernel : part f2699 64 16 8=2150684852505)

private theorem p2699k32 : fixed f2699 64 32=7501966957537 :=
  step p2699k24 (by decide +kernel : part f2699 64 24 8=3276660375143)

private theorem p2699k40 : fixed f2699 64 40=8452827530263 :=
  step p2699k32 (by decide +kernel : part f2699 64 32 8=950860572726)

theorem n2699 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2167/5000)) 64 40=8452827530263 := f2699_eq ▸ p2699k40

private def f2700 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (12228924463) 50000000), (Rat.mk' (102245) 256), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2700_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2167/5000)=f2700 := by decide +kernel

private theorem p2700k8 : fixed f2700 64 8=298912441100 :=
  step (rfl : fixed f2700 64 0=0) (by decide +kernel : part f2700 64 0 8=298912441100)

private theorem p2700k16 : fixed f2700 64 16=2063999356748 :=
  step p2700k8 (by decide +kernel : part f2700 64 8 8=1765086915648)

private theorem p2700k24 : fixed f2700 64 24=4416774579197 :=
  step p2700k16 (by decide +kernel : part f2700 64 16 8=2352775222449)

private theorem p2700k32 : fixed f2700 64 32=7746265115811 :=
  step p2700k24 (by decide +kernel : part f2700 64 24 8=3329490536614)

private theorem p2700k40 : fixed f2700 64 40=8146685764810 :=
  step p2700k32 (by decide +kernel : part f2700 64 32 8=400420648999)

private theorem p2700k44 : fixed f2700 64 44=8167117281112 :=
  step p2700k40 (by decide +kernel : part f2700 64 40 4=20431516302)

theorem n2700 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2167/5000)) 64 44=8167117281112 := f2700_eq ▸ p2700k44

private def f2701 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (5240967627) 25000000), (Rat.mk' (102245) 256), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2701_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2097/5000)=f2701 := by decide +kernel

private theorem p2701k8 : fixed f2701 32 8=127058505618 :=
  step (rfl : fixed f2701 32 0=0) (by decide +kernel : part f2701 32 0 8=127058505618)

private theorem p2701k16 : fixed f2701 32 16=366400075843 :=
  step p2701k8 (by decide +kernel : part f2701 32 8 8=239341570225)

private theorem p2701k22 : fixed f2701 32 22=465613653270 :=
  step p2701k16 (by decide +kernel : part f2701 32 16 6=99213577427)

theorem n2701 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2097/5000)) 32 22=465613653270 := f2701_eq ▸ p2701k22

private def f2702 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (186003) 1024), (Rat.mk' (102245) 256), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2702_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)=f2702 := by decide +kernel

private theorem p2702k8 : fixed f2702 32 8=116589668677 :=
  step (rfl : fixed f2702 32 0=0) (by decide +kernel : part f2702 32 0 8=116589668677)

private theorem p2702k16 : fixed f2702 32 16=242176714631 :=
  step p2702k8 (by decide +kernel : part f2702 32 8 8=125587045954)

private theorem p2702k22 : fixed f2702 32 22=361507602858 :=
  step p2702k16 (by decide +kernel : part f2702 32 16 6=119330888227)

theorem n2702 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)) 32 22=361507602858 := f2702_eq ▸ p2702k22

end Borcea.HighDrift.Light.Medium299
