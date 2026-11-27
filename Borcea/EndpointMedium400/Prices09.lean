import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3408 : Frame := ⟨(Rat.mk' (138281) 100000), (Rat.mk' (3258240561) 16000000), (Rat.mk' (19121634961) 64000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3408_eq : frame ⟨⟨(53/40),(138281/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1077/2000)=f3408 := by decide +kernel

private theorem p3408k8 : fixed f3408 64 8=314377114038 :=
  step (rfl : fixed f3408 64 0=0) (by decide +kernel : part f3408 64 0 8=314377114038)

private theorem p3408k16 : fixed f3408 64 16=2442411063104 :=
  step p3408k8 (by decide +kernel : part f3408 64 8 8=2128033949066)

private theorem p3408k24 : fixed f3408 64 24=5530750479060 :=
  step p3408k16 (by decide +kernel : part f3408 64 16 8=3088339415956)

private theorem p3408k32 : fixed f3408 64 32=9041057025525 :=
  step p3408k24 (by decide +kernel : part f3408 64 24 8=3510306546465)

private theorem p3408k40 : fixed f3408 64 40=9613130769101 :=
  step p3408k32 (by decide +kernel : part f3408 64 32 8=572073743576)

private theorem p3408k44 : fixed f3408 64 44=9635682341976 :=
  step p3408k40 (by decide +kernel : part f3408 64 40 4=22551572875)

theorem n3408 : fixed (frame ⟨⟨(53/40),(138281/100000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1077/2000)) 64 44=9635682341976 := f3408_eq ▸ p3408k44

private def f3409 : Frame := ⟨(Rat.mk' (72031) 50000), (Rat.mk' (8103768018106761) 39062500000000), (Rat.mk' (5188464961) 16000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3409_eq : frame ⟨⟨(138281/100000),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (651/1250)=f3409 := by decide +kernel

private theorem p3409k8 : fixed f3409 64 8=312969962970 :=
  step (rfl : fixed f3409 64 0=0) (by decide +kernel : part f3409 64 0 8=312969962970)

private theorem p3409k16 : fixed f3409 64 16=2417858641492 :=
  step p3409k8 (by decide +kernel : part f3409 64 8 8=2104888678522)

private theorem p3409k24 : fixed f3409 64 24=5530231894208 :=
  step p3409k16 (by decide +kernel : part f3409 64 16 8=3112373252716)

private theorem p3409k32 : fixed f3409 64 32=9194331054030 :=
  step p3409k24 (by decide +kernel : part f3409 64 24 8=3664099159822)

private theorem p3409k40 : fixed f3409 64 40=9762560099809 :=
  step p3409k32 (by decide +kernel : part f3409 64 32 8=568229045779)

private theorem p3409k45 : fixed f3409 64 45=9794407658525 :=
  step p3409k40 (by decide +kernel : part f3409 64 40 5=31847558716)

theorem n3409 : fixed (frame ⟨⟨(138281/100000),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (651/1250)) 64 45=9794407658525 := f3409_eq ▸ p3409k45

private def f3410 : Frame := ⟨(Rat.mk' (72031) 50000), (Rat.mk' (71268175521) 400000000), (Rat.mk' (5188464961) 16000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3410_eq : frame ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5037/10000)=f3410 := by decide +kernel

private theorem p3410k8 : fixed f3410 64 8=303937760668 :=
  step (rfl : fixed f3410 64 0=0) (by decide +kernel : part f3410 64 0 8=303937760668)

private theorem p3410k16 : fixed f3410 64 16=2127495275107 :=
  step p3410k8 (by decide +kernel : part f3410 64 8 8=1823557514439)

private theorem p3410k24 : fixed f3410 64 24=4229536886945 :=
  step p3410k16 (by decide +kernel : part f3410 64 16 8=2102041611838)

private theorem p3410k32 : fixed f3410 64 32=6876914386736 :=
  step p3410k24 (by decide +kernel : part f3410 64 24 8=2647377499791)

private theorem p3410k40 : fixed f3410 64 40=8125579908161 :=
  step p3410k32 (by decide +kernel : part f3410 64 32 8=1248665521425)

private theorem p3410k44 : fixed f3410 64 44=8220699928481 :=
  step p3410k40 (by decide +kernel : part f3410 64 40 4=95120020320)

theorem n3410 : fixed (frame ⟨⟨(53/40),(72031/50000)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5037/10000)) 64 44=8220699928481 := f3410_eq ▸ p3410k44

private def f3412 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (5188464961) 25000000), (Rat.mk' (1550025) 4096), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f3412_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (1181/2500)=f3412 := by decide +kernel

private theorem p3412k8 : fixed f3412 32 8=145995875103 :=
  step (rfl : fixed f3412 32 0=0) (by decide +kernel : part f3412 32 0 8=145995875103)

private theorem p3412k16 : fixed f3412 32 16=295813568341 :=
  step p3412k8 (by decide +kernel : part f3412 32 8 8=149817693238)

private theorem p3412k23 : fixed f3412 32 23=348495025125 :=
  step p3412k16 (by decide +kernel : part f3412 32 16 7=52681456784)

theorem n3412 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (1181/2500)) 32 23=348495025125 := f3412_eq ▸ p3412k23

private def f3415 : Frame := ⟨(Rat.mk' (37461) 25000), (Rat.mk' (131847616468609441) 625000000000000), (Rat.mk' (1403326521) 4000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f3415_eq : frame ⟨⟨(72031/50000),(37461/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (5041/10000)=f3415 := by decide +kernel

private theorem p3415k8 : fixed f3415 128 8=381299283055 :=
  step (rfl : fixed f3415 128 0=0) (by decide +kernel : part f3415 128 0 8=381299283055)

private theorem p3415k16 : fixed f3415 128 16=4844307365936 :=
  step p3415k8 (by decide +kernel : part f3415 128 8 8=4463008082881)

private theorem p3415k24 : fixed f3415 128 24=17298553686866 :=
  step p3415k16 (by decide +kernel : part f3415 128 16 8=12454246320930)

private theorem p3415k32 : fixed f3415 128 32=36124816752577 :=
  step p3415k24 (by decide +kernel : part f3415 128 24 8=18826263065711)

private theorem p3415k40 : fixed f3415 128 40=57589650887212 :=
  step p3415k32 (by decide +kernel : part f3415 128 32 8=21464834134635)

private theorem p3415k48 : fixed f3415 128 48=80436291386661 :=
  step p3415k40 (by decide +kernel : part f3415 128 40 8=22846640499449)

private theorem p3415k56 : fixed f3415 128 56=106830538525771 :=
  step p3415k48 (by decide +kernel : part f3415 128 48 8=26394247139110)

private theorem p3415k64 : fixed f3415 128 64=131769063867692 :=
  step p3415k56 (by decide +kernel : part f3415 128 56 8=24938525341921)

private theorem p3415k72 : fixed f3415 128 72=138334414778428 :=
  step p3415k64 (by decide +kernel : part f3415 128 64 8=6565350910736)

private theorem p3415k80 : fixed f3415 128 80=139259989556249 :=
  step p3415k72 (by decide +kernel : part f3415 128 72 8=925574777821)

private theorem p3415k88 : fixed f3415 128 88=139547219505907 :=
  step p3415k80 (by decide +kernel : part f3415 128 80 8=287229949658)

private theorem p3415k91 : fixed f3415 128 91=139659916924756 :=
  step p3415k88 (by decide +kernel : part f3415 128 88 3=112697418849)

theorem n3415 : fixed (frame ⟨⟨(72031/50000),(37461/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (5041/10000)) 128 91=139659916924756 := f3415_eq ▸ p3415k91

private def f3416 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (1403326521) 6250000), (Rat.mk' (1550025) 4096), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f3416_eq : frame ⟨⟨(37461/25000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4883/10000)=f3416 := by decide +kernel

private theorem p3416k8 : fixed f3416 128 8=379512111722 :=
  step (rfl : fixed f3416 128 0=0) (by decide +kernel : part f3416 128 0 8=379512111722)

private theorem p3416k16 : fixed f3416 128 16=4751116669443 :=
  step p3416k8 (by decide +kernel : part f3416 128 8 8=4371604557721)

private theorem p3416k24 : fixed f3416 128 24=16611281352208 :=
  step p3416k16 (by decide +kernel : part f3416 128 16 8=11860164682765)

private theorem p3416k32 : fixed f3416 128 32=33965907381506 :=
  step p3416k24 (by decide +kernel : part f3416 128 24 8=17354626029298)

private theorem p3416k40 : fixed f3416 128 40=53377053245685 :=
  step p3416k32 (by decide +kernel : part f3416 128 32 8=19411145864179)

private theorem p3416k48 : fixed f3416 128 48=74007465958732 :=
  step p3416k40 (by decide +kernel : part f3416 128 40 8=20630412713047)

private theorem p3416k56 : fixed f3416 128 56=98358328099630 :=
  step p3416k48 (by decide +kernel : part f3416 128 48 8=24350862140898)

private theorem p3416k64 : fixed f3416 128 64=119974544904214 :=
  step p3416k56 (by decide +kernel : part f3416 128 56 8=21616216804584)

private theorem p3416k72 : fixed f3416 128 72=125066866774077 :=
  step p3416k64 (by decide +kernel : part f3416 128 64 8=5092321869863)

private theorem p3416k80 : fixed f3416 128 80=125721084027410 :=
  step p3416k72 (by decide +kernel : part f3416 128 72 8=654217253333)

private theorem p3416k88 : fixed f3416 128 88=125921467099776 :=
  step p3416k80 (by decide +kernel : part f3416 128 80 8=200383072366)

private theorem p3416k92 : fixed f3416 128 92=126023584996506 :=
  step p3416k88 (by decide +kernel : part f3416 128 88 4=102117896730)

theorem n3416 : fixed (frame ⟨⟨(37461/25000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4883/10000)) 128 92=126023584996506 := f3416_eq ▸ p3416k92

private def f3417 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (5188464961) 25000000), (Rat.mk' (1550025) 4096), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f3417_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1181/2500)=f3417 := by decide +kernel

private theorem p3417k8 : fixed f3417 32 8=127225829803 :=
  step (rfl : fixed f3417 32 0=0) (by decide +kernel : part f3417 32 0 8=127225829803)

private theorem p3417k16 : fixed f3417 32 16=361330049048 :=
  step p3417k8 (by decide +kernel : part f3417 32 8 8=234104219245)

private theorem p3417k23 : fixed f3417 32 23=432612330217 :=
  step p3417k16 (by decide +kernel : part f3417 32 16 7=71282281169)

theorem n3417 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1181/2500)) 32 23=432612330217 := f3417_eq ▸ p3417k23

private def f3420 : Frame := ⟨(Rat.mk' (72031) 50000), (Rat.mk' (14045) 64), (Rat.mk' (15565394883) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3420_eq : frame ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (651/1250)=f3420 := by decide +kernel

private theorem p3420k8 : fixed f3420 128 8=380073533888 :=
  step (rfl : fixed f3420 128 0=0) (by decide +kernel : part f3420 128 0 8=380073533888)

private theorem p3420k16 : fixed f3420 128 16=4780161918603 :=
  step p3420k8 (by decide +kernel : part f3420 128 8 8=4400088384715)

private theorem p3420k24 : fixed f3420 128 24=16787546421462 :=
  step p3420k16 (by decide +kernel : part f3420 128 16 8=12007384502859)

private theorem p3420k32 : fixed f3420 128 32=34324110123202 :=
  step p3420k24 (by decide +kernel : part f3420 128 24 8=17536563701740)

private theorem p3420k40 : fixed f3420 128 40=53401215874454 :=
  step p3420k32 (by decide +kernel : part f3420 128 32 8=19077105751252)

private theorem p3420k48 : fixed f3420 128 48=72542094728874 :=
  step p3420k40 (by decide +kernel : part f3420 128 40 8=19140878854420)

private theorem p3420k56 : fixed f3420 128 56=93189672937863 :=
  step p3420k48 (by decide +kernel : part f3420 128 48 8=20647578208989)

private theorem p3420k64 : fixed f3420 128 64=112572812708594 :=
  step p3420k56 (by decide +kernel : part f3420 128 56 8=19383139770731)

private theorem p3420k72 : fixed f3420 128 72=117396192711640 :=
  step p3420k64 (by decide +kernel : part f3420 128 64 8=4823380003046)

private theorem p3420k80 : fixed f3420 128 80=117978134236798 :=
  step p3420k72 (by decide +kernel : part f3420 128 72 8=581941525158)

private theorem p3420k88 : fixed f3420 128 88=118123507016049 :=
  step p3420k80 (by decide +kernel : part f3420 128 80 8=145372779251)

private theorem p3420k96 : fixed f3420 128 96=118300922423421 :=
  step p3420k88 (by decide +kernel : part f3420 128 88 8=177415407372)

private theorem p3420k98 : fixed f3420 128 98=118364258965776 :=
  step p3420k96 (by decide +kernel : part f3420 128 96 2=63336542355)

theorem n3420 : fixed (frame ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (651/1250)) 128 98=118364258965776 := f3420_eq ▸ p3420k98

private def f3421 : Frame := ⟨(Rat.mk' (72031) 50000), (Rat.mk' (14045) 64), (Rat.mk' (15565394883) 40000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3421_eq : frame ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5037/10000)=f3421 := by decide +kernel

private theorem p3421k8 : fixed f3421 32 8=118800125324 :=
  step (rfl : fixed f3421 32 0=0) (by decide +kernel : part f3421 32 0 8=118800125324)

private theorem p3421k16 : fixed f3421 32 16=306004671450 :=
  step p3421k8 (by decide +kernel : part f3421 32 8 8=187204546126)

private theorem p3421k24 : fixed f3421 32 24=348934712776 :=
  step p3421k16 (by decide +kernel : part f3421 32 16 8=42930041326)

private theorem p3421k25 : fixed f3421 32 25=351025382350 :=
  step p3421k24 (by decide +kernel : part f3421 32 24 1=2090669574)

theorem n3421 : fixed (frame ⟨⟨(53/40),(72031/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5037/10000)) 32 25=351025382350 := f3421_eq ▸ p3421k25

private def f3422 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (5188464961) 20000000), (Rat.mk' (930015) 2048), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3422_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1181/2500)=f3422 := by decide +kernel

private theorem p3422k8 : fixed f3422 64 8=292237016583 :=
  step (rfl : fixed f3422 64 0=0) (by decide +kernel : part f3422 64 0 8=292237016583)

private theorem p3422k16 : fixed f3422 64 16=1910660969528 :=
  step p3422k8 (by decide +kernel : part f3422 64 8 8=1618423952945)

private theorem p3422k24 : fixed f3422 64 24=3862671309243 :=
  step p3422k16 (by decide +kernel : part f3422 64 16 8=1952010339715)

private theorem p3422k32 : fixed f3422 64 32=6239308633206 :=
  step p3422k24 (by decide +kernel : part f3422 64 24 8=2376637323963)

private theorem p3422k40 : fixed f3422 64 40=6421349990738 :=
  step p3422k32 (by decide +kernel : part f3422 64 32 8=182041357532)

private theorem p3422k48 : fixed f3422 64 48=6430503975935 :=
  step p3422k40 (by decide +kernel : part f3422 64 40 8=9153985197)

private theorem p3422k51 : fixed f3422 64 51=6437640119654 :=
  step p3422k48 (by decide +kernel : part f3422 64 48 3=7136143719)

theorem n3422 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1181/2500)) 64 51=6437640119654 := f3422_eq ▸ p3422k51

private def f3423 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (2809) 16), (Rat.mk' (930015) 2048), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3423_eq : frame ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)=f3423 := by decide +kernel

private theorem p3423k8 : fixed f3423 32 8=120150082468 :=
  step (rfl : fixed f3423 32 0=0) (by decide +kernel : part f3423 32 0 8=120150082468)

private theorem p3423k16 : fixed f3423 32 16=256415957590 :=
  step p3423k8 (by decide +kernel : part f3423 32 8 8=136265875122)

private theorem p3423k24 : fixed f3423 32 24=378752537453 :=
  step p3423k16 (by decide +kernel : part f3423 32 16 8=122336579863)

private theorem p3423k25 : fixed f3423 32 25=396314373731 :=
  step p3423k24 (by decide +kernel : part f3423 32 24 1=17561836278)

theorem n3423 : fixed (frame ⟨⟨(53/40),(249/160)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)) 32 25=396314373731 := f3423_eq ▸ p3423k25

private def f3476 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (62001) 256), (Rat.mk' (511225) 1024), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f3476_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2167/5000)=f3476 := by decide +kernel

private theorem p3476k8 : fixed f3476 32 8=125414767600 :=
  step (rfl : fixed f3476 32 0=0) (by decide +kernel : part f3476 32 0 8=125414767600)

private theorem p3476k16 : fixed f3476 32 16=225021383799 :=
  step p3476k8 (by decide +kernel : part f3476 32 8 8=99606616199)

private theorem p3476k24 : fixed f3476 32 24=272634645029 :=
  step p3476k16 (by decide +kernel : part f3476 32 16 8=47613261230)

private theorem p3476k25 : fixed f3476 32 25=275466988550 :=
  step p3476k24 (by decide +kernel : part f3476 32 24 1=2832343521)

theorem n3476 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2167/5000)) 32 25=275466988550 := f3476_eq ▸ p3476k25

private def f3478 : Frame := ⟨(Rat.mk' (41797) 25000), (Rat.mk' (62001) 256), (Rat.mk' (1746989209) 4000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f3478_eq : frame ⟨⟨(249/160),(41797/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2297/5000)=f3478 := by decide +kernel

private theorem p3478k8 : fixed f3478 128 8=377249054681 :=
  step (rfl : fixed f3478 128 0=0) (by decide +kernel : part f3478 128 0 8=377249054681)

private theorem p3478k16 : fixed f3478 128 16=4635010268961 :=
  step p3478k8 (by decide +kernel : part f3478 128 8 8=4257761214280)

private theorem p3478k24 : fixed f3478 128 24=15775609491596 :=
  step p3478k16 (by decide +kernel : part f3478 128 16 8=11140599222635)

private theorem p3478k32 : fixed f3478 128 32=31321780879976 :=
  step p3478k24 (by decide +kernel : part f3478 128 24 8=15546171388380)

private theorem p3478k40 : fixed f3478 128 40=47894275763226 :=
  step p3478k32 (by decide +kernel : part f3478 128 32 8=16572494883250)

private theorem p3478k48 : fixed f3478 128 48=65694410562224 :=
  step p3478k40 (by decide +kernel : part f3478 128 40 8=17800134798998)

private theorem p3478k56 : fixed f3478 128 56=89832192401036 :=
  step p3478k48 (by decide +kernel : part f3478 128 48 8=24137781838812)

private theorem p3478k64 : fixed f3478 128 64=108787394564088 :=
  step p3478k56 (by decide +kernel : part f3478 128 56 8=18955202163052)

private theorem p3478k72 : fixed f3478 128 72=112744764754163 :=
  step p3478k64 (by decide +kernel : part f3478 128 64 8=3957370190075)

private theorem p3478k80 : fixed f3478 128 80=113220420095979 :=
  step p3478k72 (by decide +kernel : part f3478 128 72 8=475655341816)

private theorem p3478k88 : fixed f3478 128 88=113369853895350 :=
  step p3478k80 (by decide +kernel : part f3478 128 80 8=149433799371)

private theorem p3478k95 : fixed f3478 128 95=113507715776436 :=
  step p3478k88 (by decide +kernel : part f3478 128 88 7=137861881086)

theorem n3478 : fixed (frame ⟨⟨(249/160),(41797/25000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2297/5000)) 128 95=113507715776436 := f3478_eq ▸ p3478k95

private def f3479 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (1746989209) 6250000), (Rat.mk' (511225) 1024), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f3479_eq : frame ⟨⟨(41797/25000),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2167/5000)=f3479 := by decide +kernel

private theorem p3479k8 : fixed f3479 64 8=285265188716 :=
  step (rfl : fixed f3479 64 0=0) (by decide +kernel : part f3479 64 0 8=285265188716)

private theorem p3479k16 : fixed f3479 64 16=1761642292935 :=
  step p3479k8 (by decide +kernel : part f3479 64 8 8=1476377104219)

private theorem p3479k24 : fixed f3479 64 24=3388604156093 :=
  step p3479k16 (by decide +kernel : part f3479 64 16 8=1626961863158)

private theorem p3479k32 : fixed f3479 64 32=5440850104373 :=
  step p3479k24 (by decide +kernel : part f3479 64 24 8=2052245948280)

private theorem p3479k40 : fixed f3479 64 40=5611691486976 :=
  step p3479k32 (by decide +kernel : part f3479 64 32 8=170841382603)

private theorem p3479k48 : fixed f3479 64 48=5622280309314 :=
  step p3479k40 (by decide +kernel : part f3479 64 40 8=10588822338)

private theorem p3479k49 : fixed f3479 64 49=5624272429839 :=
  step p3479k48 (by decide +kernel : part f3479 64 48 1=1992120525)

theorem n3479 : fixed (frame ⟨⟨(41797/25000),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2167/5000)) 64 49=5624272429839 := f3479_eq ▸ p3479k49

private def f3480 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (62001) 256), (Rat.mk' (511225) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3480_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2097/5000)=f3480 := by decide +kernel

private theorem p3480k8 : fixed f3480 32 8=107016386992 :=
  step (rfl : fixed f3480 32 0=0) (by decide +kernel : part f3480 32 0 8=107016386992)

private theorem p3480k16 : fixed f3480 32 16=246920460539 :=
  step p3480k8 (by decide +kernel : part f3480 32 8 8=139904073547)

private theorem p3480k24 : fixed f3480 32 24=294533721769 :=
  step p3480k16 (by decide +kernel : part f3480 32 16 8=47613261230)

private theorem p3480k25 : fixed f3480 32 25=297366065290 :=
  step p3480k24 (by decide +kernel : part f3480 32 24 1=2832343521)

theorem n3480 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(5/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2097/5000)) 32 25=297366065290 := f3480_eq ▸ p3480k25

private def f3481 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (310005) 1024), (Rat.mk' (306735) 512), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3481_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2097/5000)=f3481 := by decide +kernel

private theorem p3481k8 : fixed f3481 64 8=276595427617 :=
  step (rfl : fixed f3481 64 0=0) (by decide +kernel : part f3481 64 0 8=276595427617)

private theorem p3481k16 : fixed f3481 64 16=1589999144444 :=
  step p3481k8 (by decide +kernel : part f3481 64 8 8=1313403716827)

private theorem p3481k24 : fixed f3481 64 24=2865042541530 :=
  step p3481k16 (by decide +kernel : part f3481 64 16 8=1275043397086)

private theorem p3481k32 : fixed f3481 64 32=4356340319740 :=
  step p3481k24 (by decide +kernel : part f3481 64 24 8=1491297778210)

private theorem p3481k40 : fixed f3481 64 40=4454348347252 :=
  step p3481k32 (by decide +kernel : part f3481 64 32 8=98008027512)

private theorem p3481k48 : fixed f3481 64 48=4458532480387 :=
  step p3481k40 (by decide +kernel : part f3481 64 40 8=4184133135)

private theorem p3481k53 : fixed f3481 64 53=4467658774324 :=
  step p3481k48 (by decide +kernel : part f3481 64 48 5=9126293937)

theorem n3481 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2097/5000)) 64 53=4467658774324 := f3481_eq ▸ p3481k53

private def f3482 : Frame := ⟨(Rat.mk' (143) 80), (Rat.mk' (62001) 256), (Rat.mk' (306735) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3482_eq : frame ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)=f3482 := by decide +kernel

private theorem p3482k8 : fixed f3482 16 8=11224141111 :=
  step (rfl : fixed f3482 16 0=0) (by decide +kernel : part f3482 16 0 8=11224141111)

private theorem p3482k13 : fixed f3482 16 13=17663532884 :=
  step p3482k8 (by decide +kernel : part f3482 16 8 5=6439391773)

theorem n3482 : fixed (frame ⟨⟨(249/160),(143/80)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (991/2500)) 16 13=17663532884 := f3482_eq ▸ p3482k13

private def f3504 : Frame := ⟨(Rat.mk' (72031) 50000), (Rat.mk' (8427) 32), (Rat.mk' (5188464961) 10000000), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3504_eq : frame ⟨⟨(53/40),(72031/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5037/10000)=f3504 := by decide +kernel

private theorem p3504k8 : fixed f3504 64 8=290319836328 :=
  step (rfl : fixed f3504 64 0=0) (by decide +kernel : part f3504 64 0 8=290319836328)

private theorem p3504k16 : fixed f3504 64 16=1868460778205 :=
  step p3504k8 (by decide +kernel : part f3504 64 8 8=1578140941877)

private theorem p3504k24 : fixed f3504 64 24=3714501679729 :=
  step p3504k16 (by decide +kernel : part f3504 64 16 8=1846040901524)

private theorem p3504k32 : fixed f3504 64 32=5828066892638 :=
  step p3504k24 (by decide +kernel : part f3504 64 24 8=2113565212909)

private theorem p3504k40 : fixed f3504 64 40=5961230368250 :=
  step p3504k32 (by decide +kernel : part f3504 64 32 8=133163475612)

private theorem p3504k48 : fixed f3504 64 48=5965550164316 :=
  step p3504k40 (by decide +kernel : part f3504 64 40 8=4319796066)

private theorem p3504k55 : fixed f3504 64 55=5994786086525 :=
  step p3504k48 (by decide +kernel : part f3504 64 48 7=29235922209)

theorem n3504 : fixed (frame ⟨⟨(53/40),(72031/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5037/10000)) 64 55=5994786086525 := f3504_eq ▸ p3504k55

private def f3505 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (15565394883) 50000000), (Rat.mk' (310005) 512), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3505_eq : frame ⟨⟨(72031/50000),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1181/2500)=f3505 := by decide +kernel

private theorem p3505k8 : fixed f3505 32 8=109623183533 :=
  step (rfl : fixed f3505 32 0=0) (by decide +kernel : part f3505 32 0 8=109623183533)

private theorem p3505k16 : fixed f3505 32 16=301431274824 :=
  step p3505k8 (by decide +kernel : part f3505 32 8 8=191808091291)

private theorem p3505k24 : fixed f3505 32 24=306818573473 :=
  step p3505k16 (by decide +kernel : part f3505 32 16 8=5387298649)

private theorem p3505k28 : fixed f3505 32 28=309655388899 :=
  step p3505k24 (by decide +kernel : part f3505 32 24 4=2836815426)

theorem n3505 : fixed (frame ⟨⟨(72031/50000),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1181/2500)) 32 28=309655388899 := f3505_eq ▸ p3505k28

private def f3506 : Frame := ⟨(Rat.mk' (249) 160), (Rat.mk' (8427) 32), (Rat.mk' (310005) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3506_eq : frame ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)=f3506 := by decide +kernel

private theorem p3506k8 : fixed f3506 16 8=9029266232 :=
  step (rfl : fixed f3506 16 0=0) (by decide +kernel : part f3506 16 0 8=9029266232)

private theorem p3506k14 : fixed f3506 16 14=14158367208 :=
  step p3506k8 (by decide +kernel : part f3506 16 8 6=5129100976)

theorem n3506 : fixed (frame ⟨⟨(53/40),(249/160)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (279/625)) 16 14=14158367208 := f3506_eq ▸ p3506k14

end Borcea.HighDrift.Light.Medium400
