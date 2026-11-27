import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1856 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (5564749034117) 80000000000), (Rat.mk' (15567500109) 160000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1995005091) 2500000000)⟩

private theorem f1856_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2211/2500)=f1856 := by decide +kernel

private theorem p1856k8 : fixed f1856 128 8=397252278466 :=
  step (rfl : fixed f1856 128 0=0) (by decide +kernel : part f1856 128 0 8=397252278466)

private theorem p1856k16 : fixed f1856 128 16=5741045468961 :=
  step p1856k8 (by decide +kernel : part f1856 128 8 8=5343793190495)

private theorem p1856k24 : fixed f1856 128 24=24638284476714 :=
  step p1856k16 (by decide +kernel : part f1856 128 16 8=18897239007753)

private theorem p1856k32 : fixed f1856 128 32=62673774534900 :=
  step p1856k24 (by decide +kernel : part f1856 128 24 8=38035490058186)

private theorem p1856k40 : fixed f1856 128 40=118608387964370 :=
  step p1856k32 (by decide +kernel : part f1856 128 32 8=55934613429470)

private theorem p1856k48 : fixed f1856 128 48=186414049151525 :=
  step p1856k40 (by decide +kernel : part f1856 128 40 8=67805661187155)

private theorem p1856k56 : fixed f1856 128 56=259546442658224 :=
  step p1856k48 (by decide +kernel : part f1856 128 48 8=73132393506699)

private theorem p1856k64 : fixed f1856 128 64=333606640347785 :=
  step p1856k56 (by decide +kernel : part f1856 128 56 8=74060197689561)

private theorem p1856k72 : fixed f1856 128 72=406474459570660 :=
  step p1856k64 (by decide +kernel : part f1856 128 64 8=72867819222875)

private theorem p1856k80 : fixed f1856 128 80=458771738863403 :=
  step p1856k72 (by decide +kernel : part f1856 128 72 8=52297279292743)

private theorem p1856k88 : fixed f1856 128 88=476604728256819 :=
  step p1856k80 (by decide +kernel : part f1856 128 80 8=17832989393416)

private theorem p1856k96 : fixed f1856 128 96=493234186881798 :=
  step p1856k88 (by decide +kernel : part f1856 128 88 8=16629458624979)

private theorem p1856k103 : fixed f1856 128 103=518002341436264 :=
  step p1856k96 (by decide +kernel : part f1856 128 96 7=24768154554466)

theorem n1856 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2211/2500)) 128 103=518002341436264 := f1856_eq ▸ p1856k103

private def f1857 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (2384892443193) 32000000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1995005091) 2500000000)⟩

private theorem f1857_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2211/2500)=f1857 := by decide +kernel

private theorem p1857k8 : fixed f1857 128 8=396342046469 :=
  step (rfl : fixed f1857 128 0=0) (by decide +kernel : part f1857 128 0 8=396342046469)

private theorem p1857k16 : fixed f1857 128 16=5685104080763 :=
  step p1857k8 (by decide +kernel : part f1857 128 8 8=5288762034294)

private theorem p1857k24 : fixed f1857 128 24=24109055523078 :=
  step p1857k16 (by decide +kernel : part f1857 128 16 8=18423951442315)

private theorem p1857k32 : fixed f1857 128 32=60401114201253 :=
  step p1857k24 (by decide +kernel : part f1857 128 24 8=36292058678175)

private theorem p1857k40 : fixed f1857 128 40=112358199209196 :=
  step p1857k32 (by decide +kernel : part f1857 128 32 8=51957085007943)

private theorem p1857k48 : fixed f1857 128 48=173452786224434 :=
  step p1857k40 (by decide +kernel : part f1857 128 40 8=61094587015238)

private theorem p1857k56 : fixed f1857 128 56=237261956914689 :=
  step p1857k48 (by decide +kernel : part f1857 128 48 8=63809170690255)

private theorem p1857k64 : fixed f1857 128 64=299843666537726 :=
  step p1857k56 (by decide +kernel : part f1857 128 56 8=62581709623037)

private theorem p1857k72 : fixed f1857 128 72=359553774686474 :=
  step p1857k64 (by decide +kernel : part f1857 128 64 8=59710108148748)

private theorem p1857k80 : fixed f1857 128 80=400480539235014 :=
  step p1857k72 (by decide +kernel : part f1857 128 72 8=40926764548540)

private theorem p1857k88 : fixed f1857 128 88=413087737778500 :=
  step p1857k80 (by decide +kernel : part f1857 128 80 8=12607198543486)

private theorem p1857k96 : fixed f1857 128 96=424449478195287 :=
  step p1857k88 (by decide +kernel : part f1857 128 88 8=11361740416787)

private theorem p1857k104 : fixed f1857 128 104=444463886687303 :=
  step p1857k96 (by decide +kernel : part f1857 128 96 8=20014408492016)

private theorem p1857k112 : fixed f1857 128 112=459258618649005 :=
  step p1857k104 (by decide +kernel : part f1857 128 104 8=14794731961702)

private theorem p1857k120 : fixed f1857 128 120=464101156615538 :=
  step p1857k112 (by decide +kernel : part f1857 128 112 8=4842537966533)

private theorem p1857k128 : fixed f1857 128 128=464935159766927 :=
  step p1857k120 (by decide +kernel : part f1857 128 120 8=834003151389)

theorem n1857 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2211/2500)) 128 128=464935159766927 := f1857_eq ▸ p1857k128

private def f1858 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (1551560844197) 20000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (127020861) 156250000)⟩

private theorem f1858_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8711/10000)=f1858 := by decide +kernel

private theorem p1858k8 : fixed f1858 128 8=395820268275 :=
  step (rfl : fixed f1858 128 0=0) (by decide +kernel : part f1858 128 0 8=395820268275)

private theorem p1858k16 : fixed f1858 128 16=5653573946979 :=
  step p1858k8 (by decide +kernel : part f1858 128 8 8=5257753678704)

private theorem p1858k24 : fixed f1858 128 24=23821617000024 :=
  step p1858k16 (by decide +kernel : part f1858 128 16 8=18168043053045)

private theorem p1858k32 : fixed f1858 128 32=59231912026306 :=
  step p1858k24 (by decide +kernel : part f1858 128 24 8=35410295026282)

private theorem p1858k40 : fixed f1858 128 40=109362564353305 :=
  step p1858k32 (by decide +kernel : part f1858 128 32 8=50130652326999)

private theorem p1858k48 : fixed f1858 128 48=167761524047049 :=
  step p1858k40 (by decide +kernel : part f1858 128 40 8=58398959693744)

private theorem p1858k56 : fixed f1858 128 56=228455783095945 :=
  step p1858k48 (by decide +kernel : part f1858 128 48 8=60694259048896)

private theorem p1858k64 : fixed f1858 128 64=288072342583879 :=
  step p1858k56 (by decide +kernel : part f1858 128 56 8=59616559487934)

private theorem p1858k72 : fixed f1858 128 72=345446855521022 :=
  step p1858k64 (by decide +kernel : part f1858 128 64 8=57374512937143)

private theorem p1858k80 : fixed f1858 128 80=382709659060752 :=
  step p1858k72 (by decide +kernel : part f1858 128 72 8=37262803539730)

private theorem p1858k88 : fixed f1858 128 88=393785435471193 :=
  step p1858k80 (by decide +kernel : part f1858 128 80 8=11075776410441)

private theorem p1858k96 : fixed f1858 128 96=404034913263860 :=
  step p1858k88 (by decide +kernel : part f1858 128 88 8=10249477792667)

private theorem p1858k104 : fixed f1858 128 104=422860467084473 :=
  step p1858k96 (by decide +kernel : part f1858 128 96 8=18825553820613)

private theorem p1858k112 : fixed f1858 128 112=437711600342695 :=
  step p1858k104 (by decide +kernel : part f1858 128 104 8=14851133258222)

private theorem p1858k120 : fixed f1858 128 120=442421474248446 :=
  step p1858k112 (by decide +kernel : part f1858 128 112 8=4709873905751)

private theorem p1858k128 : fixed f1858 128 128=443178250369911 :=
  step p1858k120 (by decide +kernel : part f1858 128 120 8=756776121465)

theorem n1858 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8711/10000)) 128 128=443178250369911 := f1858_eq ▸ p1858k128

private def f1862 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (130278405481) 1600000000), (Rat.mk' (741309529) 6250000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (732034733) 1250000000)⟩

private theorem f1862_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4541/5000)=f1862 := by decide +kernel

private theorem p1862k8 : fixed f1862 128 8=398266071254 :=
  step (rfl : fixed f1862 128 0=0) (by decide +kernel : part f1862 128 0 8=398266071254)

private theorem p1862k16 : fixed f1862 128 16=5798054242470 :=
  step p1862k8 (by decide +kernel : part f1862 128 8 8=5399788171216)

private theorem p1862k24 : fixed f1862 128 24=25111920047910 :=
  step p1862k16 (by decide +kernel : part f1862 128 16 8=19313865805440)

private theorem p1862k32 : fixed f1862 128 32=64298060753644 :=
  step p1862k24 (by decide +kernel : part f1862 128 24 8=39186140705734)

private theorem p1862k40 : fixed f1862 128 40=121468673687911 :=
  step p1862k32 (by decide +kernel : part f1862 128 32 8=57170612934267)

private theorem p1862k48 : fixed f1862 128 48=188184111567215 :=
  step p1862k40 (by decide +kernel : part f1862 128 40 8=66715437879304)

private theorem p1862k56 : fixed f1862 128 56=254304169833910 :=
  step p1862k48 (by decide +kernel : part f1862 128 48 8=66120058266695)

private theorem p1862k64 : fixed f1862 128 64=312064799888353 :=
  step p1862k56 (by decide +kernel : part f1862 128 56 8=57760630054443)

private theorem p1862k72 : fixed f1862 128 72=357412191022867 :=
  step p1862k64 (by decide +kernel : part f1862 128 64 8=45347391134514)

private theorem p1862k80 : fixed f1862 128 80=385199268984675 :=
  step p1862k72 (by decide +kernel : part f1862 128 72 8=27787077961808)

private theorem p1862k88 : fixed f1862 128 88=393000943507947 :=
  step p1862k80 (by decide +kernel : part f1862 128 80 8=7801674523272)

private theorem p1862k96 : fixed f1862 128 96=399549056220652 :=
  step p1862k88 (by decide +kernel : part f1862 128 88 8=6548112712705)

private theorem p1862k104 : fixed f1862 128 104=403614743159273 :=
  step p1862k96 (by decide +kernel : part f1862 128 96 8=4065686938621)

private theorem p1862k112 : fixed f1862 128 112=404733984346227 :=
  step p1862k104 (by decide +kernel : part f1862 128 104 8=1119241186954)

private theorem p1862k120 : fixed f1862 128 120=404919081292778 :=
  step p1862k112 (by decide +kernel : part f1862 128 112 8=185096946551)

private theorem p1862k128 : fixed f1862 128 128=404934365086827 :=
  step p1862k120 (by decide +kernel : part f1862 128 120 8=15283794049)

theorem n1862 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4541/5000)) 128 128=404934365086827 := f1862_eq ▸ p1862k128

private def f1863 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (130278405481) 1600000000), (Rat.mk' (741309529) 6250000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1863_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8999/10000)=f1863 := by decide +kernel

private theorem p1863k8 : fixed f1863 64 8=360957044791 :=
  step (rfl : fixed f1863 64 0=0) (by decide +kernel : part f1863 64 0 8=360957044791)

private theorem p1863k16 : fixed f1863 64 16=3882628147778 :=
  step p1863k8 (by decide +kernel : part f1863 64 8 8=3521671102987)

private theorem p1863k24 : fixed f1863 64 24=11121354619389 :=
  step p1863k16 (by decide +kernel : part f1863 64 16 8=7238726471611)

private theorem p1863k32 : fixed f1863 64 32=18527621037151 :=
  step p1863k24 (by decide +kernel : part f1863 64 24 8=7406266417762)

private theorem p1863k40 : fixed f1863 64 40=23450707424056 :=
  step p1863k32 (by decide +kernel : part f1863 64 32 8=4923086386905)

private theorem p1863k48 : fixed f1863 64 48=24586880705376 :=
  step p1863k40 (by decide +kernel : part f1863 64 40 8=1136173281320)

private theorem p1863k56 : fixed f1863 64 56=25267707807630 :=
  step p1863k48 (by decide +kernel : part f1863 64 48 8=680827102254)

private theorem p1863k64 : fixed f1863 64 64=25308115504228 :=
  step p1863k56 (by decide +kernel : part f1863 64 56 8=40407696598)

theorem n1863 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8999/10000)) 64 64=25308115504228 := f1863_eq ▸ p1863k64

private def f1864 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (36324166921) 400000000), (Rat.mk' (51380224) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1864_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4439/5000)=f1864 := by decide +kernel

private theorem p1864k8 : fixed f1864 64 8=362128534239 :=
  step (rfl : fixed f1864 64 0=0) (by decide +kernel : part f1864 64 0 8=362128534239)

private theorem p1864k16 : fixed f1864 64 16=3941483152708 :=
  step p1864k8 (by decide +kernel : part f1864 64 8 8=3579354618469)

private theorem p1864k24 : fixed f1864 64 24=11387226237909 :=
  step p1864k16 (by decide +kernel : part f1864 64 16 8=7445743085201)

private theorem p1864k32 : fixed f1864 64 32=19060306383991 :=
  step p1864k24 (by decide +kernel : part f1864 64 24 8=7673080146082)

private theorem p1864k40 : fixed f1864 64 40=23506175063998 :=
  step p1864k32 (by decide +kernel : part f1864 64 32 8=4445868680007)

private theorem p1864k48 : fixed f1864 64 48=24168427765784 :=
  step p1864k40 (by decide +kernel : part f1864 64 40 8=662252701786)

private theorem p1864k56 : fixed f1864 64 56=24657265960726 :=
  step p1864k48 (by decide +kernel : part f1864 64 48 8=488838194942)

private theorem p1864k64 : fixed f1864 64 64=24678056849784 :=
  step p1864k56 (by decide +kernel : part f1864 64 56 8=20790889058)

theorem n1864 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4439/5000)) 64 64=24678056849784 := f1864_eq ▸ p1864k64

private def f1865 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (130278405481) 1600000000), (Rat.mk' (51380224) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (127020861) 156250000)⟩

private theorem f1865_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8711/10000)=f1865 := by decide +kernel

private theorem p1865k8 : fixed f1865 128 8=395116829867 :=
  step (rfl : fixed f1865 128 0=0) (by decide +kernel : part f1865 128 0 8=395116829867)

private theorem p1865k16 : fixed f1865 128 16=5611015562986 :=
  step p1865k8 (by decide +kernel : part f1865 128 8 8=5215898733119)

private theorem p1865k24 : fixed f1865 128 24=23426937173332 :=
  step p1865k16 (by decide +kernel : part f1865 128 16 8=17815921610346)

private theorem p1865k32 : fixed f1865 128 32=57580644138440 :=
  step p1865k24 (by decide +kernel : part f1865 128 24 8=34153706965108)

private theorem p1865k40 : fixed f1865 128 40=104948939906010 :=
  step p1865k32 (by decide +kernel : part f1865 128 32 8=47368295767570)

private theorem p1865k48 : fixed f1865 128 48=158866271154201 :=
  step p1865k40 (by decide +kernel : part f1865 128 40 8=53917331248191)

private theorem p1865k56 : fixed f1865 128 56=213561091135296 :=
  step p1865k48 (by decide +kernel : part f1865 128 48 8=54694819981095)

private theorem p1865k64 : fixed f1865 128 64=266018225629590 :=
  step p1865k56 (by decide +kernel : part f1865 128 56 8=52457134494294)

private theorem p1865k72 : fixed f1865 128 72=315376158619737 :=
  step p1865k64 (by decide +kernel : part f1865 128 64 8=49357932990147)

private theorem p1865k80 : fixed f1865 128 80=346294903523670 :=
  step p1865k72 (by decide +kernel : part f1865 128 72 8=30918744903933)

private theorem p1865k88 : fixed f1865 128 88=354795204241672 :=
  step p1865k80 (by decide +kernel : part f1865 128 80 8=8500300718002)

private theorem p1865k96 : fixed f1865 128 96=362469779847820 :=
  step p1865k88 (by decide +kernel : part f1865 128 88 8=7674575606148)

private theorem p1865k104 : fixed f1865 128 104=376764774432559 :=
  step p1865k96 (by decide +kernel : part f1865 128 96 8=14294994584739)

private theorem p1865k112 : fixed f1865 128 112=387763997427820 :=
  step p1865k104 (by decide +kernel : part f1865 128 104 8=10999222995261)

private theorem p1865k120 : fixed f1865 128 120=391019364413219 :=
  step p1865k112 (by decide +kernel : part f1865 128 112 8=3255366985399)

private theorem p1865k128 : fixed f1865 128 128=391492914296297 :=
  step p1865k120 (by decide +kernel : part f1865 128 120 8=473549883078)

theorem n1865 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8711/10000)) 128 128=391492914296297 := f1865_eq ▸ p1865k128

private def f1868 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (5564749034117) 80000000000), (Rat.mk' (9633792) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1868_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)=f1868 := by decide +kernel

private theorem p1868k8 : fixed f1868 16 8=60364855833 :=
  step (rfl : fixed f1868 16 0=0) (by decide +kernel : part f1868 16 0 8=60364855833)

private theorem p1868k13 : fixed f1868 16 13=80039142935 :=
  step p1868k8 (by decide +kernel : part f1868 16 8 5=19674287102)

theorem n1868 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)) 16 13=80039142935 := f1868_eq ▸ p1868k13

private def f1871 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (5564749034117) 80000000000), (Rat.mk' (15567500109) 160000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1871_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)=f1871 := by decide +kernel

private theorem p1871k8 : fixed f1871 128 8=394534275487 :=
  step (rfl : fixed f1871 128 0=0) (by decide +kernel : part f1871 128 0 8=394534275487)

private theorem p1871k16 : fixed f1871 128 16=5580473398267 :=
  step p1871k8 (by decide +kernel : part f1871 128 8 8=5185939122780)

private theorem p1871k24 : fixed f1871 128 24=23218399218008 :=
  step p1871k16 (by decide +kernel : part f1871 128 16 8=17637925819741)

private theorem p1871k32 : fixed f1871 128 32=57117835355626 :=
  step p1871k24 (by decide +kernel : part f1871 128 24 8=33899436137618)

private theorem p1871k40 : fixed f1871 128 40=105089079079184 :=
  step p1871k32 (by decide +kernel : part f1871 128 32 8=47971243723558)

private theorem p1871k48 : fixed f1871 128 48=162561580539929 :=
  step p1871k40 (by decide +kernel : part f1871 128 40 8=57472501460745)

private theorem p1871k56 : fixed f1871 128 56=226852194402187 :=
  step p1871k48 (by decide +kernel : part f1871 128 48 8=64290613862258)

private theorem p1871k64 : fixed f1871 128 64=299246709662256 :=
  step p1871k56 (by decide +kernel : part f1871 128 56 8=72394515260069)

private theorem p1871k72 : fixed f1871 128 72=384468093413242 :=
  step p1871k64 (by decide +kernel : part f1871 128 64 8=85221383750986)

private theorem p1871k80 : fixed f1871 128 80=437460112694120 :=
  step p1871k72 (by decide +kernel : part f1871 128 72 8=52992019280878)

private theorem p1871k88 : fixed f1871 128 88=455293102087536 :=
  step p1871k80 (by decide +kernel : part f1871 128 80 8=17832989393416)

private theorem p1871k96 : fixed f1871 128 96=471922560712515 :=
  step p1871k88 (by decide +kernel : part f1871 128 88 8=16629458624979)

private theorem p1871k102 : fixed f1871 128 102=492340305307186 :=
  step p1871k96 (by decide +kernel : part f1871 128 96 6=20417744594671)

theorem n1871 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)) 128 102=492340305307186 := f1871_eq ▸ p1871k102

private def f1872 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (1551560844197) 20000000000), (Rat.mk' (8429568) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1872_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1872 := by decide +kernel

private theorem p1872k8 : fixed f1872 64 8=348075754032 :=
  step (rfl : fixed f1872 64 0=0) (by decide +kernel : part f1872 64 0 8=348075754032)

private theorem p1872k16 : fixed f1872 64 16=3448661548178 :=
  step p1872k8 (by decide +kernel : part f1872 64 8 8=3100585794146)

private theorem p1872k24 : fixed f1872 64 24=9514376794640 :=
  step p1872k16 (by decide +kernel : part f1872 64 16 8=6065715246462)

private theorem p1872k32 : fixed f1872 64 32=17320156999927 :=
  step p1872k24 (by decide +kernel : part f1872 64 24 8=7805780205287)

private theorem p1872k40 : fixed f1872 64 40=24802926884842 :=
  step p1872k32 (by decide +kernel : part f1872 64 32 8=7482769884915)

private theorem p1872k48 : fixed f1872 64 48=26460014762750 :=
  step p1872k40 (by decide +kernel : part f1872 64 40 8=1657087877908)

private theorem p1872k52 : fixed f1872 64 52=28035021129489 :=
  step p1872k48 (by decide +kernel : part f1872 64 48 4=1575006366739)

theorem n1872 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 52=28035021129489 := f1872_eq ▸ p1872k52

private def f1873 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (130278405481) 1600000000), (Rat.mk' (9633792) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1873_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1873 := by decide +kernel

private theorem p1873k8 : fixed f1873 64 8=345197314463 :=
  step (rfl : fixed f1873 64 0=0) (by decide +kernel : part f1873 64 0 8=345197314463)

private theorem p1873k16 : fixed f1873 64 16=3341758921185 :=
  step p1873k8 (by decide +kernel : part f1873 64 8 8=2996561606722)

private theorem p1873k24 : fixed f1873 64 24=8970264409905 :=
  step p1873k16 (by decide +kernel : part f1873 64 16 8=5628505488720)

private theorem p1873k32 : fixed f1873 64 32=15927107425259 :=
  step p1873k24 (by decide +kernel : part f1873 64 24 8=6956843015354)

private theorem p1873k40 : fixed f1873 64 40=22359088445519 :=
  step p1873k32 (by decide +kernel : part f1873 64 32 8=6431981020260)

private theorem p1873k48 : fixed f1873 64 48=23627933729537 :=
  step p1873k40 (by decide +kernel : part f1873 64 40 8=1268845284018)

private theorem p1873k52 : fixed f1873 64 52=24841150794698 :=
  step p1873k48 (by decide +kernel : part f1873 64 48 4=1213217065161)

theorem n1873 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 52=24841150794698 := f1873_eq ▸ p1873k52

private def f1877 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (2384892443193) 32000000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (0) 1), (Rat.mk' (2349013659) 2500000000)⟩

private theorem f1877_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8701/10000)=f1877 := by decide +kernel

private theorem p1877k8 : fixed f1877 128 8=393424427632 :=
  step (rfl : fixed f1877 128 0=0) (by decide +kernel : part f1877 128 0 8=393424427632)

private theorem p1877k16 : fixed f1877 128 16=5512057831931 :=
  step p1877k8 (by decide +kernel : part f1877 128 8 8=5118633404299)

private theorem p1877k24 : fixed f1877 128 24=22561534797016 :=
  step p1877k16 (by decide +kernel : part f1877 128 16 8=17049476965085)

private theorem p1877k32 : fixed f1877 128 32=54237269445561 :=
  step p1877k24 (by decide +kernel : part f1877 128 24 8=31675734648545)

private theorem p1877k40 : fixed f1877 128 40=96876963453909 :=
  step p1877k32 (by decide +kernel : part f1877 128 32 8=42639694008348)

private theorem p1877k48 : fixed f1877 128 48=144532482907198 :=
  step p1877k40 (by decide +kernel : part f1877 128 40 8=47655519453289)

private theorem p1877k56 : fixed f1877 128 56=193125856901340 :=
  step p1877k48 (by decide +kernel : part f1877 128 48 8=48593373994142)

private theorem p1877k64 : fixed f1877 128 64=241706671084861 :=
  step p1877k56 (by decide +kernel : part f1877 128 56 8=48580814183521)

private theorem p1877k72 : fixed f1877 128 72=291744535250599 :=
  step p1877k64 (by decide +kernel : part f1877 128 64 8=50037864165738)

private theorem p1877k80 : fixed f1877 128 80=331538850589774 :=
  step p1877k72 (by decide +kernel : part f1877 128 72 8=39794315339175)

private theorem p1877k88 : fixed f1877 128 88=344146049133260 :=
  step p1877k80 (by decide +kernel : part f1877 128 80 8=12607198543486)

private theorem p1877k96 : fixed f1877 128 96=355507789550047 :=
  step p1877k88 (by decide +kernel : part f1877 128 88 8=11361740416787)

private theorem p1877k104 : fixed f1877 128 104=376894621358793 :=
  step p1877k96 (by decide +kernel : part f1877 128 96 8=21386831808746)

private theorem p1877k112 : fixed f1877 128 112=418684378891742 :=
  step p1877k104 (by decide +kernel : part f1877 128 104 8=41789757532949)

private theorem p1877k120 : fixed f1877 128 120=440960304685749 :=
  step p1877k112 (by decide +kernel : part f1877 128 112 8=22275925794007)

private theorem p1877k127 : fixed f1877 128 127=446356039572172 :=
  step p1877k120 (by decide +kernel : part f1877 128 120 7=5395734886423)

theorem n1877 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8701/10000)) 128 127=446356039572172 := f1877_eq ▸ p1877k127

private def f1878 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (664954647513) 8000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (0) 1), (Rat.mk' (149560389) 156250000)⟩

private theorem f1878_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (107/125)=f1878 := by decide +kernel

private theorem p1878k8 : fixed f1878 64 8=343807660299 :=
  step (rfl : fixed f1878 64 0=0) (by decide +kernel : part f1878 64 0 8=343807660299)

private theorem p1878k16 : fixed f1878 64 16=3276073004626 :=
  step p1878k8 (by decide +kernel : part f1878 64 8 8=2932265344327)

private theorem p1878k24 : fixed f1878 64 24=8427115821117 :=
  step p1878k16 (by decide +kernel : part f1878 64 16 8=5151042816491)

private theorem p1878k32 : fixed f1878 64 32=13811416703665 :=
  step p1878k24 (by decide +kernel : part f1878 64 24 8=5384300882548)

private theorem p1878k40 : fixed f1878 64 40=18643218201255 :=
  step p1878k32 (by decide +kernel : part f1878 64 32 8=4831801497590)

private theorem p1878k48 : fixed f1878 64 48=19771315436237 :=
  step p1878k40 (by decide +kernel : part f1878 64 40 8=1128097234982)

private theorem p1878k56 : fixed f1878 64 56=23294993306838 :=
  step p1878k48 (by decide +kernel : part f1878 64 48 8=3523677870601)

private theorem p1878k64 : fixed f1878 64 64=24860151944628 :=
  step p1878k56 (by decide +kernel : part f1878 64 56 8=1565158637790)

theorem n1878 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (107/125)) 64 64=24860151944628 := f1878_eq ▸ p1878k64

private def f1879 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (55833602349) 640000000), (Rat.mk' (51380224) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (0) 1), (Rat.mk' (149560389) 156250000)⟩

private theorem f1879_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (107/125)=f1879 := by decide +kernel

private theorem p1879k8 : fixed f1879 64 8=340761135249 :=
  step (rfl : fixed f1879 64 0=0) (by decide +kernel : part f1879 64 0 8=340761135249)

private theorem p1879k16 : fixed f1879 64 16=3167447754572 :=
  step p1879k8 (by decide +kernel : part f1879 64 8 8=2826686619323)

private theorem p1879k24 : fixed f1879 64 24=7911933678773 :=
  step p1879k16 (by decide +kernel : part f1879 64 16 8=4744485924201)

private theorem p1879k32 : fixed f1879 64 32=12627513054387 :=
  step p1879k24 (by decide +kernel : part f1879 64 24 8=4715579375614)

private theorem p1879k40 : fixed f1879 64 40=16681605326552 :=
  step p1879k32 (by decide +kernel : part f1879 64 32 8=4054092272165)

private theorem p1879k48 : fixed f1879 64 48=17529499912331 :=
  step p1879k40 (by decide +kernel : part f1879 64 40 8=847894585779)

private theorem p1879k56 : fixed f1879 64 56=20238754334857 :=
  step p1879k48 (by decide +kernel : part f1879 64 48 8=2709254422526)

private theorem p1879k64 : fixed f1879 64 64=21382247560422 :=
  step p1879k56 (by decide +kernel : part f1879 64 56 8=1143493225565)

theorem n1879 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (107/125)) 64 64=21382247560422 := f1879_eq ▸ p1879k64

private def f1881 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (2384892443193) 32000000000), (Rat.mk' (51380224) 390625), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1881_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)=f1881 := by decide +kernel

private theorem p1881k8 : fixed f1881 32 8=198582422015 :=
  step (rfl : fixed f1881 32 0=0) (by decide +kernel : part f1881 32 0 8=198582422015)

private theorem p1881k16 : fixed f1881 32 16=529394360831 :=
  step p1881k8 (by decide +kernel : part f1881 32 8 8=330811938816)

private theorem p1881k24 : fixed f1881 32 24=562534634880 :=
  step p1881k16 (by decide +kernel : part f1881 32 16 8=33140274049)

private theorem p1881k30 : fixed f1881 32 30=1222120326940 :=
  step p1881k24 (by decide +kernel : part f1881 32 24 6=659585692060)

theorem n1881 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)) 32 30=1222120326940 := f1881_eq ▸ p1881k30

private def f1885 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (2384892443193) 32000000000), (Rat.mk' (160864167793) 1600000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1885_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)=f1885 := by decide +kernel

private theorem p1885k8 : fixed f1885 64 8=340152186885 :=
  step (rfl : fixed f1885 64 0=0) (by decide +kernel : part f1885 64 0 8=340152186885)

private theorem p1885k16 : fixed f1885 64 16=3136260840491 :=
  step p1885k8 (by decide +kernel : part f1885 64 8 8=2796108653606)

private theorem p1885k24 : fixed f1885 64 24=7769911064666 :=
  step p1885k16 (by decide +kernel : part f1885 64 16 8=4633650224175)

private theorem p1885k32 : fixed f1885 64 32=12559619653521 :=
  step p1885k24 (by decide +kernel : part f1885 64 24 8=4789708588855)

private theorem p1885k40 : fixed f1885 64 40=18271375062049 :=
  step p1885k32 (by decide +kernel : part f1885 64 32 8=5711755408528)

private theorem p1885k48 : fixed f1885 64 48=20118264389619 :=
  step p1885k40 (by decide +kernel : part f1885 64 40 8=1846889327570)

private theorem p1885k56 : fixed f1885 64 56=27157427981775 :=
  step p1885k48 (by decide +kernel : part f1885 64 48 8=7039163592156)

theorem n1885 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)) 64 56=27157427981775 := f1885_eq ▸ p1885k56

private def f1886 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (24643888579661) 320000000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1886_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)=f1886 := by decide +kernel

private theorem p1886k8 : fixed f1886 128 8=389874718970 :=
  step (rfl : fixed f1886 128 0=0) (by decide +kernel : part f1886 128 0 8=389874718970)

private theorem p1886k16 : fixed f1886 128 16=5304600580358 :=
  step p1886k8 (by decide +kernel : part f1886 128 8 8=4914725861388)

private theorem p1886k24 : fixed f1886 128 24=20759048838400 :=
  step p1886k16 (by decide +kernel : part f1886 128 16 8=15454448258042)

private theorem p1886k32 : fixed f1886 128 32=47287853656057 :=
  step p1886k24 (by decide +kernel : part f1886 128 24 8=26528804817657)

private theorem p1886k40 : fixed f1886 128 40=79894010592265 :=
  step p1886k32 (by decide +kernel : part f1886 128 32 8=32606156936208)

private theorem p1886k48 : fixed f1886 128 48=113275633608101 :=
  step p1886k40 (by decide +kernel : part f1886 128 40 8=33381623015836)

private theorem p1886k56 : fixed f1886 128 56=145337854215742 :=
  step p1886k48 (by decide +kernel : part f1886 128 48 8=32062220607641)

private theorem p1886k64 : fixed f1886 128 64=177714506901323 :=
  step p1886k56 (by decide +kernel : part f1886 128 56 8=32376652685581)

private theorem p1886k72 : fixed f1886 128 72=215076694933925 :=
  step p1886k64 (by decide +kernel : part f1886 128 64 8=37362188032602)

private theorem p1886k80 : fixed f1886 128 80=249117429337929 :=
  step p1886k72 (by decide +kernel : part f1886 128 72 8=34040734404004)

private theorem p1886k88 : fixed f1886 128 88=259721006937318 :=
  step p1886k80 (by decide +kernel : part f1886 128 80 8=10603577599389)

private theorem p1886k96 : fixed f1886 128 96=269112907169874 :=
  step p1886k88 (by decide +kernel : part f1886 128 88 8=9391900232556)

private theorem p1886k104 : fixed f1886 128 104=286979779831549 :=
  step p1886k96 (by decide +kernel : part f1886 128 96 8=17866872661675)

private theorem p1886k112 : fixed f1886 128 112=344900318740250 :=
  step p1886k104 (by decide +kernel : part f1886 128 104 8=57920538908701)

private theorem p1886k120 : fixed f1886 128 120=434233526397766 :=
  step p1886k112 (by decide +kernel : part f1886 128 112 8=89333207657516)

private theorem p1886k124 : fixed f1886 128 124=454173497826897 :=
  step p1886k120 (by decide +kernel : part f1886 128 120 4=19939971429131)

theorem n1886 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)) 128 124=454173497826897 := f1886_eq ▸ p1886k124

private def f1887 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (664954647513) 8000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1887_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1887 := by decide +kernel

private theorem p1887k8 : fixed f1887 128 8=388340178324 :=
  step (rfl : fixed f1887 128 0=0) (by decide +kernel : part f1887 128 0 8=388340178324)

private theorem p1887k16 : fixed f1887 128 16=5216955080919 :=
  step p1887k8 (by decide +kernel : part f1887 128 8 8=4828614902595)

private theorem p1887k24 : fixed f1887 128 24=20021344145884 :=
  step p1887k16 (by decide +kernel : part f1887 128 16 8=14804389064965)

private theorem p1887k32 : fixed f1887 128 32=44545080950743 :=
  step p1887k24 (by decide +kernel : part f1887 128 24 8=24523736804859)

private theorem p1887k40 : fixed f1887 128 40=73420524185357 :=
  step p1887k32 (by decide +kernel : part f1887 128 32 8=28875443234614)

private theorem p1887k48 : fixed f1887 128 48=101654457291304 :=
  step p1887k40 (by decide +kernel : part f1887 128 40 8=28233933105947)

private theorem p1887k56 : fixed f1887 128 56=127617434402517 :=
  step p1887k48 (by decide +kernel : part f1887 128 48 8=25962977111213)

private theorem p1887k64 : fixed f1887 128 64=152953747510113 :=
  step p1887k56 (by decide +kernel : part f1887 128 56 8=25336313107596)

private theorem p1887k72 : fixed f1887 128 72=182795110109552 :=
  step p1887k64 (by decide +kernel : part f1887 128 64 8=29841362599439)

private theorem p1887k80 : fixed f1887 128 80=209875027107024 :=
  step p1887k72 (by decide +kernel : part f1887 128 72 8=27079916997472)

private theorem p1887k88 : fixed f1887 128 88=217440389113809 :=
  step p1887k80 (by decide +kernel : part f1887 128 80 8=7565362006785)

private theorem p1887k96 : fixed f1887 128 96=224196249099845 :=
  step p1887k88 (by decide +kernel : part f1887 128 88 8=6755859986036)

private theorem p1887k104 : fixed f1887 128 104=237383734763078 :=
  step p1887k96 (by decide +kernel : part f1887 128 96 8=13187485663233)

private theorem p1887k112 : fixed f1887 128 112=282831779128222 :=
  step p1887k104 (by decide +kernel : part f1887 128 104 8=45448044365144)

private theorem p1887k120 : fixed f1887 128 120=361793000301664 :=
  step p1887k112 (by decide +kernel : part f1887 128 112 8=78961221173442)

private theorem p1887k125 : fixed f1887 128 125=379505945388160 :=
  step p1887k120 (by decide +kernel : part f1887 128 120 5=17712945086496)

theorem n1887 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)) 128 125=379505945388160 := f1887_eq ▸ p1887k125

private def f1888 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (55833602349) 640000000), (Rat.mk' (51380224) 390625), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1888_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1888 := by decide +kernel

private theorem p1888k8 : fixed f1888 64 8=329461376419 :=
  step (rfl : fixed f1888 64 0=0) (by decide +kernel : part f1888 64 0 8=329461376419)

private theorem p1888k16 : fixed f1888 64 16=2781065842228 :=
  step p1888k8 (by decide +kernel : part f1888 64 8 8=2451604465809)

private theorem p1888k24 : fixed f1888 64 24=6230783770627 :=
  step p1888k16 (by decide +kernel : part f1888 64 16 8=3449717928399)

private theorem p1888k32 : fixed f1888 64 32=9227926115065 :=
  step p1888k24 (by decide +kernel : part f1888 64 24 8=2997142344438)

private theorem p1888k40 : fixed f1888 64 40=12546949237854 :=
  step p1888k32 (by decide +kernel : part f1888 64 32 8=3319023122789)

private theorem p1888k48 : fixed f1888 64 48=13394843823633 :=
  step p1888k40 (by decide +kernel : part f1888 64 40 8=847894585779)

private theorem p1888k56 : fixed f1888 64 56=17120013148166 :=
  step p1888k48 (by decide +kernel : part f1888 64 48 8=3725169324533)

private theorem p1888k61 : fixed f1888 64 61=23255052596728 :=
  step p1888k56 (by decide +kernel : part f1888 64 56 5=6135039448562)

theorem n1888 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 61=23255052596728 := f1888_eq ▸ p1888k61

private def f1904 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (840146944) 9765625), (Rat.mk' (6349235823) 50000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (759429043) 1250000000)⟩

private theorem f1904_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8847/10000)=f1904 := by decide +kernel

private theorem p1904k8 : fixed f1904 128 8=397673602309 :=
  step (rfl : fixed f1904 128 0=0) (by decide +kernel : part f1904 128 0 8=397673602309)

private theorem p1904k16 : fixed f1904 128 16=5761383967931 :=
  step p1904k8 (by decide +kernel : part f1904 128 8 8=5363710365622)

private theorem p1904k24 : fixed f1904 128 24=24771078517188 :=
  step p1904k16 (by decide +kernel : part f1904 128 16 8=19009694549257)

private theorem p1904k32 : fixed f1904 128 32=62879590535104 :=
  step p1904k24 (by decide +kernel : part f1904 128 24 8=38108512017916)

private theorem p1904k40 : fixed f1904 128 40=117797023756193 :=
  step p1904k32 (by decide +kernel : part f1904 128 32 8=54917433221089)

private theorem p1904k48 : fixed f1904 128 48=181274937700739 :=
  step p1904k40 (by decide +kernel : part f1904 128 40 8=63477913944546)

private theorem p1904k56 : fixed f1904 128 56=243971693233705 :=
  step p1904k48 (by decide +kernel : part f1904 128 48 8=62696755532966)

private theorem p1904k64 : fixed f1904 128 64=299041370956794 :=
  step p1904k56 (by decide +kernel : part f1904 128 56 8=55069677723089)

private theorem p1904k72 : fixed f1904 128 72=342952085871197 :=
  step p1904k64 (by decide +kernel : part f1904 128 64 8=43910714914403)

private theorem p1904k80 : fixed f1904 128 80=368347955062248 :=
  step p1904k72 (by decide +kernel : part f1904 128 72 8=25395869191051)

private theorem p1904k88 : fixed f1904 128 88=375113931753350 :=
  step p1904k80 (by decide +kernel : part f1904 128 80 8=6765976691102)

private theorem p1904k96 : fixed f1904 128 96=381321332707125 :=
  step p1904k88 (by decide +kernel : part f1904 128 88 8=6207400953775)

private theorem p1904k104 : fixed f1904 128 104=385692331415394 :=
  step p1904k96 (by decide +kernel : part f1904 128 96 8=4370998708269)

private theorem p1904k112 : fixed f1904 128 112=386902362872354 :=
  step p1904k104 (by decide +kernel : part f1904 128 104 8=1210031456960)

private theorem p1904k120 : fixed f1904 128 120=387097720587756 :=
  step p1904k112 (by decide +kernel : part f1904 128 112 8=195357715402)

private theorem p1904k128 : fixed f1904 128 128=387112577753030 :=
  step p1904k120 (by decide +kernel : part f1904 128 120 8=14857165274)

theorem n1904 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8847/10000)) 128 128=387112577753030 := f1904_eq ▸ p1904k128

end Borcea.HighDrift.Light.Remaining299
