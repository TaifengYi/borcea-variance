import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2200 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1571947392226419) 15258789062500), (Rat.mk' (9567382969) 50000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2200_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)=f2200 := by decide +kernel

private theorem p2200k8 : fixed f2200 128 8=387708499363 :=
  step (rfl : fixed f2200 128 0=0) (by decide +kernel : part f2200 128 0 8=387708499363)

private theorem p2200k16 : fixed f2200 128 16=5181526553596 :=
  step p2200k8 (by decide +kernel : part f2200 128 8 8=4793818054233)

private theorem p2200k24 : fixed f2200 128 24=19771256472587 :=
  step p2200k16 (by decide +kernel : part f2200 128 16 8=14589729918991)

private theorem p2200k32 : fixed f2200 128 32=43881164308088 :=
  step p2200k24 (by decide +kernel : part f2200 128 24 8=24109907835501)

private theorem p2200k40 : fixed f2200 128 40=72655135208597 :=
  step p2200k32 (by decide +kernel : part f2200 128 32 8=28773970900509)

private theorem p2200k48 : fixed f2200 128 48=102072676505702 :=
  step p2200k40 (by decide +kernel : part f2200 128 40 8=29417541297105)

private theorem p2200k56 : fixed f2200 128 56=131836821491663 :=
  step p2200k48 (by decide +kernel : part f2200 128 48 8=29764144985961)

private theorem p2200k64 : fixed f2200 128 64=166328670433164 :=
  step p2200k56 (by decide +kernel : part f2200 128 56 8=34491848941501)

private theorem p2200k72 : fixed f2200 128 72=213350538844726 :=
  step p2200k64 (by decide +kernel : part f2200 128 64 8=47021868411562)

private theorem p2200k80 : fixed f2200 128 80=235885279323760 :=
  step p2200k72 (by decide +kernel : part f2200 128 72 8=22534740479034)

private theorem p2200k88 : fixed f2200 128 88=243923897423312 :=
  step p2200k80 (by decide +kernel : part f2200 128 80 8=8038618099552)

private theorem p2200k96 : fixed f2200 128 96=254553276279794 :=
  step p2200k88 (by decide +kernel : part f2200 128 88 8=10629378856482)

private theorem p2200k99 : fixed f2200 128 99=260774121978519 :=
  step p2200k96 (by decide +kernel : part f2200 128 96 3=6220845698725)

theorem n2200 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)) 128 99=260774121978519 := f2200_eq ▸ p2200k99

private def f2212 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (5298837452167793651) 40000000000000000), (Rat.mk' (18780504463) 100000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (964933763) 1250000000)⟩

private theorem f2212_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1361/2000)=f2212 := by decide +kernel

private theorem p2212k8 : fixed f2212 64 8=343829851666 :=
  step (rfl : fixed f2212 64 0=0) (by decide +kernel : part f2212 64 0 8=343829851666)

private theorem p2212k16 : fixed f2212 64 16=3274183696040 :=
  step p2212k8 (by decide +kernel : part f2212 64 8 8=2930353844374)

private theorem p2212k24 : fixed f2212 64 24=8473391566795 :=
  step p2212k16 (by decide +kernel : part f2212 64 16 8=5199207870755)

private theorem p2212k32 : fixed f2212 64 32=13874514861059 :=
  step p2212k24 (by decide +kernel : part f2212 64 24 8=5401123294264)

private theorem p2212k40 : fixed f2212 64 40=16371748265845 :=
  step p2212k32 (by decide +kernel : part f2212 64 32 8=2497233404786)

private theorem p2212k48 : fixed f2212 64 48=16744551441102 :=
  step p2212k40 (by decide +kernel : part f2212 64 40 8=372803175257)

private theorem p2212k51 : fixed f2212 64 51=17080849291329 :=
  step p2212k48 (by decide +kernel : part f2212 64 48 3=336297850227)

theorem n2212 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1361/2000)) 64 51=17080849291329 := f2212_eq ▸ p2212k51

private def f2213 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (5113604804747195939) 40000000000000000), (Rat.mk' (18780504463) 100000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1730549) 2000000)⟩

private theorem f2213_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1337/2000)=f2213 := by decide +kernel

private theorem p2213k8 : fixed f2213 64 8=337950268014 :=
  step (rfl : fixed f2213 64 0=0) (by decide +kernel : part f2213 64 0 8=337950268014)

private theorem p2213k16 : fixed f2213 64 16=3092303382189 :=
  step p2213k8 (by decide +kernel : part f2213 64 8 8=2754353114175)

private theorem p2213k24 : fixed f2213 64 24=7803887906270 :=
  step p2213k16 (by decide +kernel : part f2213 64 16 8=4711584524081)

private theorem p2213k32 : fixed f2213 64 32=12990180642273 :=
  step p2213k24 (by decide +kernel : part f2213 64 24 8=5186292736003)

private theorem p2213k40 : fixed f2213 64 40=15829066590754 :=
  step p2213k32 (by decide +kernel : part f2213 64 32 8=2838885948481)

private theorem p2213k48 : fixed f2213 64 48=16310200515076 :=
  step p2213k40 (by decide +kernel : part f2213 64 40 8=481133924322)

private theorem p2213k51 : fixed f2213 64 51=16740442757051 :=
  step p2213k48 (by decide +kernel : part f2213 64 48 3=430242241975)

theorem n2213 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1337/2000)) 64 51=16740442757051 := f2213_eq ▸ p2213k51

private def f2214 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (119716500445586527) 800000000000000), (Rat.mk' (2682929209) 12500000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1730549) 2000000)⟩

private theorem f2214_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1337/2000)=f2214 := by decide +kernel

private theorem p2214k8 : fixed f2214 64 8=336225572697 :=
  step (rfl : fixed f2214 64 0=0) (by decide +kernel : part f2214 64 0 8=336225572697)

private theorem p2214k16 : fixed f2214 64 16=3033173608453 :=
  step p2214k8 (by decide +kernel : part f2214 64 8 8=2696948035756)

private theorem p2214k24 : fixed f2214 64 24=7488007148642 :=
  step p2214k16 (by decide +kernel : part f2214 64 16 8=4454833540189)

private theorem p2214k32 : fixed f2214 64 32=12150271296367 :=
  step p2214k24 (by decide +kernel : part f2214 64 24 8=4662264147725)

private theorem p2214k40 : fixed f2214 64 40=13687845287013 :=
  step p2214k32 (by decide +kernel : part f2214 64 32 8=1537573990646)

private theorem p2214k48 : fixed f2214 64 48=13832688041177 :=
  step p2214k40 (by decide +kernel : part f2214 64 40 8=144842754164)

private theorem p2214k51 : fixed f2214 64 51=13967650500046 :=
  step p2214k48 (by decide +kernel : part f2214 64 48 3=134962458869)

theorem n2214 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1337/2000)) 64 51=13967650500046 := f2214_eq ▸ p2214k51

private def f2216 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (119860355338454304899) 1000000000000000000), (Rat.mk' (2682929209) 12500000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2216_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (6473/10000)=f2216 := by decide +kernel

private theorem p2216k8 : fixed f2216 32 8=186333574838 :=
  step (rfl : fixed f2216 32 0=0) (by decide +kernel : part f2216 32 0 8=186333574838)

private theorem p2216k16 : fixed f2216 32 16=472730471851 :=
  step p2216k8 (by decide +kernel : part f2216 32 8 8=286396897013)

private theorem p2216k24 : fixed f2216 32 24=613449041269 :=
  step p2216k16 (by decide +kernel : part f2216 32 16 8=140718569418)

private theorem p2216k26 : fixed f2216 32 26=727510683255 :=
  step p2216k24 (by decide +kernel : part f2216 32 24 2=114061641986)

theorem n2216 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (6473/10000)) 32 26=727510683255 := f2216_eq ▸ p2216k26

private def f2218 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (119860355338454304899) 1000000000000000000), (Rat.mk' (18780504463) 100000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2218_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6473/10000)=f2218 := by decide +kernel

private theorem p2218k8 : fixed f2218 128 8=388765166610 :=
  step (rfl : fixed f2218 128 0=0) (by decide +kernel : part f2218 128 0 8=388765166610)

private theorem p2218k16 : fixed f2218 128 16=5245392158224 :=
  step p2218k8 (by decide +kernel : part f2218 128 8 8=4856626991614)

private theorem p2218k24 : fixed f2218 128 24=20366499008629 :=
  step p2218k16 (by decide +kernel : part f2218 128 16 8=15121106850405)

private theorem p2218k32 : fixed f2218 128 32=46415288929567 :=
  step p2218k24 (by decide +kernel : part f2218 128 24 8=26048789920938)

private theorem p2218k40 : fixed f2218 128 40=79585592214925 :=
  step p2218k32 (by decide +kernel : part f2218 128 32 8=33170303285358)

private theorem p2218k48 : fixed f2218 128 48=116600960509087 :=
  step p2218k40 (by decide +kernel : part f2218 128 40 8=37015368294162)

private theorem p2218k56 : fixed f2218 128 56=157542584065151 :=
  step p2218k48 (by decide +kernel : part f2218 128 48 8=40941623556064)

private theorem p2218k64 : fixed f2218 128 64=206246087163823 :=
  step p2218k56 (by decide +kernel : part f2218 128 56 8=48703503098672)

private theorem p2218k72 : fixed f2218 128 72=247003353486242 :=
  step p2218k64 (by decide +kernel : part f2218 128 64 8=40757266322419)

private theorem p2218k80 : fixed f2218 128 80=259168732115947 :=
  step p2218k72 (by decide +kernel : part f2218 128 72 8=12165378629705)

private theorem p2218k88 : fixed f2218 128 88=262934148819403 :=
  step p2218k80 (by decide +kernel : part f2218 128 80 8=3765416703456)

private theorem p2218k96 : fixed f2218 128 96=268014458846335 :=
  step p2218k88 (by decide +kernel : part f2218 128 88 8=5080310026932)

private theorem p2218k101 : fixed f2218 128 101=273930759863217 :=
  step p2218k96 (by decide +kernel : part f2218 128 96 5=5916301016882)

theorem n2218 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (6473/10000)) 128 101=273930759863217 := f2218_eq ▸ p2218k101

private def f2219 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (2806095275482207807) 20000000000000000), (Rat.mk' (2682929209) 12500000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2219_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (6473/10000)=f2219 := by decide +kernel

private theorem p2219k8 : fixed f2219 64 8=323097501435 :=
  step (rfl : fixed f2219 64 0=0) (by decide +kernel : part f2219 64 0 8=323097501435)

private theorem p2219k16 : fixed f2219 64 16=2646748668774 :=
  step p2219k8 (by decide +kernel : part f2219 64 8 8=2323651167339)

private theorem p2219k24 : fixed f2219 64 24=6150411011603 :=
  step p2219k16 (by decide +kernel : part f2219 64 16 8=3503662342829)

private theorem p2219k32 : fixed f2219 64 32=10299597990243 :=
  step p2219k24 (by decide +kernel : part f2219 64 24 8=4149186978640)

private theorem p2219k40 : fixed f2219 64 40=12334686447771 :=
  step p2219k32 (by decide +kernel : part f2219 64 32 8=2035088457528)

private theorem p2219k48 : fixed f2219 64 48=12576869358962 :=
  step p2219k40 (by decide +kernel : part f2219 64 40 8=242182911191)

private theorem p2219k51 : fixed f2219 64 51=12798590675392 :=
  step p2219k48 (by decide +kernel : part f2219 64 48 3=221721316430)

theorem n2219 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (6473/10000)) 64 51=12798590675392 := f2219_eq ▸ p2219k51

private def f2223 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (1378750825133485011) 10000000000000000), (Rat.mk' (214375) 1024), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (635093) 800000)⟩

private theorem f2223_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1311/2000)=f2223 := by decide +kernel

private theorem p2223k8 : fixed f2223 128 8=390895985205 :=
  step (rfl : fixed f2223 128 0=0) (by decide +kernel : part f2223 128 0 8=390895985205)

private theorem p2223k16 : fixed f2223 128 16=5360646354060 :=
  step p2223k8 (by decide +kernel : part f2223 128 8 8=4969750368855)

private theorem p2223k24 : fixed f2223 128 24=21256671914022 :=
  step p2223k16 (by decide +kernel : part f2223 128 16 8=15896025559962)

private theorem p2223k32 : fixed f2223 128 32=49259238841422 :=
  step p2223k24 (by decide +kernel : part f2223 128 24 8=28002566927400)

private theorem p2223k40 : fixed f2223 128 40=84915127165130 :=
  step p2223k32 (by decide +kernel : part f2223 128 32 8=35655888323708)

private theorem p2223k48 : fixed f2223 128 48=122937087175451 :=
  step p2223k40 (by decide +kernel : part f2223 128 40 8=38021960010321)

private theorem p2223k56 : fixed f2223 128 56=160448840362593 :=
  step p2223k48 (by decide +kernel : part f2223 128 48 8=37511753187142)

private theorem p2223k64 : fixed f2223 128 64=196925171217400 :=
  step p2223k56 (by decide +kernel : part f2223 128 56 8=36476330854807)

private theorem p2223k72 : fixed f2223 128 72=222687915507092 :=
  step p2223k64 (by decide +kernel : part f2223 128 64 8=25762744289692)

private theorem p2223k80 : fixed f2223 128 80=229094619054529 :=
  step p2223k72 (by decide +kernel : part f2223 128 72 8=6406703547437)

private theorem p2223k88 : fixed f2223 128 88=230828350930000 :=
  step p2223k80 (by decide +kernel : part f2223 128 80 8=1733731875471)

private theorem p2223k96 : fixed f2223 128 96=233216639941987 :=
  step p2223k88 (by decide +kernel : part f2223 128 88 8=2388289011987)

private theorem p2223k103 : fixed f2223 128 103=237923748854021 :=
  step p2223k96 (by decide +kernel : part f2223 128 96 7=4707108912034)

theorem n2223 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1311/2000)) 128 103=237923748854021 := f2223_eq ▸ p2223k103

private def f2224 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (8312321940996235851) 62500000000000000), (Rat.mk' (214375) 1024), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2224_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3219/5000)=f2224 := by decide +kernel

private theorem p2224k8 : fixed f2224 128 8=389027956292 :=
  step (rfl : fixed f2224 128 0=0) (by decide +kernel : part f2224 128 0 8=389027956292)

private theorem p2224k16 : fixed f2224 128 16=5256806367644 :=
  step p2224k8 (by decide +kernel : part f2224 128 8 8=4867778411352)

private theorem p2224k24 : fixed f2224 128 24=20417606241058 :=
  step p2224k16 (by decide +kernel : part f2224 128 16 8=15160799873414)

private theorem p2224k32 : fixed f2224 128 32=46320241671482 :=
  step p2224k24 (by decide +kernel : part f2224 128 24 8=25902635430424)

private theorem p2224k40 : fixed f2224 128 40=78530700121648 :=
  step p2224k32 (by decide +kernel : part f2224 128 32 8=32210458450166)

private theorem p2224k48 : fixed f2224 128 48=112755635213606 :=
  step p2224k40 (by decide +kernel : part f2224 128 40 8=34224935091958)

private theorem p2224k56 : fixed f2224 128 56=147535167181777 :=
  step p2224k48 (by decide +kernel : part f2224 128 48 8=34779531968171)

private theorem p2224k64 : fixed f2224 128 64=183901434583331 :=
  step p2224k56 (by decide +kernel : part f2224 128 56 8=36366267401554)

private theorem p2224k72 : fixed f2224 128 72=212923878144642 :=
  step p2224k64 (by decide +kernel : part f2224 128 64 8=29022443561311)

private theorem p2224k80 : fixed f2224 128 80=220763506168310 :=
  step p2224k72 (by decide +kernel : part f2224 128 72 8=7839628023668)

private theorem p2224k88 : fixed f2224 128 88=223033267549311 :=
  step p2224k80 (by decide +kernel : part f2224 128 80 8=2269761381001)

private theorem p2224k96 : fixed f2224 128 96=226178287935360 :=
  step p2224k88 (by decide +kernel : part f2224 128 88 8=3145020386049)

private theorem p2224k103 : fixed f2224 128 103=232295303206551 :=
  step p2224k96 (by decide +kernel : part f2224 128 96 7=6117015271191)

theorem n2224 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3219/5000)) 128 103=232295303206551 := f2224_eq ▸ p2224k103

private def f2225 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (194602854805931943) 1250000000000000), (Rat.mk' (30625) 128), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2225_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3219/5000)=f2225 := by decide +kernel

private theorem p2225k8 : fixed f2225 64 8=333807545202 :=
  step (rfl : fixed f2225 64 0=0) (by decide +kernel : part f2225 64 0 8=333807545202)

private theorem p2225k16 : fixed f2225 64 16=2964116494063 :=
  step p2225k8 (by decide +kernel : part f2225 64 8 8=2630308948861)

private theorem p2225k24 : fixed f2225 64 24=7269962264627 :=
  step p2225k16 (by decide +kernel : part f2225 64 16 8=4305845770564)

private theorem p2225k32 : fixed f2225 64 32=11933216963366 :=
  step p2225k24 (by decide +kernel : part f2225 64 24 8=4663254698739)

private theorem p2225k40 : fixed f2225 64 40=13332707201394 :=
  step p2225k32 (by decide +kernel : part f2225 64 32 8=1399490238028)

private theorem p2225k48 : fixed f2225 64 48=13472063873198 :=
  step p2225k40 (by decide +kernel : part f2225 64 40 8=139356671804)

private theorem p2225k52 : fixed f2225 64 52=13678487457029 :=
  step p2225k48 (by decide +kernel : part f2225 64 48 4=206423583831)

theorem n2225 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3219/5000)) 64 52=13678487457029 := f2225_eq ▸ p2225k52

private def f2228 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (31145542827983965251) 250000000000000000), (Rat.mk' (1500625) 8192), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2228_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6231/10000)=f2228 := by decide +kernel

private theorem p2228k8 : fixed f2228 128 8=387989456643 :=
  step (rfl : fixed f2228 128 0=0) (by decide +kernel : part f2228 128 0 8=387989456643)

private theorem p2228k16 : fixed f2228 128 16=5201276173442 :=
  step p2228k8 (by decide +kernel : part f2228 128 8 8=4813286716799)

private theorem p2228k24 : fixed f2228 128 24=20000418535433 :=
  step p2228k16 (by decide +kernel : part f2228 128 16 8=14799142361991)

private theorem p2228k32 : fixed f2228 128 32=45072731418610 :=
  step p2228k24 (by decide +kernel : part f2228 128 24 8=25072312883177)

private theorem p2228k40 : fixed f2228 128 40=76576416180598 :=
  step p2228k32 (by decide +kernel : part f2228 128 32 8=31503684761988)

private theorem p2228k48 : fixed f2228 128 48=111981761754358 :=
  step p2228k40 (by decide +kernel : part f2228 128 40 8=35405345573760)

private theorem p2228k56 : fixed f2228 128 56=152542443409645 :=
  step p2228k48 (by decide +kernel : part f2228 128 48 8=40560681655287)

private theorem p2228k64 : fixed f2228 128 64=202726126828552 :=
  step p2228k56 (by decide +kernel : part f2228 128 56 8=50183683418907)

private theorem p2228k72 : fixed f2228 128 72=241439616309697 :=
  step p2228k64 (by decide +kernel : part f2228 128 64 8=38713489481145)

private theorem p2228k80 : fixed f2228 128 80=252556355541842 :=
  step p2228k72 (by decide +kernel : part f2228 128 72 8=11116739232145)

private theorem p2228k88 : fixed f2228 128 88=256169829718251 :=
  step p2228k80 (by decide +kernel : part f2228 128 80 8=3613474176409)

private theorem p2228k96 : fixed f2228 128 96=261227044681057 :=
  step p2228k88 (by decide +kernel : part f2228 128 88 8=5057214962806)

theorem n2228 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(7/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6231/10000)) 128 96=261227044681057 := f2228_eq ▸ p2228k96

private def f2229 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (5615370834437) 40000000000), (Rat.mk' (214375) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2229_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6231/10000)=f2229 := by decide +kernel

private theorem p2229k8 : fixed f2229 64 8=323271210631 :=
  step (rfl : fixed f2229 64 0=0) (by decide +kernel : part f2229 64 0 8=323271210631)

private theorem p2229k16 : fixed f2229 64 16=2651743298469 :=
  step p2229k8 (by decide +kernel : part f2229 64 8 8=2328472087838)

private theorem p2229k24 : fixed f2229 64 24=6181021079149 :=
  step p2229k16 (by decide +kernel : part f2229 64 16 8=3529277780680)

private theorem p2229k32 : fixed f2229 64 32=10868681233203 :=
  step p2229k24 (by decide +kernel : part f2229 64 24 8=4687660154054)

private theorem p2229k40 : fixed f2229 64 40=13070885080376 :=
  step p2229k32 (by decide +kernel : part f2229 64 32 8=2202203847173)

private theorem p2229k48 : fixed f2229 64 48=13387095952403 :=
  step p2229k40 (by decide +kernel : part f2229 64 40 8=316210872027)

private theorem p2229k52 : fixed f2229 64 52=13836208376784 :=
  step p2229k48 (by decide +kernel : part f2229 64 48 4=449112424381)

theorem n2229 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (6231/10000)) 64 52=13836208376784 := f2229_eq ▸ p2229k52

private def f2230 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (729159865538086143) 5000000000000000), (Rat.mk' (30625) 128), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2230_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (6231/10000)=f2230 := by decide +kernel

private theorem p2230k8 : fixed f2230 64 8=320210158056 :=
  step (rfl : fixed f2230 64 0=0) (by decide +kernel : part f2230 64 0 8=320210158056)

private theorem p2230k16 : fixed f2230 64 16=2562112325892 :=
  step p2230k8 (by decide +kernel : part f2230 64 8 8=2241902167836)

private theorem p2230k24 : fixed f2230 64 24=5816153745042 :=
  step p2230k16 (by decide +kernel : part f2230 64 16 8=3254041419150)

private theorem p2230k32 : fixed f2230 64 32=9993622707929 :=
  step p2230k24 (by decide +kernel : part f2230 64 24 8=4177468962887)

private theorem p2230k40 : fixed f2230 64 40=11865710459282 :=
  step p2230k32 (by decide +kernel : part f2230 64 32 8=1872087751353)

private theorem p2230k48 : fixed f2230 64 48=12101874978066 :=
  step p2230k40 (by decide +kernel : part f2230 64 40 8=236164518784)

private theorem p2230k52 : fixed f2230 64 52=12442346681899 :=
  step p2230k48 (by decide +kernel : part f2230 64 48 4=340471703833)

theorem n2230 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (6231/10000)) 64 52=12442346681899 := f2230_eq ▸ p2230k52

private def f2241 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (1074942653332570139) 10000000000000000), (Rat.mk' (18780504463) 100000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2241_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(7/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (613/1000)=f2241 := by decide +kernel

private theorem p2241k8 : fixed f2241 64 8=328159578524 :=
  step (rfl : fixed f2241 64 0=0) (by decide +kernel : part f2241 64 0 8=328159578524)

private theorem p2241k16 : fixed f2241 64 16=2762813789957 :=
  step p2241k8 (by decide +kernel : part f2241 64 8 8=2434654211433)

private theorem p2241k24 : fixed f2241 64 24=6354848244824 :=
  step p2241k16 (by decide +kernel : part f2241 64 16 8=3592034454867)

private theorem p2241k32 : fixed f2241 64 32=10283579175776 :=
  step p2241k24 (by decide +kernel : part f2241 64 24 8=3928730930952)

private theorem p2241k40 : fixed f2241 64 40=14768330235466 :=
  step p2241k32 (by decide +kernel : part f2241 64 32 8=4484751059690)

private theorem p2241k47 : fixed f2241 64 47=15978922481189 :=
  step p2241k40 (by decide +kernel : part f2241 64 40 7=1210592245723)

theorem n2241 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(7/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (613/1000)) 64 47=15978922481189 := f2241_eq ▸ p2241k47

private def f2242 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (20024532554117) 160000000000), (Rat.mk' (2682929209) 12500000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2242_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (613/1000)=f2242 := by decide +kernel

private theorem p2242k8 : fixed f2242 32 8=165669086337 :=
  step (rfl : fixed f2242 32 0=0) (by decide +kernel : part f2242 32 0 8=165669086337)

private theorem p2242k16 : fixed f2242 32 16=536391243085 :=
  step p2242k8 (by decide +kernel : part f2242 32 8 8=370722156748)

private theorem p2242k24 : fixed f2242 32 24=802298153807 :=
  step p2242k16 (by decide +kernel : part f2242 32 16 8=265906910722)

private theorem p2242k26 : fixed f2242 32 26=890883120939 :=
  step p2242k24 (by decide +kernel : part f2242 32 24 2=88584967132)

theorem n2242 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(7/16),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (613/1000)) 32 26=890883120939 := f2242_eq ▸ p2242k26

private def f2244 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (27896046451078630019) 250000000000000000), (Rat.mk' (91875) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2244_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5897/10000)=f2244 := by decide +kernel

private theorem p2244k8 : fixed f2244 32 8=182945087963 :=
  step (rfl : fixed f2244 32 0=0) (by decide +kernel : part f2244 32 0 8=182945087963)

private theorem p2244k16 : fixed f2244 32 16=693510383545 :=
  step p2244k8 (by decide +kernel : part f2244 32 8 8=510565295582)

private theorem p2244k22 : fixed f2244 32 22=1093196106486 :=
  step p2244k16 (by decide +kernel : part f2244 32 16 6=399685722941)

theorem n2244 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5897/10000)) 32 22=1093196106486 := f2244_eq ▸ p2244k22

private def f2245 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2406587500473) 20000000000), (Rat.mk' (30625) 128), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2245_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5897/10000)=f2245 := by decide +kernel

private theorem p2245k8 : fixed f2245 64 8=319498755293 :=
  step (rfl : fixed f2245 64 0=0) (by decide +kernel : part f2245 64 0 8=319498755293)

private theorem p2245k16 : fixed f2245 64 16=2504410158746 :=
  step p2245k8 (by decide +kernel : part f2245 64 8 8=2184911403453)

private theorem p2245k24 : fixed f2245 64 24=5335013317528 :=
  step p2245k16 (by decide +kernel : part f2245 64 16 8=2830603158782)

private theorem p2245k32 : fixed f2245 64 32=8082900005304 :=
  step p2245k24 (by decide +kernel : part f2245 64 24 8=2747886687776)

private theorem p2245k40 : fixed f2245 64 40=11133629357359 :=
  step p2245k32 (by decide +kernel : part f2245 64 32 8=3050729352055)

private theorem p2245k48 : fixed f2245 64 48=12060430171005 :=
  step p2245k40 (by decide +kernel : part f2245 64 40 8=926800813646)

private theorem p2245k52 : fixed f2245 64 52=13306712272491 :=
  step p2245k48 (by decide +kernel : part f2245 64 48 4=1246282101486)

theorem n2245 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5897/10000)) 64 52=13306712272491 := f2245_eq ▸ p2245k52

private def f2259 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (141840246684157250411) 1000000000000000000), (Rat.mk' (76786499181) 400000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1877973) 2000000)⟩

private theorem f2259_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (5981/10000)=f2259 := by decide +kernel

private theorem p2259k8 : fixed f2259 128 8=390528192483 :=
  step (rfl : fixed f2259 128 0=0) (by decide +kernel : part f2259 128 0 8=390528192483)

private theorem p2259k16 : fixed f2259 128 16=5344743868607 :=
  step p2259k8 (by decide +kernel : part f2259 128 8 8=4954215676124)

private theorem p2259k24 : fixed f2259 128 24=21191879953784 :=
  step p2259k16 (by decide +kernel : part f2259 128 16 8=15847136085177)

private theorem p2259k32 : fixed f2259 128 32=49456492795474 :=
  step p2259k24 (by decide +kernel : part f2259 128 24 8=28264612841690)

private theorem p2259k40 : fixed f2259 128 40=86837081378696 :=
  step p2259k32 (by decide +kernel : part f2259 128 32 8=37380588583222)

private theorem p2259k48 : fixed f2259 128 48=129926211487101 :=
  step p2259k40 (by decide +kernel : part f2259 128 40 8=43089130108405)

private theorem p2259k56 : fixed f2259 128 56=178289787484543 :=
  step p2259k48 (by decide +kernel : part f2259 128 48 8=48363575997442)

private theorem p2259k64 : fixed f2259 128 64=232469582356494 :=
  step p2259k56 (by decide +kernel : part f2259 128 56 8=54179794871951)

private theorem p2259k72 : fixed f2259 128 72=259927510794154 :=
  step p2259k64 (by decide +kernel : part f2259 128 64 8=27457928437660)

private theorem p2259k80 : fixed f2259 128 80=266798248729707 :=
  step p2259k72 (by decide +kernel : part f2259 128 72 8=6870737935553)

private theorem p2259k88 : fixed f2259 128 88=269073705996761 :=
  step p2259k80 (by decide +kernel : part f2259 128 80 8=2275457267054)

private theorem p2259k91 : fixed f2259 128 91=270101924914279 :=
  step p2259k88 (by decide +kernel : part f2259 128 88 3=1028218917518)

theorem n2259 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (5981/10000)) 128 91=270101924914279 := f2259_eq ▸ p2259k91

private def f2260 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (3320674671535454023) 20000000000000000), (Rat.mk' (10969499883) 50000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1877973) 2000000)⟩

private theorem f2260_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (5981/10000)=f2260 := by decide +kernel

private theorem p2260k8 : fixed f2260 64 8=329838818501 :=
  step (rfl : fixed f2260 64 0=0) (by decide +kernel : part f2260 64 0 8=329838818501)

private theorem p2260k16 : fixed f2260 64 16=2859269413670 :=
  step p2260k8 (by decide +kernel : part f2260 64 8 8=2529430595169)

private theorem p2260k24 : fixed f2260 64 24=6993933861330 :=
  step p2260k16 (by decide +kernel : part f2260 64 16 8=4134664447660)

private theorem p2260k32 : fixed f2260 64 32=11796493937951 :=
  step p2260k24 (by decide +kernel : part f2260 64 24 8=4802560076621)

private theorem p2260k40 : fixed f2260 64 40=13028492900914 :=
  step p2260k32 (by decide +kernel : part f2260 64 32 8=1231998962963)

private theorem p2260k46 : fixed f2260 64 46=13123778936308 :=
  step p2260k40 (by decide +kernel : part f2260 64 40 6=95286035394)

theorem n2260 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(11/32),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (5981/10000)) 64 46=13123778936308 := f2260_eq ▸ p2260k46

private def f2262 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (131946920651) 1024000000), (Rat.mk' (39783403947) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2262_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3001/5000)=f2262 := by decide +kernel

private theorem p2262k8 : fixed f2262 128 8=387295267279 :=
  step (rfl : fixed f2262 128 0=0) (by decide +kernel : part f2262 128 0 8=387295267279)

private theorem p2262k16 : fixed f2262 128 16=5162075711727 :=
  step p2262k8 (by decide +kernel : part f2262 128 8 8=4774780444448)

private theorem p2262k24 : fixed f2262 128 24=19678483403099 :=
  step p2262k16 (by decide +kernel : part f2262 128 16 8=14516407691372)

private theorem p2262k32 : fixed f2262 128 32=43901220072953 :=
  step p2262k24 (by decide +kernel : part f2262 128 24 8=24222736669854)

private theorem p2262k40 : fixed f2262 128 40=73828750667771 :=
  step p2262k32 (by decide +kernel : part f2262 128 32 8=29927530594818)

private theorem p2262k48 : fixed f2262 128 48=106950716309693 :=
  step p2262k40 (by decide +kernel : part f2262 128 40 8=33121965641922)

private theorem p2262k56 : fixed f2262 128 56=145887118475774 :=
  step p2262k48 (by decide +kernel : part f2262 128 48 8=38936402166081)

private theorem p2262k64 : fixed f2262 128 64=198492586751167 :=
  step p2262k56 (by decide +kernel : part f2262 128 56 8=52605468275393)

private theorem p2262k72 : fixed f2262 128 72=235227445951468 :=
  step p2262k64 (by decide +kernel : part f2262 128 64 8=36734859200301)

private theorem p2262k80 : fixed f2262 128 80=245623173499983 :=
  step p2262k72 (by decide +kernel : part f2262 128 72 8=10395727548515)

private theorem p2262k88 : fixed f2262 128 88=249217830885252 :=
  step p2262k80 (by decide +kernel : part f2262 128 80 8=3594657385269)

private theorem p2262k89 : fixed f2262 128 89=249722435468202 :=
  step p2262k88 (by decide +kernel : part f2262 128 88 1=504604582950)

theorem n2262 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3001/5000)) 128 89=249722435468202 := f2262_eq ▸ p2262k89

end Borcea.HighDrift.Light.Remaining299
