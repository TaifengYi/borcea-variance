import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2264 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (33185528647954581899) 250000000000000000), (Rat.mk' (10969499883) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2264_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2893/5000)=f2264 := by decide +kernel

private theorem p2264k8 : fixed f2264 16 8=32618164029 :=
  step (rfl : fixed f2264 16 0=0) (by decide +kernel : part f2264 16 0 8=32618164029)

private theorem p2264k12 : fixed f2264 16 12=58302365239 :=
  step p2264k8 (by decide +kernel : part f2264 16 8 4=25684201210)

theorem n2264 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2893/5000)) 16 12=58302365239 := f2264_eq ▸ p2264k12

private def f2266 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (33185528647954581899) 250000000000000000), (Rat.mk' (76786499181) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2266_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2893/5000)=f2266 := by decide +kernel

private theorem p2266k8 : fixed f2266 64 8=328066295188 :=
  step (rfl : fixed f2266 64 0=0) (by decide +kernel : part f2266 64 0 8=328066295188)

private theorem p2266k16 : fixed f2266 64 16=2797300692462 :=
  step p2266k8 (by decide +kernel : part f2266 64 8 8=2469234397274)

private theorem p2266k24 : fixed f2266 64 24=6809084043525 :=
  step p2266k16 (by decide +kernel : part f2266 64 16 8=4011783351063)

private theorem p2266k32 : fixed f2266 64 32=12995425390062 :=
  step p2266k24 (by decide +kernel : part f2266 64 24 8=6186341346537)

private theorem p2266k40 : fixed f2266 64 40=16239688198843 :=
  step p2266k32 (by decide +kernel : part f2266 64 32 8=3244262808781)

private theorem p2266k46 : fixed f2266 64 46=16754703163414 :=
  step p2266k40 (by decide +kernel : part f2266 64 40 6=515014964571)

theorem n2266 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2893/5000)) 64 46=16754703163414 := f2266_eq ▸ p2266k46

private def f2267 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (776918730888568807) 5000000000000000), (Rat.mk' (10969499883) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2267_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2893/5000)=f2267 := by decide +kernel

private theorem p2267k8 : fixed f2267 32 8=167262432989 :=
  step (rfl : fixed f2267 32 0=0) (by decide +kernel : part f2267 32 0 8=167262432989)

private theorem p2267k16 : fixed f2267 32 16=686394454776 :=
  step p2267k8 (by decide +kernel : part f2267 32 8 8=519132021787)

private theorem p2267k23 : fixed f2267 32 23=848001581933 :=
  step p2267k16 (by decide +kernel : part f2267 32 16 7=161607127157)

theorem n2267 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2893/5000)) 32 23=848001581933 := f2267_eq ▸ p2267k23

private def f2273 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (472177248179) 4096000000), (Rat.mk' (39783403947) 200000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2273_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5677/10000)=f2273 := by decide +kernel

private theorem p2273k8 : fixed f2273 64 8=323180668439 :=
  step (rfl : fixed f2273 64 0=0) (by decide +kernel : part f2273 64 0 8=323180668439)

private theorem p2273k16 : fixed f2273 64 16=2611204985146 :=
  step p2273k8 (by decide +kernel : part f2273 64 8 8=2288024316707)

private theorem p2273k24 : fixed f2273 64 24=5749008865047 :=
  step p2273k16 (by decide +kernel : part f2273 64 16 8=3137803879901)

private theorem p2273k32 : fixed f2273 64 32=8979510428416 :=
  step p2273k24 (by decide +kernel : part f2273 64 24 8=3230501563369)

private theorem p2273k40 : fixed f2273 64 40=12832681509713 :=
  step p2273k32 (by decide +kernel : part f2273 64 32 8=3853171081297)

private theorem p2273k44 : fixed f2273 64 44=13447055687453 :=
  step p2273k40 (by decide +kernel : part f2273 64 40 4=614374177740)

theorem n2273 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5677/10000)) 64 44=13447055687453 := f2273_eq ▸ p2273k44

private def f2274 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (118682121964244183891) 1000000000000000000), (Rat.mk' (10969499883) 50000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2274_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)=f2274 := by decide +kernel

private theorem p2274k8 : fixed f2274 64 8=321056897874 :=
  step (rfl : fixed f2274 64 0=0) (by decide +kernel : part f2274 64 0 8=321056897874)

private theorem p2274k16 : fixed f2274 64 16=2548764164084 :=
  step p2274k8 (by decide +kernel : part f2274 64 8 8=2227707266210)

private theorem p2274k24 : fixed f2274 64 24=5509644225734 :=
  step p2274k16 (by decide +kernel : part f2274 64 16 8=2960880061650)

private theorem p2274k32 : fixed f2274 64 32=8481991854596 :=
  step p2274k24 (by decide +kernel : part f2274 64 24 8=2972347628862)

private theorem p2274k40 : fixed f2274 64 40=12127446416689 :=
  step p2274k32 (by decide +kernel : part f2274 64 32 8=3645454562093)

private theorem p2274k46 : fixed f2274 64 46=13178794770562 :=
  step p2274k40 (by decide +kernel : part f2274 64 40 6=1051348353873)

theorem n2274 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)) 64 46=13178794770562 := f2274_eq ▸ p2274k46

private def f2284 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (363989107779214931) 2500000000000000), (Rat.mk' (337211804181) 1600000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2284_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (577/1000)=f2284 := by decide +kernel

private theorem p2284k8 : fixed f2284 32 8=195762485193 :=
  step (rfl : fixed f2284 32 0=0) (by decide +kernel : part f2284 32 0 8=195762485193)

private theorem p2284k16 : fixed f2284 32 16=573134472835 :=
  step p2284k8 (by decide +kernel : part f2284 32 8 8=377371987642)

private theorem p2284k23 : fixed f2284 32 23=748132246004 :=
  step p2284k16 (by decide +kernel : part f2284 32 16 7=174997773169)

theorem n2284 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (577/1000)) 32 23=748132246004 := f2284_eq ▸ p2284k23

private def f2286 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (37761404828600716731) 250000000000000000), (Rat.mk' (337211804181) 1600000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (2149069401) 2500000000)⟩

private theorem f2286_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (5877/10000)=f2286 := by decide +kernel

private theorem p2286k8 : fixed f2286 128 8=389268923231 :=
  step (rfl : fixed f2286 128 0=0) (by decide +kernel : part f2286 128 0 8=389268923231)

private theorem p2286k16 : fixed f2286 128 16=5270417635313 :=
  step p2286k8 (by decide +kernel : part f2286 128 8 8=4881148712082)

private theorem p2286k24 : fixed f2286 128 24=20543454238452 :=
  step p2286k16 (by decide +kernel : part f2286 128 16 8=15273036603139)

private theorem p2286k32 : fixed f2286 128 32=46869132911394 :=
  step p2286k24 (by decide +kernel : part f2286 128 24 8=26325678672942)

private theorem p2286k40 : fixed f2286 128 40=80108711220241 :=
  step p2286k32 (by decide +kernel : part f2286 128 32 8=33239578308847)

private theorem p2286k48 : fixed f2286 128 48=116252989001334 :=
  step p2286k40 (by decide +kernel : part f2286 128 40 8=36144277781093)

private theorem p2286k56 : fixed f2286 128 56=154084002322649 :=
  step p2286k48 (by decide +kernel : part f2286 128 48 8=37831013321315)

private theorem p2286k64 : fixed f2286 128 64=194744453537499 :=
  step p2286k56 (by decide +kernel : part f2286 128 56 8=40660451214850)

private theorem p2286k72 : fixed f2286 128 72=217702348047700 :=
  step p2286k64 (by decide +kernel : part f2286 128 64 8=22957894510201)

private theorem p2286k80 : fixed f2286 128 80=223056519040770 :=
  step p2286k72 (by decide +kernel : part f2286 128 72 8=5354170993070)

private theorem p2286k88 : fixed f2286 128 88=224862400709117 :=
  step p2286k80 (by decide +kernel : part f2286 128 80 8=1805881668347)

private theorem p2286k93 : fixed f2286 128 93=226356901082391 :=
  step p2286k88 (by decide +kernel : part f2286 128 88 5=1494500373274)

theorem n2286 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (5877/10000)) 128 93=226356901082391 := f2286_eq ▸ p2286k93

private def f2287 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (363989107779214931) 2500000000000000), (Rat.mk' (337211804181) 1600000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (3854223) 4000000)⟩

private theorem f2287_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (577/1000)=f2287 := by decide +kernel

private theorem p2287k8 : fixed f2287 128 8=387251767182 :=
  step (rfl : fixed f2287 128 0=0) (by decide +kernel : part f2287 128 0 8=387251767182)

private theorem p2287k16 : fixed f2287 128 16=5160362374031 :=
  step p2287k8 (by decide +kernel : part f2287 128 8 8=4773110606849)

private theorem p2287k24 : fixed f2287 128 24=19677201666322 :=
  step p2287k16 (by decide +kernel : part f2287 128 16 8=14516839292291)

private theorem p2287k32 : fixed f2287 128 32=43915736514442 :=
  step p2287k24 (by decide +kernel : part f2287 128 24 8=24238534848120)

private theorem p2287k40 : fixed f2287 128 40=73830313147462 :=
  step p2287k32 (by decide +kernel : part f2287 128 32 8=29914576633020)

private theorem p2287k48 : fixed f2287 128 48=106388889333593 :=
  step p2287k40 (by decide +kernel : part f2287 128 40 8=32558576186131)

private theorem p2287k56 : fixed f2287 128 56=141800402936058 :=
  step p2287k48 (by decide +kernel : part f2287 128 48 8=35411513602465)

private theorem p2287k64 : fixed f2287 128 64=183365393588324 :=
  step p2287k56 (by decide +kernel : part f2287 128 56 8=41564990652266)

private theorem p2287k72 : fixed f2287 128 72=209998970236147 :=
  step p2287k64 (by decide +kernel : part f2287 128 64 8=26633576647823)

private theorem p2287k80 : fixed f2287 128 80=216642991290342 :=
  step p2287k72 (by decide +kernel : part f2287 128 72 8=6644021054195)

private theorem p2287k88 : fixed f2287 128 88=219030649956469 :=
  step p2287k80 (by decide +kernel : part f2287 128 80 8=2387658666127)

private theorem p2287k93 : fixed f2287 128 93=221017953287211 :=
  step p2287k88 (by decide +kernel : part f2287 128 88 5=1987303330742)

theorem n2287 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (577/1000)) 128 93=221017953287211 := f2287_eq ▸ p2287k93

private def f2288 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (8521484128610383) 50000000000000), (Rat.mk' (48173114883) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3854223) 4000000)⟩

private theorem f2288_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (577/1000)=f2288 := by decide +kernel

private theorem p2288k8 : fixed f2288 64 8=328238047471 :=
  step (rfl : fixed f2288 64 0=0) (by decide +kernel : part f2288 64 0 8=328238047471)

private theorem p2288k16 : fixed f2288 64 16=2820756172005 :=
  step p2288k8 (by decide +kernel : part f2288 64 8 8=2492518124534)

private theorem p2288k24 : fixed f2288 64 24=6921466262232 :=
  step p2288k16 (by decide +kernel : part f2288 64 16 8=4100710090227)

private theorem p2288k32 : fixed f2288 64 32=11854123290282 :=
  step p2288k24 (by decide +kernel : part f2288 64 24 8=4932657028050)

private theorem p2288k40 : fixed f2288 64 40=13041068620723 :=
  step p2288k32 (by decide +kernel : part f2288 64 32 8=1186945330441)

private theorem p2288k47 : fixed f2288 64 47=13166271395185 :=
  step p2288k40 (by decide +kernel : part f2288 64 40 7=125202774462)

theorem n2288 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (577/1000)) 64 47=13166271395185 := f2288_eq ▸ p2288k47

private def f2291 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (9316588102626379211) 62500000000000000), (Rat.mk' (58989) 256), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2291_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (1393/2500)=f2291 := by decide +kernel

private theorem p2291k8 : fixed f2291 32 8=192872648028 :=
  step (rfl : fixed f2291 32 0=0) (by decide +kernel : part f2291 32 0 8=192872648028)

private theorem p2291k16 : fixed f2291 32 16=557260016738 :=
  step p2291k8 (by decide +kernel : part f2291 32 8 8=364387368710)

private theorem p2291k24 : fixed f2291 32 24=761443829981 :=
  step p2291k16 (by decide +kernel : part f2291 32 16 8=204183813243)

theorem n2291 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (1393/2500)) 32 24=761443829981 := f2291_eq ▸ p2291k24

private def f2293 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (247403806201675331) 1600000000000000), (Rat.mk' (58989) 256), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (881547) 1000000)⟩

private theorem f2293_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (227/400)=f2293 := by decide +kernel

private theorem p2293k8 : fixed f2293 128 8=388842474488 :=
  step (rfl : fixed f2293 128 0=0) (by decide +kernel : part f2293 128 0 8=388842474488)

private theorem p2293k16 : fixed f2293 128 16=5247379807085 :=
  step p2293k8 (by decide +kernel : part f2293 128 8 8=4858537332597)

private theorem p2293k24 : fixed f2293 128 24=20369259043730 :=
  step p2293k16 (by decide +kernel : part f2293 128 16 8=15121879236645)

private theorem p2293k32 : fixed f2293 128 32=46326857801277 :=
  step p2293k24 (by decide +kernel : part f2293 128 24 8=25957598757547)

private theorem p2293k40 : fixed f2293 128 40=79146946999947 :=
  step p2293k32 (by decide +kernel : part f2293 128 32 8=32820089198670)

private theorem p2293k48 : fixed f2293 128 48=115249440183307 :=
  step p2293k40 (by decide +kernel : part f2293 128 40 8=36102493183360)

private theorem p2293k56 : fixed f2293 128 56=153997583370182 :=
  step p2293k48 (by decide +kernel : part f2293 128 48 8=38748143186875)

private theorem p2293k64 : fixed f2293 128 64=196765035107947 :=
  step p2293k56 (by decide +kernel : part f2293 128 56 8=42767451737765)

private theorem p2293k72 : fixed f2293 128 72=219222008674856 :=
  step p2293k64 (by decide +kernel : part f2293 128 64 8=22456973566909)

private theorem p2293k80 : fixed f2293 128 80=224467132205236 :=
  step p2293k72 (by decide +kernel : part f2293 128 72 8=5245123530380)

private theorem p2293k88 : fixed f2293 128 88=226408544960982 :=
  step p2293k80 (by decide +kernel : part f2293 128 80 8=1941412755746)

private theorem p2293k95 : fixed f2293 128 95=228763828748978 :=
  step p2293k88 (by decide +kernel : part f2293 128 88 7=2355283787996)

theorem n2293 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (227/400)) 128 95=228763828748978 := f2293_eq ▸ p2293k95

private def f2294 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (9316588102626379211) 62500000000000000), (Rat.mk' (58989) 256), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1581) 1600)⟩

private theorem f2294_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1393/2500)=f2294 := by decide +kernel

private theorem p2294k8 : fixed f2294 128 8=386778110722 :=
  step (rfl : fixed f2294 128 0=0) (by decide +kernel : part f2294 128 0 8=386778110722)

private theorem p2294k16 : fixed f2294 128 16=5135292589961 :=
  step p2294k8 (by decide +kernel : part f2294 128 8 8=4748514479239)

private theorem p2294k24 : fixed f2294 128 24=19493069491306 :=
  step p2294k16 (by decide +kernel : part f2294 128 16 8=14357776901345)

private theorem p2294k32 : fixed f2294 128 32=43358343528850 :=
  step p2294k24 (by decide +kernel : part f2294 128 24 8=23865274037544)

private theorem p2294k40 : fixed f2294 128 40=72861582441849 :=
  step p2294k32 (by decide +kernel : part f2294 128 32 8=29503238912999)

private theorem p2294k48 : fixed f2294 128 48=105391450472778 :=
  step p2294k40 (by decide +kernel : part f2294 128 40 8=32529868030929)

private theorem p2294k56 : fixed f2294 128 56=141767173800956 :=
  step p2294k48 (by decide +kernel : part f2294 128 48 8=36375723328178)

private theorem p2294k64 : fixed f2294 128 64=185845987899700 :=
  step p2294k56 (by decide +kernel : part f2294 128 56 8=44078814098744)

private theorem p2294k72 : fixed f2294 128 72=211930770278183 :=
  step p2294k64 (by decide +kernel : part f2294 128 64 8=26084782378483)

private theorem p2294k80 : fixed f2294 128 80=218448725939507 :=
  step p2294k72 (by decide +kernel : part f2294 128 72 8=6517955661324)

private theorem p2294k88 : fixed f2294 128 88=221012196545706 :=
  step p2294k80 (by decide +kernel : part f2294 128 80 8=2563470606199)

private theorem p2294k95 : fixed f2294 128 95=224138272666907 :=
  step p2294k88 (by decide +kernel : part f2294 128 88 7=3126076121201)

theorem n2294 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1393/2500)) 128 95=224138272666907 := f2294_eq ▸ p2294k95

private def f2295 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (218114102737072423) 1250000000000000), (Rat.mk' (8427) 32), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1581) 1600)⟩

private theorem f2295_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1393/2500)=f2295 := by decide +kernel

private theorem p2295k8 : fixed f2295 128 8=386120002823 :=
  step (rfl : fixed f2295 128 0=0) (by decide +kernel : part f2295 128 0 8=386120002823)

private theorem p2295k16 : fixed f2295 128 16=5099274826447 :=
  step p2295k8 (by decide +kernel : part f2295 128 8 8=4713154823624)

private theorem p2295k24 : fixed f2295 128 24=19198114777314 :=
  step p2295k16 (by decide +kernel : part f2295 128 16 8=14098839950867)

private theorem p2295k32 : fixed f2295 128 32=42308285476568 :=
  step p2295k24 (by decide +kernel : part f2295 128 24 8=23110170699254)

private theorem p2295k40 : fixed f2295 128 40=70440517150387 :=
  step p2295k32 (by decide +kernel : part f2295 128 32 8=28132231673819)

private theorem p2295k48 : fixed f2295 128 48=100993693909010 :=
  step p2295k40 (by decide +kernel : part f2295 128 40 8=30553176758623)

private theorem p2295k56 : fixed f2295 128 56=134669712058028 :=
  step p2295k48 (by decide +kernel : part f2295 128 48 8=33676018149018)

private theorem p2295k64 : fixed f2295 128 64=170250506506273 :=
  step p2295k56 (by decide +kernel : part f2295 128 56 8=35580794448245)

private theorem p2295k72 : fixed f2295 128 72=183439025388018 :=
  step p2295k64 (by decide +kernel : part f2295 128 64 8=13188518881745)

private theorem p2295k80 : fixed f2295 128 80=185862788111460 :=
  step p2295k72 (by decide +kernel : part f2295 128 72 8=2423762723442)

private theorem p2295k88 : fixed f2295 128 88=186582799574697 :=
  step p2295k80 (by decide +kernel : part f2295 128 80 8=720011463237)

private theorem p2295k95 : fixed f2295 128 95=187440260321573 :=
  step p2295k88 (by decide +kernel : part f2295 128 88 7=857460746876)

theorem n2295 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1393/2500)) 128 95=187440260321573 := f2295_eq ▸ p2295k95

private def f2298 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (8516407513538029859) 62500000000000000), (Rat.mk' (48173114883) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2298_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2791/5000)=f2298 := by decide +kernel

private theorem p2298k8 : fixed f2298 32 8=169580641656 :=
  step (rfl : fixed f2298 32 0=0) (by decide +kernel : part f2298 32 0 8=169580641656)

private theorem p2298k16 : fixed f2298 32 16=384779900750 :=
  step p2298k8 (by decide +kernel : part f2298 32 8 8=215199259094)

private theorem p2298k23 : fixed f2298 32 23=509449976355 :=
  step p2298k16 (by decide +kernel : part f2298 32 16 7=124670075605)

theorem n2298 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2791/5000)) 32 23=509449976355 := f2298_eq ▸ p2298k23

private def f2300 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (8516407513538029859) 62500000000000000), (Rat.mk' (337211804181) 1600000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2300_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2791/5000)=f2300 := by decide +kernel

private theorem p2300k8 : fixed f2300 128 8=386111270911 :=
  step (rfl : fixed f2300 128 0=0) (by decide +kernel : part f2300 128 0 8=386111270911)

private theorem p2300k16 : fixed f2300 128 16=5095726115416 :=
  step p2300k8 (by decide +kernel : part f2300 128 8 8=4709614844505)

private theorem p2300k24 : fixed f2300 128 24=19141128238560 :=
  step p2300k16 (by decide +kernel : part f2300 128 16 8=14045402123144)

private theorem p2300k32 : fixed f2300 128 32=41979199257891 :=
  step p2300k24 (by decide +kernel : part f2300 128 24 8=22838071019331)

private theorem p2300k40 : fixed f2300 128 40=69400404758044 :=
  step p2300k32 (by decide +kernel : part f2300 128 32 8=27421205500153)

private theorem p2300k48 : fixed f2300 128 48=98977994036888 :=
  step p2300k40 (by decide +kernel : part f2300 128 40 8=29577589278844)

private theorem p2300k56 : fixed f2300 128 56=133219742139761 :=
  step p2300k48 (by decide +kernel : part f2300 128 48 8=34241748102873)

private theorem p2300k64 : fixed f2300 128 64=183497250401053 :=
  step p2300k56 (by decide +kernel : part f2300 128 56 8=50277508261292)

private theorem p2300k72 : fixed f2300 128 72=217869131833783 :=
  step p2300k64 (by decide +kernel : part f2300 128 64 8=34371881432730)

private theorem p2300k80 : fixed f2300 128 80=227495473431003 :=
  step p2300k72 (by decide +kernel : part f2300 128 72 8=9626341597220)

private theorem p2300k88 : fixed f2300 128 88=231348139223724 :=
  step p2300k80 (by decide +kernel : part f2300 128 80 8=3852665792721)

private theorem p2300k93 : fixed f2300 128 93=234586277697912 :=
  step p2300k88 (by decide +kernel : part f2300 128 88 5=3238138474188)

theorem n2300 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2791/5000)) 128 93=234586277697912 := f2300_eq ▸ p2300k93

private def f2301 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (199380777908917087) 1250000000000000), (Rat.mk' (48173114883) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2301_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2791/5000)=f2301 := by decide +kernel

private theorem p2301k8 : fixed f2301 32 8=163813612478 :=
  step (rfl : fixed f2301 32 0=0) (by decide +kernel : part f2301 32 0 8=163813612478)

private theorem p2301k16 : fixed f2301 32 16=654227154308 :=
  step p2301k8 (by decide +kernel : part f2301 32 8 8=490413541830)

private theorem p2301k23 : fixed f2301 32 23=813464978686 :=
  step p2301k16 (by decide +kernel : part f2301 32 16 7=159237824378)

theorem n2301 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2791/5000)) 32 23=813464978686 := f2301_eq ▸ p2301k23

private def f2303 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1394865050389429619) 10000000000000000), (Rat.mk' (8427) 32), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2303_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (539/1000)=f2303 := by decide +kernel

private theorem p2303k8 : fixed f2303 32 8=166613790696 :=
  step (rfl : fixed f2303 32 0=0) (by decide +kernel : part f2303 32 0 8=166613790696)

private theorem p2303k16 : fixed f2303 32 16=371551430612 :=
  step p2303k8 (by decide +kernel : part f2303 32 8 8=204937639916)

private theorem p2303k24 : fixed f2303 32 24=536870344712 :=
  step p2303k16 (by decide +kernel : part f2303 32 16 8=165318914100)

theorem n2303 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (539/1000)) 32 24=536870344712 := f2303_eq ▸ p2303k24

private def f2305 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1394865050389429619) 10000000000000000), (Rat.mk' (58989) 256), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2305_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (539/1000)=f2305 := by decide +kernel

private theorem p2305k8 : fixed f2305 128 8=385606844101 :=
  step (rfl : fixed f2305 128 0=0) (by decide +kernel : part f2305 128 0 8=385606844101)

private theorem p2305k16 : fixed f2305 128 16=5067589948975 :=
  step p2305k8 (by decide +kernel : part f2305 128 8 8=4681983104874)

private theorem p2305k24 : fixed f2305 128 24=18915978529432 :=
  step p2305k16 (by decide +kernel : part f2305 128 16 8=13848388580457)

private theorem p2305k32 : fixed f2305 128 32=41186330251426 :=
  step p2305k24 (by decide +kernel : part f2305 128 24 8=22270351721994)

private theorem p2305k40 : fixed f2305 128 40=67603242417567 :=
  step p2305k32 (by decide +kernel : part f2305 128 32 8=26416912166141)

private theorem p2305k48 : fixed f2305 128 48=95792787331895 :=
  step p2305k40 (by decide +kernel : part f2305 128 40 8=28189544914328)

private theorem p2305k56 : fixed f2305 128 56=128232344530078 :=
  step p2305k48 (by decide +kernel : part f2305 128 48 8=32439557198183)

private theorem p2305k64 : fixed f2305 128 64=176223945076478 :=
  step p2305k56 (by decide +kernel : part f2305 128 56 8=47991600546400)

private theorem p2305k72 : fixed f2305 128 72=210008564961162 :=
  step p2305k64 (by decide +kernel : part f2305 128 64 8=33784619884684)

private theorem p2305k80 : fixed f2305 128 80=219495387287704 :=
  step p2305k72 (by decide +kernel : part f2305 128 72 8=9486822326542)

private theorem p2305k88 : fixed f2305 128 88=223633575126736 :=
  step p2305k80 (by decide +kernel : part f2305 128 80 8=4138187839032)

private theorem p2305k95 : fixed f2305 128 95=228724923223158 :=
  step p2305k88 (by decide +kernel : part f2305 128 88 7=5091348096422)

theorem n2305 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (539/1000)) 128 95=228724923223158 := f2305_eq ▸ p2305k95

private def f2306 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (32655703520822767) 200000000000000), (Rat.mk' (8427) 32), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2306_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (539/1000)=f2306 := by decide +kernel

private theorem p2306k8 : fixed f2306 64 8=311469825856 :=
  step (rfl : fixed f2306 64 0=0) (by decide +kernel : part f2306 64 0 8=311469825856)

private theorem p2306k16 : fixed f2306 64 16=2319865982099 :=
  step p2306k8 (by decide +kernel : part f2306 64 8 8=2008396156243)

private theorem p2306k24 : fixed f2306 64 24=4902121397446 :=
  step p2306k16 (by decide +kernel : part f2306 64 16 8=2582255415347)

private theorem p2306k32 : fixed f2306 64 32=8357322996080 :=
  step p2306k24 (by decide +kernel : part f2306 64 24 8=3455201598634)

private theorem p2306k40 : fixed f2306 64 40=9940507965743 :=
  step p2306k32 (by decide +kernel : part f2306 64 32 8=1583184969663)

private theorem p2306k48 : fixed f2306 64 48=10216278762450 :=
  step p2306k40 (by decide +kernel : part f2306 64 40 8=275770796707)

theorem n2306 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (539/1000)) 64 48=10216278762450 := f2306_eq ▸ p2306k48

private def f2314 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (7092423357194155851) 62500000000000000), (Rat.mk' (14045) 64), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2314_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(5/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)=f2314 := by decide +kernel

private theorem p2314k8 : fixed f2314 128 8=385844037994 :=
  step (rfl : fixed f2314 128 0=0) (by decide +kernel : part f2314 128 0 8=385844037994)

private theorem p2314k16 : fixed f2314 128 16=5075396806919 :=
  step p2314k8 (by decide +kernel : part f2314 128 8 8=4689552768925)

private theorem p2314k24 : fixed f2314 128 24=18909075572674 :=
  step p2314k16 (by decide +kernel : part f2314 128 16 8=13833678765755)

private theorem p2314k32 : fixed f2314 128 32=40818197598988 :=
  step p2314k24 (by decide +kernel : part f2314 128 24 8=21909122026314)

private theorem p2314k40 : fixed f2314 128 40=65739056056414 :=
  step p2314k32 (by decide +kernel : part f2314 128 32 8=24920858457426)

private theorem p2314k48 : fixed f2314 128 48=90087982324504 :=
  step p2314k40 (by decide +kernel : part f2314 128 40 8=24348926268090)

private theorem p2314k56 : fixed f2314 128 56=113959028838748 :=
  step p2314k48 (by decide +kernel : part f2314 128 48 8=23871046514244)

private theorem p2314k64 : fixed f2314 128 64=141537742797386 :=
  step p2314k56 (by decide +kernel : part f2314 128 56 8=27578713958638)

private theorem p2314k72 : fixed f2314 128 72=184177348275127 :=
  step p2314k64 (by decide +kernel : part f2314 128 64 8=42639605477741)

private theorem p2314k80 : fixed f2314 128 80=210664947378256 :=
  step p2314k72 (by decide +kernel : part f2314 128 72 8=26487599103129)

private theorem p2314k84 : fixed f2314 128 84=217740557643076 :=
  step p2314k80 (by decide +kernel : part f2314 128 80 4=7075610264820)

theorem n2314 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(5/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2547/5000)) 128 84=217740557643076 := f2314_eq ▸ p2314k84

end Borcea.HighDrift.Light.Remaining299
