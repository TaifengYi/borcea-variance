import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box76 : Box := ⟨2,(29/10),(47/5),(23/100)⟩
private theorem p76k0 : partialSum (adjPanel box76) 8 = (26362627/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(26362627/1280000000)) (rfl : partialSum (adjPanel box76) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p76k1 : partialSum (adjPanel box76) 16 = (11088207/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(26362627/1280000000)) (t:=(3634801/160000000)) p76k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k2 : partialSum (adjPanel box76) 24 = (32615441/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(11088207/256000000)) (t:=(9789847/1280000000)) p76k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k3 : partialSum (adjPanel box76) 32 = (34608489/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(32615441/640000000)) (t:=(249131/80000000)) p76k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k4 : partialSum (adjPanel box76) 40 = (73896953/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(34608489/640000000)) (t:=(187199/51200000)) p76k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k5 : partialSum (adjPanel box76) 48 = (53865237/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(73896953/1280000000)) (t:=(33833521/1280000000)) p76k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k6 : partialSum (adjPanel box76) 56 = (132400609/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(53865237/640000000)) (t:=(4934027/256000000)) p76k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k7 : partialSum (adjPanel box76) 64 = (142856623/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(132400609/1280000000)) (t:=(5228007/640000000)) p76k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k8 : partialSum (adjPanel box76) 72 = (73266529/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(142856623/1280000000)) (t:=(735287/256000000)) p76k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k9 : partialSum (adjPanel box76) 80 = (73977723/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(73266529/640000000)) (t:=(355597/320000000)) p76k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k10 : partialSum (adjPanel box76) 88 = (145131/1250000) :=
  (append_part (offset:=80) (length:=8) (s:=(73977723/640000000)) (t:=(329349/640000000)) p76k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k11 : partialSum (adjPanel box76) 96 = (9309287/80000000) :=
  (append_part (offset:=88) (length:=8) (s:=(145131/1250000)) (t:=(20903/80000000)) p76k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k12 : partialSum (adjPanel box76) 104 = (149196933/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(9309287/80000000)) (t:=(248341/1280000000)) p76k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k13 : partialSum (adjPanel box76) 112 = (29897563/256000000) :=
  (append_part (offset:=104) (length:=8) (s:=(149196933/1280000000)) (t:=(145441/640000000)) p76k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k14 : partialSum (adjPanel box76) 120 = (37456379/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(29897563/256000000)) (t:=(337701/1280000000)) p76k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k15 : partialSum (adjPanel box76) 128 = (30042557/256000000) :=
  (append_part (offset:=120) (length:=8) (s:=(37456379/320000000)) (t:=(387269/1280000000)) p76k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k16 : partialSum (adjPanel box76) 136 = (6026131/51200000) :=
  (append_part (offset:=128) (length:=8) (s:=(30042557/256000000)) (t:=(44049/128000000)) p76k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k17 : partialSum (adjPanel box76) 144 = (9446901/80000000) :=
  (append_part (offset:=136) (length:=8) (s:=(6026131/51200000)) (t:=(497141/1280000000)) p76k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k18 : partialSum (adjPanel box76) 152 = (151707929/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(9446901/80000000)) (t:=(557513/1280000000)) p76k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p76k19 : partialSum (adjPanel box76) 160 = (76164631/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(151707929/1280000000)) (t:=(621333/1280000000)) p76k18 (by decide +kernel)).trans (by decide +kernel)

theorem price76 : AdjointPrice (9/500) (1/20) box76 0 (9/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box76) = (76164631/640000000) from p76k19]
  decide +kernel

def box77 : Box := ⟨2,(29/10),(47/5),(1/4)⟩
private theorem p77k0 : partialSum (dirPanel box77) 8 = (54257227/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(54257227/320000000)) (rfl : partialSum (dirPanel box77) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p77k1 : partialSum (dirPanel box77) 16 = (156836751/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(54257227/320000000)) (t:=(48322297/640000000)) p77k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k2 : partialSum (dirPanel box77) 24 = (332997613/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(156836751/640000000)) (t:=(19324111/1280000000)) p77k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k3 : partialSum (dirPanel box77) 32 = (338706641/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(332997613/1280000000)) (t:=(1427257/320000000)) p77k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k4 : partialSum (dirPanel box77) 40 = (172166241/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(338706641/1280000000)) (t:=(5625841/1280000000)) p77k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k5 : partialSum (dirPanel box77) 48 = (372567047/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(172166241/640000000)) (t:=(5646913/256000000)) p77k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k6 : partialSum (dirPanel box77) 56 = (96852251/320000000) :=
  (append_part (offset:=48) (length:=8) (s:=(372567047/1280000000)) (t:=(14841957/1280000000)) p77k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k7 : partialSum (dirPanel box77) 64 = (2454909/8000000) :=
  (append_part (offset:=56) (length:=8) (s:=(96852251/320000000)) (t:=(1344109/320000000)) p77k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k8 : partialSum (dirPanel box77) 72 = (7888611/25600000) :=
  (append_part (offset:=64) (length:=8) (s:=(2454909/8000000)) (t:=(164511/128000000)) p77k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k9 : partialSum (dirPanel box77) 80 = (78998583/256000000) :=
  (append_part (offset:=72) (length:=8) (s:=(7888611/25600000)) (t:=(112473/256000000)) p77k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k10 : partialSum (dirPanel box77) 88 = (3952257/12800000) :=
  (append_part (offset:=80) (length:=8) (s:=(78998583/256000000)) (t:=(46557/256000000)) p77k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k11 : partialSum (dirPanel box77) 96 = (79066533/256000000) :=
  (append_part (offset:=88) (length:=8) (s:=(3952257/12800000)) (t:=(21393/256000000)) p77k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k12 : partialSum (dirPanel box77) 104 = (79080933/256000000) :=
  (append_part (offset:=96) (length:=8) (s:=(79066533/256000000)) (t:=(9/160000)) p77k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k13 : partialSum (dirPanel box77) 112 = (15819297/51200000) :=
  (append_part (offset:=104) (length:=8) (s:=(79080933/256000000)) (t:=(243/4000000)) p77k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k14 : partialSum (dirPanel box77) 120 = (79113189/256000000) :=
  (append_part (offset:=112) (length:=8) (s:=(15819297/51200000)) (t:=(261/4000000)) p77k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k15 : partialSum (dirPanel box77) 128 = (15826209/51200000) :=
  (append_part (offset:=120) (length:=8) (s:=(79113189/256000000)) (t:=(279/4000000)) p77k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k16 : partialSum (dirPanel box77) 136 = (79150053/256000000) :=
  (append_part (offset:=128) (length:=8) (s:=(15826209/51200000)) (t:=(297/4000000)) p77k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k17 : partialSum (dirPanel box77) 144 = (79170213/256000000) :=
  (append_part (offset:=136) (length:=8) (s:=(79150053/256000000)) (t:=(63/800000)) p77k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k18 : partialSum (dirPanel box77) 152 = (3167661/10240000) :=
  (append_part (offset:=144) (length:=8) (s:=(79170213/256000000)) (t:=(333/4000000)) p77k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p77k19 : partialSum (dirPanel box77) 160 = (79213989/256000000) :=
  (append_part (offset:=152) (length:=8) (s:=(3167661/10240000)) (t:=(351/4000000)) p77k18 (by decide +kernel)).trans (by decide +kernel)

theorem price77 : DirectPrice (9/500) (1/20) box77 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box77) = (79213989/256000000) from p77k19]
  decide +kernel

def box78 : Box := ⟨2,(29/10),(39/2),(467/1000)⟩
private theorem p78k0 : partialSum (dirPanel box78) 8 = (222185349/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(222185349/1280000000)) (rfl : partialSum (dirPanel box78) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p78k1 : partialSum (dirPanel box78) 16 = (344841703/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(222185349/1280000000)) (t:=(61328177/640000000)) p78k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k2 : partialSum (dirPanel box78) 24 = (190088639/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(344841703/1280000000)) (t:=(1413423/51200000)) p78k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k3 : partialSum (dirPanel box78) 32 = (12255359/40000000) :=
  (append_part (offset:=24) (length:=8) (s:=(190088639/640000000)) (t:=(1199421/128000000)) p78k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k4 : partialSum (dirPanel box78) 40 = (398307283/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(12255359/40000000)) (t:=(1227159/256000000)) p78k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k5 : partialSum (dirPanel box78) 48 = (25198539/80000000) :=
  (append_part (offset:=40) (length:=8) (s:=(398307283/1280000000)) (t:=(4869341/1280000000)) p78k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k6 : partialSum (dirPanel box78) 56 = (404714081/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(25198539/80000000)) (t:=(1537457/1280000000)) p78k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k7 : partialSum (dirPanel box78) 64 = (202527231/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(404714081/1280000000)) (t:=(340381/1280000000)) p78k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k8 : partialSum (dirPanel box78) 72 = (202575137/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(202527231/640000000)) (t:=(23953/320000000)) p78k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k9 : partialSum (dirPanel box78) 80 = (405186013/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(202575137/640000000)) (t:=(35739/1280000000)) p78k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k10 : partialSum (dirPanel box78) 88 = (405215939/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(405186013/1280000000)) (t:=(14963/640000000)) p78k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k11 : partialSum (dirPanel box78) 96 = (405252769/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(405215939/1280000000)) (t:=(3683/128000000)) p78k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k12 : partialSum (dirPanel box78) 104 = (405298409/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(405252769/1280000000)) (t:=(1141/32000000)) p78k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k13 : partialSum (dirPanel box78) 112 = (202678069/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(405298409/1280000000)) (t:=(57729/1280000000)) p78k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k14 : partialSum (dirPanel box78) 120 = (202715463/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(202678069/640000000)) (t:=(18697/320000000)) p78k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k15 : partialSum (dirPanel box78) 128 = (202760103/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(202715463/640000000)) (t:=(279/4000000)) p78k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k16 : partialSum (dirPanel box78) 136 = (202807623/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(202760103/640000000)) (t:=(297/4000000)) p78k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k17 : partialSum (dirPanel box78) 144 = (202858023/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(202807623/640000000)) (t:=(63/800000)) p78k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k18 : partialSum (dirPanel box78) 152 = (202911303/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(202858023/640000000)) (t:=(333/4000000)) p78k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p78k19 : partialSum (dirPanel box78) 160 = (202967463/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(202911303/640000000)) (t:=(351/4000000)) p78k18 (by decide +kernel)).trans (by decide +kernel)

theorem price78 : DirectPrice (9/500) (1/20) box78 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box78) = (202967463/640000000) from p78k19]
  decide +kernel

def box79 : Box := ⟨2,(29/10),(94/5),(501/1000)⟩
private theorem p79k0 : partialSum (dirPanel box79) 8 = (225196451/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(225196451/1280000000)) (rfl : partialSum (dirPanel box79) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p79k1 : partialSum (dirPanel box79) 16 = (357939473/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(225196451/1280000000)) (t:=(66371511/640000000)) p79k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k2 : partialSum (dirPanel box79) 24 = (401802423/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(357939473/1280000000)) (t:=(877259/25600000)) p79k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k3 : partialSum (dirPanel box79) 32 = (419817623/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(401802423/1280000000)) (t:=(22519/1600000)) p79k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k4 : partialSum (dirPanel box79) 40 = (215838891/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(419817623/1280000000)) (t:=(11860159/1280000000)) p79k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k5 : partialSum (dirPanel box79) 48 = (439710069/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(215838891/640000000)) (t:=(8032287/1280000000)) p79k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k6 : partialSum (dirPanel box79) 56 = (13792937/40000000) :=
  (append_part (offset:=48) (length:=8) (s:=(439710069/1280000000)) (t:=(332783/256000000)) p79k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k7 : partialSum (dirPanel box79) 64 = (4417497/12800000) :=
  (append_part (offset:=56) (length:=8) (s:=(13792937/40000000)) (t:=(93929/320000000)) p79k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k8 : partialSum (dirPanel box79) 72 = (220927679/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(4417497/12800000)) (t:=(52829/640000000)) p79k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k9 : partialSum (dirPanel box79) 80 = (55237303/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(220927679/640000000)) (t:=(21533/640000000)) p79k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k10 : partialSum (dirPanel box79) 88 = (220964853/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(55237303/160000000)) (t:=(15641/640000000)) p79k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k11 : partialSum (dirPanel box79) 96 = (220984377/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(220964853/640000000)) (t:=(4881/160000000)) p79k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k12 : partialSum (dirPanel box79) 104 = (110504501/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(220984377/640000000)) (t:=(197/5120000)) p79k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k13 : partialSum (dirPanel box79) 112 = (442081369/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(110504501/320000000)) (t:=(12673/256000000)) p79k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k14 : partialSum (dirPanel box79) 120 = (442162619/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(442081369/1280000000)) (t:=(13/204800)) p79k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k15 : partialSum (dirPanel box79) 128 = (442251899/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(442162619/1280000000)) (t:=(279/4000000)) p79k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k16 : partialSum (dirPanel box79) 136 = (442346939/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(442251899/1280000000)) (t:=(297/4000000)) p79k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k17 : partialSum (dirPanel box79) 144 = (442447739/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(442346939/1280000000)) (t:=(63/800000)) p79k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k18 : partialSum (dirPanel box79) 152 = (442554299/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(442447739/1280000000)) (t:=(333/4000000)) p79k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p79k19 : partialSum (dirPanel box79) 160 = (442666619/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(442554299/1280000000)) (t:=(351/4000000)) p79k18 (by decide +kernel)).trans (by decide +kernel)

theorem price79 : DirectPrice (9/500) (1/20) box79 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box79) = (442666619/1280000000) from p79k19]
  decide +kernel

def box80 : Box := ⟨2,(29/10),(47/5),(2/5)⟩
private theorem p80k0 : partialSum (dirPanel box80) 8 = (113392601/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(113392601/640000000)) (rfl : partialSum (dirPanel box80) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p80k1 : partialSum (dirPanel box80) 16 = (353703589/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(113392601/640000000)) (t:=(126918387/1280000000)) p80k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k2 : partialSum (dirPanel box80) 24 = (395687923/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(353703589/1280000000)) (t:=(20992167/640000000)) p80k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k3 : partialSum (dirPanel box80) 32 = (16888597/51200000) :=
  (append_part (offset:=24) (length:=8) (s:=(395687923/1280000000)) (t:=(13263501/640000000)) p80k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k4 : partialSum (dirPanel box80) 40 = (244976201/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(16888597/51200000)) (t:=(67737477/1280000000)) p80k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k5 : partialSum (dirPanel box80) 48 = (267619567/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(244976201/640000000)) (t:=(11321683/320000000)) p80k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k6 : partialSum (dirPanel box80) 56 = (550081091/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(267619567/640000000)) (t:=(14841957/1280000000)) p80k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k7 : partialSum (dirPanel box80) 64 = (555457527/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(550081091/1280000000)) (t:=(1344109/320000000)) p80k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k8 : partialSum (dirPanel box80) 72 = (557102637/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(555457527/1280000000)) (t:=(164511/128000000)) p80k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k9 : partialSum (dirPanel box80) 80 = (278832501/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(557102637/1280000000)) (t:=(112473/256000000)) p80k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k10 : partialSum (dirPanel box80) 88 = (557897787/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(278832501/640000000)) (t:=(46557/256000000)) p80k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k11 : partialSum (dirPanel box80) 96 = (34875297/80000000) :=
  (append_part (offset:=88) (length:=8) (s:=(557897787/1280000000)) (t:=(21393/256000000)) p80k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k12 : partialSum (dirPanel box80) 104 = (34879797/80000000) :=
  (append_part (offset:=96) (length:=8) (s:=(34875297/80000000)) (t:=(9/160000)) p80k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k13 : partialSum (dirPanel box80) 112 = (34884657/80000000) :=
  (append_part (offset:=104) (length:=8) (s:=(34879797/80000000)) (t:=(243/4000000)) p80k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k14 : partialSum (dirPanel box80) 120 = (34889877/80000000) :=
  (append_part (offset:=112) (length:=8) (s:=(34884657/80000000)) (t:=(261/4000000)) p80k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k15 : partialSum (dirPanel box80) 128 = (34895457/80000000) :=
  (append_part (offset:=120) (length:=8) (s:=(34889877/80000000)) (t:=(279/4000000)) p80k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k16 : partialSum (dirPanel box80) 136 = (34901397/80000000) :=
  (append_part (offset:=128) (length:=8) (s:=(34895457/80000000)) (t:=(297/4000000)) p80k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k17 : partialSum (dirPanel box80) 144 = (34907697/80000000) :=
  (append_part (offset:=136) (length:=8) (s:=(34901397/80000000)) (t:=(63/800000)) p80k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k18 : partialSum (dirPanel box80) 152 = (34914357/80000000) :=
  (append_part (offset:=144) (length:=8) (s:=(34907697/80000000)) (t:=(333/4000000)) p80k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p80k19 : partialSum (dirPanel box80) 160 = (34921377/80000000) :=
  (append_part (offset:=152) (length:=8) (s:=(34914357/80000000)) (t:=(351/4000000)) p80k18 (by decide +kernel)).trans (by decide +kernel)

theorem price80 : DirectPrice (9/500) (1/20) box80 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box80) = (34921377/80000000) from p80k19]
  decide +kernel

def box81 : Box := ⟨2,(29/10),(73/5),(667/1000)⟩
private theorem p81k0 : partialSum (dirPanel box81) 8 = (24532821/128000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(24532821/128000000)) (rfl : partialSum (dirPanel box81) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p81k1 : partialSum (dirPanel box81) 16 = (449492403/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(24532821/128000000)) (t:=(204164193/1280000000)) p81k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k2 : partialSum (dirPanel box81) 24 = (74116263/160000000) :=
  (append_part (offset:=16) (length:=8) (s:=(449492403/1280000000)) (t:=(143437701/1280000000)) p81k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k3 : partialSum (dirPanel box81) 32 = (7605407/12800000) :=
  (append_part (offset:=24) (length:=8) (s:=(74116263/160000000)) (t:=(41902649/320000000)) p81k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k4 : partialSum (dirPanel box81) 40 = (413310941/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(7605407/12800000)) (t:=(33040591/640000000)) p81k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k5 : partialSum (dirPanel box81) 48 = (210170683/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(413310941/640000000)) (t:=(281217/25600000)) p81k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k6 : partialSum (dirPanel box81) 56 = (421892019/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(210170683/320000000)) (t:=(1550653/640000000)) p81k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k7 : partialSum (dirPanel box81) 64 = (844576449/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(421892019/640000000)) (t:=(792411/1280000000)) p81k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k8 : partialSum (dirPanel box81) 72 = (33792821/51200000) :=
  (append_part (offset:=64) (length:=8) (s:=(844576449/1280000000)) (t:=(61019/320000000)) p81k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k9 : partialSum (dirPanel box81) 80 = (422460347/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(33792821/51200000)) (t:=(100169/1280000000)) p81k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k10 : partialSum (dirPanel box81) 88 = (168995099/256000000) :=
  (append_part (offset:=80) (length:=8) (s:=(422460347/640000000)) (t:=(54801/1280000000)) p81k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k11 : partialSum (dirPanel box81) 96 = (422520601/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(168995099/256000000)) (t:=(65707/1280000000)) p81k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k12 : partialSum (dirPanel box81) 104 = (422556601/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(422520601/640000000)) (t:=(9/160000)) p81k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k13 : partialSum (dirPanel box81) 112 = (422595481/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(422556601/640000000)) (t:=(243/4000000)) p81k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k14 : partialSum (dirPanel box81) 120 = (422637241/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(422595481/640000000)) (t:=(261/4000000)) p81k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k15 : partialSum (dirPanel box81) 128 = (422681881/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(422637241/640000000)) (t:=(279/4000000)) p81k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k16 : partialSum (dirPanel box81) 136 = (422729401/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(422681881/640000000)) (t:=(297/4000000)) p81k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k17 : partialSum (dirPanel box81) 144 = (422779801/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(422729401/640000000)) (t:=(63/800000)) p81k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k18 : partialSum (dirPanel box81) 152 = (422833081/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(422779801/640000000)) (t:=(333/4000000)) p81k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p81k19 : partialSum (dirPanel box81) 160 = (422889241/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(422833081/640000000)) (t:=(351/4000000)) p81k18 (by decide +kernel)).trans (by decide +kernel)

theorem price81 : DirectPrice (9/500) (1/20) box81 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box81) = (422889241/640000000) from p81k19]
  decide +kernel

def box82 : Box := ⟨2,(89/40),(121/10),(92/125)⟩
private theorem p82k0 : partialSum (dirPanel box82) 8 = (256088493/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(256088493/1280000000)) (rfl : partialSum (dirPanel box82) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p82k1 : partialSum (dirPanel box82) 16 = (25456281/64000000) :=
  (append_part (offset:=8) (length:=8) (s:=(256088493/1280000000)) (t:=(253037127/1280000000)) p82k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k2 : partialSum (dirPanel box82) 24 = (776777007/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(25456281/64000000)) (t:=(267651387/1280000000)) p82k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k3 : partialSum (dirPanel box82) 32 = (107967833/128000000) :=
  (append_part (offset:=24) (length:=8) (s:=(776777007/1280000000)) (t:=(302901323/1280000000)) p82k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k4 : partialSum (dirPanel box82) 40 = (584563187/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(107967833/128000000)) (t:=(22362011/320000000)) p82k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k5 : partialSum (dirPanel box82) 48 = (1190897131/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(584563187/640000000)) (t:=(21770757/1280000000)) p82k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k6 : partialSum (dirPanel box82) 56 = (598192433/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1190897131/1280000000)) (t:=(1097547/256000000)) p82k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k7 : partialSum (dirPanel box82) 64 = (1197981649/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(598192433/640000000)) (t:=(1596783/1280000000)) p82k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k8 : partialSum (dirPanel box82) 72 = (239709891/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1197981649/1280000000)) (t:=(283903/640000000)) p82k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k9 : partialSum (dirPanel box82) 80 = (1198793567/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(239709891/256000000)) (t:=(15257/80000000)) p82k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k10 : partialSum (dirPanel box82) 88 = (4683227/5000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1198793567/1280000000)) (t:=(22509/256000000)) p82k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k11 : partialSum (dirPanel box82) 96 = (18733943/20000000) :=
  (append_part (offset:=88) (length:=8) (s:=(4683227/5000000)) (t:=(207/4000000)) p82k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k12 : partialSum (dirPanel box82) 104 = (4683767/5000000) :=
  (append_part (offset:=96) (length:=8) (s:=(18733943/20000000)) (t:=(9/160000)) p82k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k13 : partialSum (dirPanel box82) 112 = (18736283/20000000) :=
  (append_part (offset:=104) (length:=8) (s:=(4683767/5000000)) (t:=(243/4000000)) p82k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k14 : partialSum (dirPanel box82) 120 = (4684397/5000000) :=
  (append_part (offset:=112) (length:=8) (s:=(18736283/20000000)) (t:=(261/4000000)) p82k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k15 : partialSum (dirPanel box82) 128 = (18738983/20000000) :=
  (append_part (offset:=120) (length:=8) (s:=(4684397/5000000)) (t:=(279/4000000)) p82k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k16 : partialSum (dirPanel box82) 136 = (4685117/5000000) :=
  (append_part (offset:=128) (length:=8) (s:=(18738983/20000000)) (t:=(297/4000000)) p82k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k17 : partialSum (dirPanel box82) 144 = (18742043/20000000) :=
  (append_part (offset:=136) (length:=8) (s:=(4685117/5000000)) (t:=(63/800000)) p82k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k18 : partialSum (dirPanel box82) 152 = (4685927/5000000) :=
  (append_part (offset:=144) (length:=8) (s:=(18742043/20000000)) (t:=(333/4000000)) p82k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p82k19 : partialSum (dirPanel box82) 160 = (18745463/20000000) :=
  (append_part (offset:=152) (length:=8) (s:=(4685927/5000000)) (t:=(351/4000000)) p82k18 (by decide +kernel)).trans (by decide +kernel)

theorem price82 : DirectPrice (9/500) (1/20) box82 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box82) = (18745463/20000000) from p82k19]
  decide +kernel

def box83 : Box := ⟨(89/40),(49/20),(119/10),(801/1000)⟩
private theorem p83k0 : partialSum (dirPanel box83) 8 = (235947791/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(235947791/1280000000)) (rfl : partialSum (dirPanel box83) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p83k1 : partialSum (dirPanel box83) 16 = (226464473/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(235947791/1280000000)) (t:=(43396231/256000000)) p83k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k2 : partialSum (dirPanel box83) 24 = (139326537/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(226464473/640000000)) (t:=(243703739/1280000000)) p83k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k3 : partialSum (dirPanel box83) 32 = (501885527/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(139326537/256000000)) (t:=(307138369/1280000000)) p83k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k4 : partialSum (dirPanel box83) 40 = (547943779/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(501885527/640000000)) (t:=(11514563/160000000)) p83k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k5 : partialSum (dirPanel box83) 48 = (279652471/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(547943779/640000000)) (t:=(11361163/640000000)) p83k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k6 : partialSum (dirPanel box83) 56 = (112441401/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(279652471/320000000)) (t:=(2902063/640000000)) p83k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k7 : partialSum (dirPanel box83) 64 = (281532311/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(112441401/128000000)) (t:=(857617/640000000)) p83k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k8 : partialSum (dirPanel box83) 72 = (1126752937/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(281532311/320000000)) (t:=(623693/1280000000)) p83k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k9 : partialSum (dirPanel box83) 80 = (1127021427/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(1126752937/1280000000)) (t:=(26849/128000000)) p83k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k10 : partialSum (dirPanel box83) 88 = (281783493/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1127021427/1280000000)) (t:=(22509/256000000)) p83k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k11 : partialSum (dirPanel box83) 96 = (281800053/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(281783493/320000000)) (t:=(207/4000000)) p83k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k12 : partialSum (dirPanel box83) 104 = (281818053/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(281800053/320000000)) (t:=(9/160000)) p83k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k13 : partialSum (dirPanel box83) 112 = (281837493/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(281818053/320000000)) (t:=(243/4000000)) p83k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k14 : partialSum (dirPanel box83) 120 = (281858373/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(281837493/320000000)) (t:=(261/4000000)) p83k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k15 : partialSum (dirPanel box83) 128 = (281880693/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(281858373/320000000)) (t:=(279/4000000)) p83k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k16 : partialSum (dirPanel box83) 136 = (281904453/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(281880693/320000000)) (t:=(297/4000000)) p83k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k17 : partialSum (dirPanel box83) 144 = (281929653/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(281904453/320000000)) (t:=(63/800000)) p83k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k18 : partialSum (dirPanel box83) 152 = (281956293/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(281929653/320000000)) (t:=(333/4000000)) p83k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p83k19 : partialSum (dirPanel box83) 160 = (281984373/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(281956293/320000000)) (t:=(351/4000000)) p83k18 (by decide +kernel)).trans (by decide +kernel)

theorem price83 : DirectPrice (9/500) (1/20) box83 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box83) = (281984373/320000000) from p83k19]
  decide +kernel

def box84 : Box := ⟨(49/20),(29/10),(58/5),(801/1000)⟩
private theorem p84k0 : partialSum (dirPanel box84) 8 = (211729569/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(211729569/1280000000)) (rfl : partialSum (dirPanel box84) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p84k1 : partialSum (dirPanel box84) 16 = (371206797/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(211729569/1280000000)) (t:=(39869307/320000000)) p84k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k2 : partialSum (dirPanel box84) 24 = (64430107/160000000) :=
  (append_part (offset:=16) (length:=8) (s:=(371206797/1280000000)) (t:=(144234059/1280000000)) p84k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k3 : partialSum (dirPanel box84) 32 = (765429137/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(64430107/160000000)) (t:=(249988281/1280000000)) p84k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k4 : partialSum (dirPanel box84) 40 = (861873413/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(765429137/1280000000)) (t:=(24111069/320000000)) p84k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k5 : partialSum (dirPanel box84) 48 = (177231919/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(861873413/1280000000)) (t:=(12143091/640000000)) p84k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k6 : partialSum (dirPanel box84) 56 = (111562527/160000000) :=
  (append_part (offset:=48) (length:=8) (s:=(177231919/256000000)) (t:=(6340621/1280000000)) p84k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k7 : partialSum (dirPanel box84) 64 = (223605087/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(111562527/160000000)) (t:=(480033/320000000)) p84k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k8 : partialSum (dirPanel box84) 72 = (179027691/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(223605087/320000000)) (t:=(718107/1280000000)) p84k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k9 : partialSum (dirPanel box84) 80 = (179084643/256000000) :=
  (append_part (offset:=72) (length:=8) (s:=(179027691/256000000)) (t:=(7119/32000000)) p84k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k10 : partialSum (dirPanel box84) 88 = (5597193/8000000) :=
  (append_part (offset:=80) (length:=8) (s:=(179084643/256000000)) (t:=(25533/256000000)) p84k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k11 : partialSum (dirPanel box84) 96 = (5597607/8000000) :=
  (append_part (offset:=88) (length:=8) (s:=(5597193/8000000)) (t:=(207/4000000)) p84k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k12 : partialSum (dirPanel box84) 104 = (5598057/8000000) :=
  (append_part (offset:=96) (length:=8) (s:=(5597607/8000000)) (t:=(9/160000)) p84k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k13 : partialSum (dirPanel box84) 112 = (5598543/8000000) :=
  (append_part (offset:=104) (length:=8) (s:=(5598057/8000000)) (t:=(243/4000000)) p84k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k14 : partialSum (dirPanel box84) 120 = (1119813/1600000) :=
  (append_part (offset:=112) (length:=8) (s:=(5598543/8000000)) (t:=(261/4000000)) p84k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k15 : partialSum (dirPanel box84) 128 = (5599623/8000000) :=
  (append_part (offset:=120) (length:=8) (s:=(1119813/1600000)) (t:=(279/4000000)) p84k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k16 : partialSum (dirPanel box84) 136 = (5600217/8000000) :=
  (append_part (offset:=128) (length:=8) (s:=(5599623/8000000)) (t:=(297/4000000)) p84k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k17 : partialSum (dirPanel box84) 144 = (5600847/8000000) :=
  (append_part (offset:=136) (length:=8) (s:=(5600217/8000000)) (t:=(63/800000)) p84k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k18 : partialSum (dirPanel box84) 152 = (5601513/8000000) :=
  (append_part (offset:=144) (length:=8) (s:=(5600847/8000000)) (t:=(333/4000000)) p84k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p84k19 : partialSum (dirPanel box84) 160 = (1120443/1600000) :=
  (append_part (offset:=152) (length:=8) (s:=(5601513/8000000)) (t:=(351/4000000)) p84k18 (by decide +kernel)).trans (by decide +kernel)

theorem price84 : DirectPrice (9/500) (1/20) box84 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box84) = (1120443/1600000) from p84k19]
  decide +kernel

def box85 : Box := ⟨2,(49/20),(117/10),(359/500)⟩
private theorem p85k0 : partialSum (dirPanel box85) 8 = (127275401/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(127275401/640000000)) (rfl : partialSum (dirPanel box85) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p85k1 : partialSum (dirPanel box85) 16 = (249533677/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(127275401/640000000)) (t:=(30564569/160000000)) p85k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k2 : partialSum (dirPanel box85) 24 = (3721923/6400000) :=
  (append_part (offset:=16) (length:=8) (s:=(249533677/640000000)) (t:=(122658623/640000000)) p85k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k3 : partialSum (dirPanel box85) 32 = (130585503/160000000) :=
  (append_part (offset:=24) (length:=8) (s:=(3721923/6400000)) (t:=(9384357/40000000)) p85k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k4 : partialSum (dirPanel box85) 40 = (1139638061/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(130585503/160000000)) (t:=(94954037/1280000000)) p85k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k5 : partialSum (dirPanel box85) 48 = (290844887/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1139638061/1280000000)) (t:=(23741487/1280000000)) p85k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k6 : partialSum (dirPanel box85) 56 = (1169530551/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(290844887/320000000)) (t:=(6151003/1280000000)) p85k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k7 : partialSum (dirPanel box85) 64 = (73210979/80000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1169530551/1280000000)) (t:=(1845113/1280000000)) p85k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k8 : partialSum (dirPanel box85) 72 = (586028561/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(73210979/80000000)) (t:=(340729/640000000)) p85k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k9 : partialSum (dirPanel box85) 80 = (586170941/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(586028561/640000000)) (t:=(7119/32000000)) p85k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k10 : partialSum (dirPanel box85) 88 = (293115553/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(586170941/640000000)) (t:=(12033/128000000)) p85k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k11 : partialSum (dirPanel box85) 96 = (293132113/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(293115553/320000000)) (t:=(207/4000000)) p85k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k12 : partialSum (dirPanel box85) 104 = (293150113/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(293132113/320000000)) (t:=(9/160000)) p85k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k13 : partialSum (dirPanel box85) 112 = (293169553/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(293150113/320000000)) (t:=(243/4000000)) p85k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k14 : partialSum (dirPanel box85) 120 = (293190433/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(293169553/320000000)) (t:=(261/4000000)) p85k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k15 : partialSum (dirPanel box85) 128 = (293212753/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(293190433/320000000)) (t:=(279/4000000)) p85k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k16 : partialSum (dirPanel box85) 136 = (293236513/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(293212753/320000000)) (t:=(297/4000000)) p85k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k17 : partialSum (dirPanel box85) 144 = (293261713/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(293236513/320000000)) (t:=(63/800000)) p85k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k18 : partialSum (dirPanel box85) 152 = (293288353/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(293261713/320000000)) (t:=(333/4000000)) p85k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p85k19 : partialSum (dirPanel box85) 160 = (293316433/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(293288353/320000000)) (t:=(351/4000000)) p85k18 (by decide +kernel)).trans (by decide +kernel)

theorem price85 : DirectPrice (9/500) (1/20) box85 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box85) = (293316433/320000000) from p85k19]
  decide +kernel

def box86 : Box := ⟨2,(49/20),(61/5),(653/1000)⟩
private theorem p86k0 : partialSum (dirPanel box86) 8 = (49279149/256000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(49279149/256000000)) (rfl : partialSum (dirPanel box86) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p86k1 : partialSum (dirPanel box86) 16 = (90576959/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(49279149/256000000)) (t:=(4129781/25600000)) p86k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k2 : partialSum (dirPanel box86) 24 = (151335153/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(90576959/256000000)) (t:=(152455817/1280000000)) p86k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k3 : partialSum (dirPanel box86) 32 = (80923827/128000000) :=
  (append_part (offset:=24) (length:=8) (s:=(151335153/320000000)) (t:=(101948829/640000000)) p86k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k4 : partialSum (dirPanel box86) 40 = (448706533/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(80923827/128000000)) (t:=(22043699/320000000)) p86k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k5 : partialSum (dirPanel box86) 48 = (229684991/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(448706533/640000000)) (t:=(10663449/640000000)) p86k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k6 : partialSum (dirPanel box86) 56 = (924078563/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(229684991/320000000)) (t:=(5338599/1280000000)) p86k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k7 : partialSum (dirPanel box86) 64 = (185124893/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(924078563/1280000000)) (t:=(772951/640000000)) p86k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k8 : partialSum (dirPanel box86) 72 = (231543013/320000000) :=
  (append_part (offset:=64) (length:=8) (s:=(185124893/256000000)) (t:=(547587/1280000000)) p86k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k9 : partialSum (dirPanel box86) 80 = (115801653/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(231543013/320000000)) (t:=(60293/320000000)) p86k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k10 : partialSum (dirPanel box86) 88 = (926510829/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(115801653/160000000)) (t:=(19521/256000000)) p86k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k11 : partialSum (dirPanel box86) 96 = (926577069/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(926510829/1280000000)) (t:=(207/4000000)) p86k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k12 : partialSum (dirPanel box86) 104 = (926649069/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(926577069/1280000000)) (t:=(9/160000)) p86k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k13 : partialSum (dirPanel box86) 112 = (926726829/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(926649069/1280000000)) (t:=(243/4000000)) p86k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k14 : partialSum (dirPanel box86) 120 = (926810349/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(926726829/1280000000)) (t:=(261/4000000)) p86k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k15 : partialSum (dirPanel box86) 128 = (926899629/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(926810349/1280000000)) (t:=(279/4000000)) p86k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k16 : partialSum (dirPanel box86) 136 = (926994669/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(926899629/1280000000)) (t:=(297/4000000)) p86k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k17 : partialSum (dirPanel box86) 144 = (927095469/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(926994669/1280000000)) (t:=(63/800000)) p86k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k18 : partialSum (dirPanel box86) 152 = (927202029/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(927095469/1280000000)) (t:=(333/4000000)) p86k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p86k19 : partialSum (dirPanel box86) 160 = (927314349/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(927202029/1280000000)) (t:=(351/4000000)) p86k18 (by decide +kernel)).trans (by decide +kernel)

theorem price86 : DirectPrice (9/500) (1/20) box86 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box86) = (927314349/1280000000) from p86k19]
  decide +kernel

def box87 : Box := ⟨(49/20),(29/10),11,(867/1000)⟩
private theorem p87k0 : partialSum (dirPanel box87) 8 = (43745939/256000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(43745939/256000000)) (rfl : partialSum (dirPanel box87) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p87k1 : partialSum (dirPanel box87) 16 = (20446389/64000000) :=
  (append_part (offset:=8) (length:=8) (s:=(43745939/256000000)) (t:=(38039617/256000000)) p87k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k2 : partialSum (dirPanel box87) 24 = (12986043/25600000) :=
  (append_part (offset:=16) (length:=8) (s:=(20446389/64000000)) (t:=(24037437/128000000)) p87k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k3 : partialSum (dirPanel box87) 32 = (987067573/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(12986043/25600000)) (t:=(337765423/1280000000)) p87k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k4 : partialSum (dirPanel box87) 40 = (1093541157/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(987067573/1280000000)) (t:=(6654599/80000000)) p87k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k5 : partialSum (dirPanel box87) 48 = (224319119/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1093541157/1280000000)) (t:=(14027219/640000000)) p87k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k6 : partialSum (dirPanel box87) 56 = (1129281073/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(224319119/256000000)) (t:=(3842739/640000000)) p87k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k7 : partialSum (dirPanel box87) 64 = (565868497/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1129281073/1280000000)) (t:=(2455921/1280000000)) p87k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k8 : partialSum (dirPanel box87) 72 = (283169743/320000000) :=
  (append_part (offset:=64) (length:=8) (s:=(565868497/640000000)) (t:=(470989/640000000)) p87k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k9 : partialSum (dirPanel box87) 80 = (141627239/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(283169743/320000000)) (t:=(16947/64000000)) p87k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k10 : partialSum (dirPanel box87) 88 = (1133160877/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(141627239/160000000)) (t:=(28593/256000000)) p87k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k11 : partialSum (dirPanel box87) 96 = (1133227117/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(1133160877/1280000000)) (t:=(207/4000000)) p87k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k12 : partialSum (dirPanel box87) 104 = (1133299117/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(1133227117/1280000000)) (t:=(9/160000)) p87k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k13 : partialSum (dirPanel box87) 112 = (1133376877/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(1133299117/1280000000)) (t:=(243/4000000)) p87k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k14 : partialSum (dirPanel box87) 120 = (1133460397/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(1133376877/1280000000)) (t:=(261/4000000)) p87k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k15 : partialSum (dirPanel box87) 128 = (1133549677/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(1133460397/1280000000)) (t:=(279/4000000)) p87k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k16 : partialSum (dirPanel box87) 136 = (1133644717/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(1133549677/1280000000)) (t:=(297/4000000)) p87k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k17 : partialSum (dirPanel box87) 144 = (1133745517/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(1133644717/1280000000)) (t:=(63/800000)) p87k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k18 : partialSum (dirPanel box87) 152 = (1133852077/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(1133745517/1280000000)) (t:=(333/4000000)) p87k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p87k19 : partialSum (dirPanel box87) 160 = (1133964397/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(1133852077/1280000000)) (t:=(351/4000000)) p87k18 (by decide +kernel)).trans (by decide +kernel)

theorem price87 : DirectPrice (9/500) (1/20) box87 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box87) = (1133964397/1280000000) from p87k19]
  decide +kernel

def box88 : Box := ⟨(49/20),(29/10),(58/5),(813/1000)⟩
private theorem p88k0 : partialSum (dirPanel box88) 8 = (5320891/32000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(5320891/32000000)) (rfl : partialSum (dirPanel box88) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p88k1 : partialSum (dirPanel box88) 16 = (94240497/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(5320891/32000000)) (t:=(41031587/320000000)) p88k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k2 : partialSum (dirPanel box88) 24 = (266660703/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(94240497/320000000)) (t:=(78179709/640000000)) p88k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k3 : partialSum (dirPanel box88) 32 = (398312007/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(266660703/640000000)) (t:=(16456413/80000000)) p88k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k4 : partialSum (dirPanel box88) 40 = (89306829/128000000) :=
  (append_part (offset:=32) (length:=8) (s:=(398312007/640000000)) (t:=(24111069/320000000)) p88k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k5 : partialSum (dirPanel box88) 48 = (114669309/160000000) :=
  (append_part (offset:=40) (length:=8) (s:=(89306829/128000000)) (t:=(12143091/640000000)) p88k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k6 : partialSum (dirPanel box88) 56 = (923695093/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(114669309/160000000)) (t:=(6340621/1280000000)) p88k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k7 : partialSum (dirPanel box88) 64 = (37024609/51200000) :=
  (append_part (offset:=56) (length:=8) (s:=(923695093/1280000000)) (t:=(480033/320000000)) p88k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k8 : partialSum (dirPanel box88) 72 = (231583333/320000000) :=
  (append_part (offset:=64) (length:=8) (s:=(37024609/51200000)) (t:=(718107/1280000000)) p88k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k9 : partialSum (dirPanel box88) 80 = (231654523/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(231583333/320000000)) (t:=(7119/32000000)) p88k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k10 : partialSum (dirPanel box88) 88 = (926745757/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(231654523/320000000)) (t:=(25533/256000000)) p88k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k11 : partialSum (dirPanel box88) 96 = (926811997/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(926745757/1280000000)) (t:=(207/4000000)) p88k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k12 : partialSum (dirPanel box88) 104 = (926883997/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(926811997/1280000000)) (t:=(9/160000)) p88k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k13 : partialSum (dirPanel box88) 112 = (926961757/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(926883997/1280000000)) (t:=(243/4000000)) p88k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k14 : partialSum (dirPanel box88) 120 = (927045277/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(926961757/1280000000)) (t:=(261/4000000)) p88k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k15 : partialSum (dirPanel box88) 128 = (927134557/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(927045277/1280000000)) (t:=(279/4000000)) p88k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k16 : partialSum (dirPanel box88) 136 = (927229597/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(927134557/1280000000)) (t:=(297/4000000)) p88k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k17 : partialSum (dirPanel box88) 144 = (927330397/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(927229597/1280000000)) (t:=(63/800000)) p88k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k18 : partialSum (dirPanel box88) 152 = (927436957/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(927330397/1280000000)) (t:=(333/4000000)) p88k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p88k19 : partialSum (dirPanel box88) 160 = (927549277/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(927436957/1280000000)) (t:=(351/4000000)) p88k18 (by decide +kernel)).trans (by decide +kernel)

theorem price88 : DirectPrice (9/500) (1/20) box88 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box88) = (927549277/1280000000) from p88k19]
  decide +kernel

def box89 : Box := ⟨(29/10),(77/20),(89/10),(467/500)⟩
private theorem p89k0 : partialSum (dirPanel box89) 8 = (184733727/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(184733727/1280000000)) (rfl : partialSum (dirPanel box89) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p89k1 : partialSum (dirPanel box89) 16 = (7834231/32000000) :=
  (append_part (offset:=8) (length:=8) (s:=(184733727/1280000000)) (t:=(128635513/1280000000)) p89k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k2 : partialSum (dirPanel box89) 24 = (483148441/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(7834231/32000000)) (t:=(169779201/1280000000)) p89k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k3 : partialSum (dirPanel box89) 32 = (17768267/25600000) :=
  (append_part (offset:=24) (length:=8) (s:=(483148441/1280000000)) (t:=(405264909/1280000000)) p89k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k4 : partialSum (dirPanel box89) 40 = (1055434107/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(17768267/25600000)) (t:=(167020757/1280000000)) p89k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k5 : partialSum (dirPanel box89) 48 = (555084907/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1055434107/1280000000)) (t:=(54735707/1280000000)) p89k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k6 : partialSum (dirPanel box89) 56 = (1129610709/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(555084907/640000000)) (t:=(3888179/256000000)) p89k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k7 : partialSum (dirPanel box89) 64 = (568032687/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1129610709/1280000000)) (t:=(1290933/256000000)) p89k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k8 : partialSum (dirPanel box89) 72 = (1138031379/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(568032687/640000000)) (t:=(393201/256000000)) p89k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k9 : partialSum (dirPanel box89) 80 = (1138723029/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(1138031379/1280000000)) (t:=(13833/25600000)) p89k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k10 : partialSum (dirPanel box89) 88 = (569500317/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1138723029/1280000000)) (t:=(55521/256000000)) p89k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k11 : partialSum (dirPanel box89) 96 = (284783121/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(569500317/640000000)) (t:=(2637/25600000)) p89k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k12 : partialSum (dirPanel box89) 104 = (284801121/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(284783121/320000000)) (t:=(9/160000)) p89k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k13 : partialSum (dirPanel box89) 112 = (284820561/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(284801121/320000000)) (t:=(243/4000000)) p89k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k14 : partialSum (dirPanel box89) 120 = (284841441/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(284820561/320000000)) (t:=(261/4000000)) p89k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k15 : partialSum (dirPanel box89) 128 = (284863761/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(284841441/320000000)) (t:=(279/4000000)) p89k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k16 : partialSum (dirPanel box89) 136 = (284887521/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(284863761/320000000)) (t:=(297/4000000)) p89k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k17 : partialSum (dirPanel box89) 144 = (284912721/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(284887521/320000000)) (t:=(63/800000)) p89k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k18 : partialSum (dirPanel box89) 152 = (284939361/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(284912721/320000000)) (t:=(333/4000000)) p89k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p89k19 : partialSum (dirPanel box89) 160 = (284967441/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(284939361/320000000)) (t:=(351/4000000)) p89k18 (by decide +kernel)).trans (by decide +kernel)

theorem price89 : DirectPrice (9/500) (1/20) box89 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box89) = (284967441/320000000) from p89k19]
  decide +kernel

def box90 : Box := ⟨(77/20),(24/5),(17/2),(467/500)⟩
private theorem p90k0 : partialSum (dirPanel box90) 8 = (122895781/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(122895781/1280000000)) (rfl : partialSum (dirPanel box90) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p90k1 : partialSum (dirPanel box90) 16 = (159537329/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(122895781/1280000000)) (t:=(9160387/320000000)) p90k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k2 : partialSum (dirPanel box90) 24 = (44746079/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(159537329/1280000000)) (t:=(19446987/1280000000)) p90k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k3 : partialSum (dirPanel box90) 32 = (261123459/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(44746079/320000000)) (t:=(82139143/1280000000)) p90k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k4 : partialSum (dirPanel box90) 40 = (447936707/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(261123459/1280000000)) (t:=(2918957/20000000)) p90k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k5 : partialSum (dirPanel box90) 48 = (512894799/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(447936707/1280000000)) (t:=(16239523/320000000)) p90k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k6 : partialSum (dirPanel box90) 56 = (268558999/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(512894799/1280000000)) (t:=(24223199/1280000000)) p90k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k7 : partialSum (dirPanel box90) 64 = (544531793/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(268558999/640000000)) (t:=(1482759/256000000)) p90k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k8 : partialSum (dirPanel box90) 72 = (68353051/160000000) :=
  (append_part (offset:=64) (length:=8) (s:=(544531793/1280000000)) (t:=(458523/256000000)) p90k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k9 : partialSum (dirPanel box90) 80 = (547630943/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(68353051/160000000)) (t:=(161307/256000000)) p90k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k10 : partialSum (dirPanel box90) 88 = (273976909/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(547630943/1280000000)) (t:=(2583/10240000)) p90k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k11 : partialSum (dirPanel box90) 96 = (548110463/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(273976909/640000000)) (t:=(31329/256000000)) p90k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k12 : partialSum (dirPanel box90) 104 = (137047787/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(548110463/1280000000)) (t:=(16137/256000000)) p90k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k13 : partialSum (dirPanel box90) 112 = (137067227/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(137047787/320000000)) (t:=(243/4000000)) p90k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k14 : partialSum (dirPanel box90) 120 = (137088107/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(137067227/320000000)) (t:=(261/4000000)) p90k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k15 : partialSum (dirPanel box90) 128 = (137110427/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(137088107/320000000)) (t:=(279/4000000)) p90k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k16 : partialSum (dirPanel box90) 136 = (137134187/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(137110427/320000000)) (t:=(297/4000000)) p90k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k17 : partialSum (dirPanel box90) 144 = (137159387/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(137134187/320000000)) (t:=(63/800000)) p90k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k18 : partialSum (dirPanel box90) 152 = (137186027/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(137159387/320000000)) (t:=(333/4000000)) p90k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p90k19 : partialSum (dirPanel box90) 160 = (137214107/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(137186027/320000000)) (t:=(351/4000000)) p90k18 (by decide +kernel)).trans (by decide +kernel)

theorem price90 : DirectPrice (9/500) (1/20) box90 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box90) = (137214107/320000000) from p90k19]
  decide +kernel

end Borcea.ScaledDrift.Window.M450
