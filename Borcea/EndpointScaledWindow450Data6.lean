import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box91 : Box := ⟨(53/250),(109/250),(27/2),(101/1000)⟩
private theorem p91k0 : partialSum (adjPanel box91) 8 = (93912051/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(93912051/1280000000)) (rfl : partialSum (adjPanel box91) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p91k1 : partialSum (adjPanel box91) 16 = (17301787/64000000) :=
  (append_part (offset:=8) (length:=8) (s:=(93912051/1280000000)) (t:=(252123689/1280000000)) p91k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k2 : partialSum (adjPanel box91) 24 = (261508811/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(17301787/64000000)) (t:=(88490941/640000000)) p91k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k3 : partialSum (adjPanel box91) 32 = (297523621/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(261508811/640000000)) (t:=(3601481/64000000)) p91k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k4 : partialSum (adjPanel box91) 40 = (124762353/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(297523621/640000000)) (t:=(28764523/1280000000)) p91k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k5 : partialSum (adjPanel box91) 48 = (319437227/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(124762353/256000000)) (t:=(15062689/1280000000)) p91k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k6 : partialSum (adjPanel box91) 56 = (321703419/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(319437227/640000000)) (t:=(141637/40000000)) p91k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k7 : partialSum (adjPanel box91) 64 = (128959741/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(321703419/640000000)) (t:=(1391867/1280000000)) p91k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k8 : partialSum (adjPanel box91) 72 = (64530477/128000000) :=
  (append_part (offset:=64) (length:=8) (s:=(128959741/256000000)) (t:=(101213/256000000)) p91k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k9 : partialSum (adjPanel box91) 80 = (645543803/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(64530477/128000000)) (t:=(239033/1280000000)) p91k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k10 : partialSum (adjPanel box91) 88 = (645690041/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(645543803/1280000000)) (t:=(73119/640000000)) p91k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k11 : partialSum (adjPanel box91) 96 = (645824813/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(645690041/1280000000)) (t:=(33693/320000000)) p91k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k12 : partialSum (adjPanel box91) 104 = (64598269/128000000) :=
  (append_part (offset:=96) (length:=8) (s:=(645824813/1280000000)) (t:=(157877/1280000000)) p91k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k13 : partialSum (adjPanel box91) 112 = (323083403/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(64598269/128000000)) (t:=(46029/320000000)) p91k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k14 : partialSum (adjPanel box91) 120 = (646377771/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(323083403/640000000)) (t:=(42193/256000000)) p91k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k15 : partialSum (adjPanel box91) 128 = (646618911/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(646377771/1280000000)) (t:=(12057/64000000)) p91k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k16 : partialSum (adjPanel box91) 136 = (646890387/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(646618911/1280000000)) (t:=(67869/320000000)) p91k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k17 : partialSum (adjPanel box91) 144 = (647196231/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(646890387/1280000000)) (t:=(76461/320000000)) p91k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k18 : partialSum (adjPanel box91) 152 = (647536123/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(647196231/1280000000)) (t:=(84973/320000000)) p91k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p91k19 : partialSum (adjPanel box91) 160 = (647914351/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(647536123/1280000000)) (t:=(94557/320000000)) p91k18 (by decide +kernel)).trans (by decide +kernel)

theorem price91 : AdjointPrice (9/500) (1/20) box91 0 (9/4) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box91) = (647914351/1280000000) from p91k19]
  decide +kernel

def box92 : Box := ⟨(109/250),(659/1000),(66/5),(39/250)⟩
private theorem p92k0 : partialSum (adjPanel box92) 8 = (86777921/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(86777921/1280000000)) (rfl : partialSum (adjPanel box92) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p92k1 : partialSum (adjPanel box92) 16 = (309414639/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(86777921/1280000000)) (t:=(111318359/640000000)) p92k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k2 : partialSum (adjPanel box92) 24 = (468167097/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(309414639/1280000000)) (t:=(79376229/640000000)) p92k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k3 : partialSum (adjPanel box92) 32 = (135142541/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(468167097/1280000000)) (t:=(72403067/1280000000)) p92k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k4 : partialSum (adjPanel box92) 40 = (288836921/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(135142541/320000000)) (t:=(18551839/640000000)) p92k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k5 : partialSum (adjPanel box92) 48 = (596802259/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(288836921/640000000)) (t:=(19128417/1280000000)) p92k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k6 : partialSum (adjPanel box92) 56 = (301041197/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(596802259/1280000000)) (t:=(1056027/256000000)) p92k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k7 : partialSum (adjPanel box92) 64 = (120747861/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(301041197/640000000)) (t:=(1656911/1280000000)) p92k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k8 : partialSum (adjPanel box92) 72 = (604359343/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(120747861/256000000)) (t:=(310019/640000000)) p92k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k9 : partialSum (adjPanel box92) 80 = (604655761/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(604359343/1280000000)) (t:=(148209/640000000)) p92k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k10 : partialSum (adjPanel box92) 88 = (120964179/256000000) :=
  (append_part (offset:=80) (length:=8) (s:=(604655761/1280000000)) (t:=(82567/640000000)) p92k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k11 : partialSum (adjPanel box92) 96 = (302484369/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(120964179/256000000)) (t:=(147843/1280000000)) p92k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k12 : partialSum (adjPanel box92) 104 = (302571211/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(302484369/640000000)) (t:=(43421/320000000)) p92k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k13 : partialSum (adjPanel box92) 112 = (302671909/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(302571211/640000000)) (t:=(50349/320000000)) p92k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k14 : partialSum (adjPanel box92) 120 = (121115321/256000000) :=
  (append_part (offset:=112) (length:=8) (s:=(302671909/640000000)) (t:=(232787/1280000000)) p92k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k15 : partialSum (adjPanel box92) 128 = (605841553/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(121115321/256000000)) (t:=(66237/320000000)) p92k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k16 : partialSum (adjPanel box92) 136 = (121228097/256000000) :=
  (append_part (offset:=128) (length:=8) (s:=(605841553/1280000000)) (t:=(74733/320000000)) p92k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k17 : partialSum (adjPanel box92) 144 = (75809677/160000000) :=
  (append_part (offset:=136) (length:=8) (s:=(121228097/256000000)) (t:=(336931/1280000000)) p92k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k18 : partialSum (adjPanel box92) 152 = (151713207/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(75809677/160000000)) (t:=(93853/320000000)) p92k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p92k19 : partialSum (adjPanel box92) 160 = (37954281/80000000) :=
  (append_part (offset:=152) (length:=8) (s:=(151713207/320000000)) (t:=(103917/320000000)) p92k18 (by decide +kernel)).trans (by decide +kernel)

theorem price92 : AdjointPrice (9/500) (1/20) box92 0 (9/4) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box92) = (37954281/80000000) from p92k19]
  decide +kernel

def box93 : Box := ⟨(659/1000),(553/500),(63/5),(137/500)⟩
private theorem p93k0 : partialSum (adjPanel box93) 8 = (46249101/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(46249101/640000000)) (rfl : partialSum (adjPanel box93) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p93k1 : partialSum (adjPanel box93) 16 = (6812519/25600000) :=
  (append_part (offset:=8) (length:=8) (s:=(46249101/640000000)) (t:=(62031937/320000000)) p93k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k2 : partialSum (adjPanel box93) 24 = (571522499/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(6812519/25600000)) (t:=(230896549/1280000000)) p93k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k3 : partialSum (adjPanel box93) 32 = (751677371/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(571522499/1280000000)) (t:=(22519359/160000000)) p93k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k4 : partialSum (adjPanel box93) 40 = (105863487/160000000) :=
  (append_part (offset:=32) (length:=8) (s:=(751677371/1280000000)) (t:=(3809221/51200000)) p93k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k5 : partialSum (adjPanel box93) 48 = (874230203/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(105863487/160000000)) (t:=(27322307/1280000000)) p93k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k6 : partialSum (adjPanel box93) 56 = (55131801/80000000) :=
  (append_part (offset:=48) (length:=8) (s:=(874230203/1280000000)) (t:=(7878613/1280000000)) p93k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k7 : partialSum (adjPanel box93) 64 = (884667097/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(55131801/80000000)) (t:=(2558281/1280000000)) p93k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k8 : partialSum (adjPanel box93) 72 = (442837601/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(884667097/1280000000)) (t:=(201621/256000000)) p93k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k9 : partialSum (adjPanel box93) 80 = (55385953/80000000) :=
  (append_part (offset:=72) (length:=8) (s:=(442837601/640000000)) (t:=(250023/640000000)) p93k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k10 : partialSum (adjPanel box93) 88 = (110804379/160000000) :=
  (append_part (offset:=80) (length:=8) (s:=(55385953/80000000)) (t:=(32473/160000000)) p93k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k11 : partialSum (adjPanel box93) 96 = (44331473/64000000) :=
  (append_part (offset:=88) (length:=8) (s:=(110804379/160000000)) (t:=(48607/320000000)) p93k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k12 : partialSum (adjPanel box93) 104 = (886858981/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(44331473/64000000)) (t:=(229521/1280000000)) p93k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k13 : partialSum (adjPanel box93) 112 = (887126507/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(886858981/1280000000)) (t:=(133763/640000000)) p93k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k14 : partialSum (adjPanel box93) 120 = (443717477/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(887126507/1280000000)) (t:=(308447/1280000000)) p93k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k15 : partialSum (adjPanel box93) 128 = (887787483/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(443717477/640000000)) (t:=(352529/1280000000)) p93k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k16 : partialSum (adjPanel box93) 136 = (35527471/51200000) :=
  (append_part (offset:=128) (length:=8) (s:=(887787483/1280000000)) (t:=(99823/320000000)) p93k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k17 : partialSum (adjPanel box93) 144 = (111079467/160000000) :=
  (append_part (offset:=136) (length:=8) (s:=(35527471/51200000)) (t:=(448961/1280000000)) p93k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k18 : partialSum (adjPanel box93) 152 = (35565503/51200000) :=
  (append_part (offset:=144) (length:=8) (s:=(111079467/160000000)) (t:=(501839/1280000000)) p93k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p93k19 : partialSum (adjPanel box93) 160 = (35587797/51200000) :=
  (append_part (offset:=152) (length:=8) (s:=(35565503/51200000)) (t:=(11147/25600000)) p93k18 (by decide +kernel)).trans (by decide +kernel)

theorem price93 : AdjointPrice (9/500) (1/20) box93 0 (9/4) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box93) = (35587797/51200000) from p93k19]
  decide +kernel

def box94 : Box := ⟨(553/500),(1553/1000),(121/10),(2/5)⟩
private theorem p94k0 : partialSum (adjPanel box94) 8 = (29627487/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(29627487/640000000)) (rfl : partialSum (adjPanel box94) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p94k1 : partialSum (adjPanel box94) 16 = (45871371/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(29627487/640000000)) (t:=(170101881/1280000000)) p94k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k2 : partialSum (adjPanel box94) 24 = (42299237/128000000) :=
  (append_part (offset:=16) (length:=8) (s:=(45871371/256000000)) (t:=(38727103/256000000)) p94k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k3 : partialSum (adjPanel box94) 32 = (654338689/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(42299237/128000000)) (t:=(231346319/1280000000)) p94k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k4 : partialSum (adjPanel box94) 40 = (196701517/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(654338689/1280000000)) (t:=(132467379/1280000000)) p94k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k5 : partialSum (adjPanel box94) 48 = (827834389/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(196701517/320000000)) (t:=(41028321/1280000000)) p94k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k6 : partialSum (adjPanel box94) 56 = (168098509/256000000) :=
  (append_part (offset:=48) (length:=8) (s:=(827834389/1280000000)) (t:=(3164539/320000000)) p94k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k7 : partialSum (adjPanel box94) 64 = (211217507/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(168098509/256000000)) (t:=(4377483/1280000000)) p94k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k8 : partialSum (adjPanel box94) 72 = (42333959/64000000) :=
  (append_part (offset:=64) (length:=8) (s:=(211217507/320000000)) (t:=(7067/5000000)) p94k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k9 : partialSum (adjPanel box94) 80 = (423783771/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(42333959/64000000)) (t:=(444181/640000000)) p94k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k10 : partialSum (adjPanel box94) 88 = (169605653/256000000) :=
  (append_part (offset:=80) (length:=8) (s:=(423783771/640000000)) (t:=(460723/1280000000)) p94k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k11 : partialSum (adjPanel box94) 96 = (106041533/160000000) :=
  (append_part (offset:=88) (length:=8) (s:=(169605653/256000000)) (t:=(303999/1280000000)) p94k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k12 : partialSum (adjPanel box94) 104 = (848695881/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(106041533/160000000)) (t:=(363617/1280000000)) p94k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k13 : partialSum (adjPanel box94) 112 = (424562429/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(848695881/1280000000)) (t:=(428977/1280000000)) p94k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k14 : partialSum (adjPanel box94) 120 = (849624571/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(424562429/640000000)) (t:=(499713/1280000000)) p94k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k15 : partialSum (adjPanel box94) 128 = (8502009/12800000) :=
  (append_part (offset:=120) (length:=8) (s:=(849624571/1280000000)) (t:=(576329/1280000000)) p94k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k16 : partialSum (adjPanel box94) 136 = (850859277/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(8502009/12800000)) (t:=(658377/1280000000)) p94k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k17 : partialSum (adjPanel box94) 144 = (851605419/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(850859277/1280000000)) (t:=(373071/640000000)) p94k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k18 : partialSum (adjPanel box94) 152 = (213111201/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(851605419/1280000000)) (t:=(167877/256000000)) p94k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p94k19 : partialSum (adjPanel box94) 160 = (853382589/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(213111201/320000000)) (t:=(187557/256000000)) p94k18 (by decide +kernel)).trans (by decide +kernel)

theorem price94 : AdjointPrice (9/500) (1/20) box94 0 (9/4) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box94) = (853382589/1280000000) from p94k19]
  decide +kernel

def box95 : Box := ⟨(1553/1000),2,(58/5),(537/1000)⟩
private theorem p95k0 : partialSum (dirPanel box95) 8 = (294101017/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(294101017/1280000000)) (rfl : partialSum (dirPanel box95) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p95k1 : partialSum (dirPanel box95) 16 = (59019863/128000000) :=
  (append_part (offset:=8) (length:=8) (s:=(294101017/1280000000)) (t:=(296097613/1280000000)) p95k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k2 : partialSum (dirPanel box95) 24 = (405011043/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(59019863/128000000)) (t:=(6869483/40000000)) p95k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k3 : partialSum (dirPanel box95) 32 = (526333157/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(405011043/640000000)) (t:=(60661057/320000000)) p95k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k4 : partialSum (dirPanel box95) 40 = (114911059/128000000) :=
  (append_part (offset:=32) (length:=8) (s:=(526333157/640000000)) (t:=(24111069/320000000)) p95k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k5 : partialSum (dirPanel box95) 48 = (293349193/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(114911059/128000000)) (t:=(12143091/640000000)) p95k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k6 : partialSum (dirPanel box95) 56 = (1179737393/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(293349193/320000000)) (t:=(6340621/1280000000)) p95k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k7 : partialSum (dirPanel box95) 64 = (47266301/51200000) :=
  (append_part (offset:=56) (length:=8) (s:=(1179737393/1280000000)) (t:=(480033/320000000)) p95k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k8 : partialSum (dirPanel box95) 72 = (73898477/80000000) :=
  (append_part (offset:=64) (length:=8) (s:=(47266301/51200000)) (t:=(718107/1280000000)) p95k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k9 : partialSum (dirPanel box95) 80 = (147832549/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(73898477/80000000)) (t:=(7119/32000000)) p95k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k10 : partialSum (dirPanel box95) 88 = (1182788057/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(147832549/160000000)) (t:=(25533/256000000)) p95k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k11 : partialSum (dirPanel box95) 96 = (1182854297/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(1182788057/1280000000)) (t:=(207/4000000)) p95k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k12 : partialSum (dirPanel box95) 104 = (1182926297/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(1182854297/1280000000)) (t:=(9/160000)) p95k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k13 : partialSum (dirPanel box95) 112 = (1183004057/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(1182926297/1280000000)) (t:=(243/4000000)) p95k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k14 : partialSum (dirPanel box95) 120 = (1183087577/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(1183004057/1280000000)) (t:=(261/4000000)) p95k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k15 : partialSum (dirPanel box95) 128 = (1183176857/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(1183087577/1280000000)) (t:=(279/4000000)) p95k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k16 : partialSum (dirPanel box95) 136 = (1183271897/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(1183176857/1280000000)) (t:=(297/4000000)) p95k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k17 : partialSum (dirPanel box95) 144 = (1183372697/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(1183271897/1280000000)) (t:=(63/800000)) p95k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k18 : partialSum (dirPanel box95) 152 = (1183479257/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(1183372697/1280000000)) (t:=(333/4000000)) p95k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p95k19 : partialSum (dirPanel box95) 160 = (1183591577/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(1183479257/1280000000)) (t:=(351/4000000)) p95k18 (by decide +kernel)).trans (by decide +kernel)

theorem price95 : DirectPrice (9/500) (1/20) box95 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box95) = (1183591577/1280000000) from p95k19]
  decide +kernel

def box96 : Box := ⟨2,(49/20),(111/10),(687/1000)⟩
private theorem p96k0 : partialSum (dirPanel box96) 8 = (251889333/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(251889333/1280000000)) (rfl : partialSum (dirPanel box96) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p96k1 : partialSum (dirPanel box96) 16 = (482324339/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(251889333/1280000000)) (t:=(115217503/640000000)) p96k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k2 : partialSum (dirPanel box96) 24 = (693238571/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(482324339/1280000000)) (t:=(26364279/160000000)) p96k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k3 : partialSum (dirPanel box96) 32 = (983865703/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(693238571/1280000000)) (t:=(72656783/320000000)) p96k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k4 : partialSum (dirPanel box96) 40 = (68032729/80000000) :=
  (append_part (offset:=32) (length:=8) (s:=(983865703/1280000000)) (t:=(104657961/1280000000)) p96k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k5 : partialSum (dirPanel box96) 48 = (1115878913/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(68032729/80000000)) (t:=(27355249/1280000000)) p96k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k6 : partialSum (dirPanel box96) 56 = (1123309249/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1115878913/1280000000)) (t:=(116099/20000000)) p96k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k7 : partialSum (dirPanel box96) 64 = (1125660447/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1123309249/1280000000)) (t:=(1175599/640000000)) p96k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k8 : partialSum (dirPanel box96) 72 = (1126564059/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1125660447/1280000000)) (t:=(225903/320000000)) p96k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k9 : partialSum (dirPanel box96) 80 = (1126889589/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(1126564059/1280000000)) (t:=(32553/128000000)) p96k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k10 : partialSum (dirPanel box96) 88 = (563516277/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1126889589/1280000000)) (t:=(28593/256000000)) p96k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k11 : partialSum (dirPanel box96) 96 = (563549397/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(563516277/640000000)) (t:=(207/4000000)) p96k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k12 : partialSum (dirPanel box96) 104 = (563585397/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(563549397/640000000)) (t:=(9/160000)) p96k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k13 : partialSum (dirPanel box96) 112 = (563624277/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(563585397/640000000)) (t:=(243/4000000)) p96k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k14 : partialSum (dirPanel box96) 120 = (563666037/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(563624277/640000000)) (t:=(261/4000000)) p96k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k15 : partialSum (dirPanel box96) 128 = (563710677/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(563666037/640000000)) (t:=(279/4000000)) p96k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k16 : partialSum (dirPanel box96) 136 = (563758197/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(563710677/640000000)) (t:=(297/4000000)) p96k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k17 : partialSum (dirPanel box96) 144 = (563808597/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(563758197/640000000)) (t:=(63/800000)) p96k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k18 : partialSum (dirPanel box96) 152 = (563861877/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(563808597/640000000)) (t:=(333/4000000)) p96k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p96k19 : partialSum (dirPanel box96) 160 = (563918037/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(563861877/640000000)) (t:=(351/4000000)) p96k18 (by decide +kernel)).trans (by decide +kernel)

theorem price96 : DirectPrice (9/500) (1/20) box96 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box96) = (563918037/640000000) from p96k19]
  decide +kernel

def box97 : Box := ⟨(49/20),(29/10),(53/5),(213/250)⟩
private theorem p97k0 : partialSum (dirPanel box97) 8 = (54469573/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(54469573/320000000)) (rfl : partialSum (dirPanel box97) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p97k1 : partialSum (dirPanel box97) 16 = (12608653/40000000) :=
  (append_part (offset:=8) (length:=8) (s:=(54469573/320000000)) (t:=(46399651/320000000)) p97k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k2 : partialSum (dirPanel box97) 24 = (630294647/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(12608653/40000000)) (t:=(226817751/1280000000)) p97k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k3 : partialSum (dirPanel box97) 32 = (977136743/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(630294647/1280000000)) (t:=(21677631/80000000)) p97k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k4 : partialSum (dirPanel box97) 40 = (1091559743/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(977136743/1280000000)) (t:=(114423/1280000)) p97k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k5 : partialSum (dirPanel box97) 48 = (561367173/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1091559743/1280000000)) (t:=(31174603/1280000000)) p97k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k6 : partialSum (dirPanel box97) 56 = (1131594127/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(561367173/640000000)) (t:=(8859781/1280000000)) p97k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k7 : partialSum (dirPanel box97) 64 = (45382117/51200000) :=
  (append_part (offset:=56) (length:=8) (s:=(1131594127/1280000000)) (t:=(1479399/640000000)) p97k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k8 : partialSum (dirPanel box97) 72 = (567836621/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(45382117/51200000)) (t:=(1120317/1280000000)) p97k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k9 : partialSum (dirPanel box97) 80 = (1136045887/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(567836621/640000000)) (t:=(74529/256000000)) p97k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k10 : partialSum (dirPanel box97) 88 = (284050903/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1136045887/1280000000)) (t:=(6309/51200000)) p97k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k11 : partialSum (dirPanel box97) 96 = (1136277817/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(284050903/320000000)) (t:=(14841/256000000)) p97k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k12 : partialSum (dirPanel box97) 104 = (1136349817/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(1136277817/1280000000)) (t:=(9/160000)) p97k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k13 : partialSum (dirPanel box97) 112 = (1136427577/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(1136349817/1280000000)) (t:=(243/4000000)) p97k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k14 : partialSum (dirPanel box97) 120 = (1136511097/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(1136427577/1280000000)) (t:=(261/4000000)) p97k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k15 : partialSum (dirPanel box97) 128 = (1136600377/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(1136511097/1280000000)) (t:=(279/4000000)) p97k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k16 : partialSum (dirPanel box97) 136 = (1136695417/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(1136600377/1280000000)) (t:=(297/4000000)) p97k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k17 : partialSum (dirPanel box97) 144 = (1136796217/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(1136695417/1280000000)) (t:=(63/800000)) p97k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k18 : partialSum (dirPanel box97) 152 = (1136902777/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(1136796217/1280000000)) (t:=(333/4000000)) p97k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p97k19 : partialSum (dirPanel box97) 160 = (1137015097/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(1136902777/1280000000)) (t:=(351/4000000)) p97k18 (by decide +kernel)).trans (by decide +kernel)

theorem price97 : DirectPrice (9/500) (1/20) box97 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box97) = (1137015097/1280000000) from p97k19]
  decide +kernel

def box98 : Box := ⟨(29/10),(77/20),(97/10),1⟩
private theorem p98k0 : partialSum (dirPanel box98) 8 = (188541683/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(188541683/1280000000)) (rfl : partialSum (dirPanel box98) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p98k1 : partialSum (dirPanel box98) 16 = (334479081/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(188541683/1280000000)) (t:=(72968699/640000000)) p98k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k2 : partialSum (dirPanel box98) 24 = (71222033/160000000) :=
  (append_part (offset:=16) (length:=8) (s:=(334479081/1280000000)) (t:=(235297183/1280000000)) p98k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k3 : partialSum (dirPanel box98) 32 = (485284637/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(71222033/160000000)) (t:=(40079301/128000000)) p98k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k4 : partialSum (dirPanel box98) 40 = (1108028021/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(485284637/640000000)) (t:=(137458747/1280000000)) p98k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k5 : partialSum (dirPanel box98) 48 = (1148891411/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1108028021/1280000000)) (t:=(4086339/128000000)) p98k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k6 : partialSum (dirPanel box98) 56 = (580867891/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1148891411/1280000000)) (t:=(12844371/1280000000)) p98k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k7 : partialSum (dirPanel box98) 64 = (18225099/20000000) :=
  (append_part (offset:=56) (length:=8) (s:=(580867891/640000000)) (t:=(2335277/640000000)) p98k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k8 : partialSum (dirPanel box98) 72 = (583947153/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(18225099/20000000)) (t:=(148797/128000000)) p98k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k9 : partialSum (dirPanel box98) 80 = (1168402311/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(583947153/640000000)) (t:=(101601/256000000)) p98k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k10 : partialSum (dirPanel box98) 88 = (584302563/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1168402311/1280000000)) (t:=(40563/256000000)) p98k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k11 : partialSum (dirPanel box98) 96 = (584351883/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(584302563/640000000)) (t:=(1233/16000000)) p98k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k12 : partialSum (dirPanel box98) 104 = (584387883/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(584351883/640000000)) (t:=(9/160000)) p98k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k13 : partialSum (dirPanel box98) 112 = (584426763/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(584387883/640000000)) (t:=(243/4000000)) p98k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k14 : partialSum (dirPanel box98) 120 = (584468523/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(584426763/640000000)) (t:=(261/4000000)) p98k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k15 : partialSum (dirPanel box98) 128 = (584513163/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(584468523/640000000)) (t:=(279/4000000)) p98k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k16 : partialSum (dirPanel box98) 136 = (584560683/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(584513163/640000000)) (t:=(297/4000000)) p98k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k17 : partialSum (dirPanel box98) 144 = (584611083/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(584560683/640000000)) (t:=(63/800000)) p98k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k18 : partialSum (dirPanel box98) 152 = (584664363/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(584611083/640000000)) (t:=(333/4000000)) p98k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p98k19 : partialSum (dirPanel box98) 160 = (584720523/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(584664363/640000000)) (t:=(351/4000000)) p98k18 (by decide +kernel)).trans (by decide +kernel)

theorem price98 : DirectPrice (9/500) (1/20) box98 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box98) = (584720523/640000000) from p98k19]
  decide +kernel

def box99 : Box := ⟨(77/20),(24/5),(89/10),1⟩
private theorem p99k0 : partialSum (dirPanel box99) 8 = (125271431/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(125271431/1280000000)) (rfl : partialSum (dirPanel box99) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p99k1 : partialSum (dirPanel box99) 16 = (83373837/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(125271431/1280000000)) (t:=(41476243/1280000000)) p99k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k2 : partialSum (dirPanel box99) 24 = (96955899/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(83373837/640000000)) (t:=(6791031/320000000)) p99k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k3 : partialSum (dirPanel box99) 32 = (165183789/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(96955899/640000000)) (t:=(6822789/64000000)) p99k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k4 : partialSum (dirPanel box99) 40 = (99477667/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(165183789/640000000)) (t:=(167020757/1280000000)) p99k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k5 : partialSum (dirPanel box99) 48 = (276062021/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(99477667/256000000)) (t:=(54735707/1280000000)) p99k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k6 : partialSum (dirPanel box99) 56 = (571564937/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(276062021/640000000)) (t:=(3888179/256000000)) p99k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k7 : partialSum (dirPanel box99) 64 = (289009801/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(571564937/1280000000)) (t:=(1290933/256000000)) p99k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k8 : partialSum (dirPanel box99) 72 = (579985607/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(289009801/640000000)) (t:=(393201/256000000)) p99k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k9 : partialSum (dirPanel box99) 80 = (580677257/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(579985607/1280000000)) (t:=(13833/25600000)) p99k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k10 : partialSum (dirPanel box99) 88 = (290477431/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(580677257/1280000000)) (t:=(55521/256000000)) p99k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k11 : partialSum (dirPanel box99) 96 = (72635839/160000000) :=
  (append_part (offset:=88) (length:=8) (s:=(290477431/640000000)) (t:=(2637/25600000)) p99k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k12 : partialSum (dirPanel box99) 104 = (72644839/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(72635839/160000000)) (t:=(9/160000)) p99k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k13 : partialSum (dirPanel box99) 112 = (72654559/160000000) :=
  (append_part (offset:=104) (length:=8) (s:=(72644839/160000000)) (t:=(243/4000000)) p99k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k14 : partialSum (dirPanel box99) 120 = (72664999/160000000) :=
  (append_part (offset:=112) (length:=8) (s:=(72654559/160000000)) (t:=(261/4000000)) p99k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k15 : partialSum (dirPanel box99) 128 = (72676159/160000000) :=
  (append_part (offset:=120) (length:=8) (s:=(72664999/160000000)) (t:=(279/4000000)) p99k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k16 : partialSum (dirPanel box99) 136 = (72688039/160000000) :=
  (append_part (offset:=128) (length:=8) (s:=(72676159/160000000)) (t:=(297/4000000)) p99k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k17 : partialSum (dirPanel box99) 144 = (72700639/160000000) :=
  (append_part (offset:=136) (length:=8) (s:=(72688039/160000000)) (t:=(63/800000)) p99k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k18 : partialSum (dirPanel box99) 152 = (72713959/160000000) :=
  (append_part (offset:=144) (length:=8) (s:=(72700639/160000000)) (t:=(333/4000000)) p99k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p99k19 : partialSum (dirPanel box99) 160 = (72727999/160000000) :=
  (append_part (offset:=152) (length:=8) (s:=(72713959/160000000)) (t:=(351/4000000)) p99k18 (by decide +kernel)).trans (by decide +kernel)

theorem price99 : DirectPrice (9/500) (1/20) box99 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box99) = (72727999/160000000) from p99k19]
  decide +kernel

end Borcea.ScaledDrift.Window.M450
