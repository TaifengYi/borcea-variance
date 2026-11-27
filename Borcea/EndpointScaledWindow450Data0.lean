import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box1 : Box := ⟨(53/250),(509/1000),(39/2),(23/100)⟩
private theorem p1k0 : partialSum (adjPanel box1) 8 = (85218307/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(85218307/1280000000)) (rfl : partialSum (adjPanel box1) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p1k1 : partialSum (adjPanel box1) 16 = (363424179/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(85218307/1280000000)) (t:=(17387867/80000000)) p1k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k2 : partialSum (adjPanel box1) 24 = (78849203/160000000) :=
  (append_part (offset:=16) (length:=8) (s:=(363424179/1280000000)) (t:=(53473889/256000000)) p1k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k3 : partialSum (adjPanel box1) 32 = (755513931/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(78849203/160000000)) (t:=(124720307/1280000000)) p1k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k4 : partialSum (adjPanel box1) 40 = (24650759/40000000) :=
  (append_part (offset:=32) (length:=8) (s:=(755513931/1280000000)) (t:=(33310357/1280000000)) p1k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k5 : partialSum (adjPanel box1) 48 = (159204317/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(24650759/40000000)) (t:=(7197297/1280000000)) p1k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k6 : partialSum (adjPanel box1) 56 = (797609/1280000) :=
  (append_part (offset:=48) (length:=8) (s:=(159204317/256000000)) (t:=(317483/256000000)) p1k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k7 : partialSum (adjPanel box1) 64 = (399005101/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(797609/1280000)) (t:=(200601/640000000)) p1k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k8 : partialSum (adjPanel box1) 72 = (798136971/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(399005101/640000000)) (t:=(126769/1280000000)) p1k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k9 : partialSum (adjPanel box1) 80 = (798189487/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(798136971/1280000000)) (t:=(13129/320000000)) p1k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k10 : partialSum (adjPanel box1) 88 = (798237939/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(798189487/1280000000)) (t:=(12113/320000000)) p1k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k11 : partialSum (adjPanel box1) 96 = (79830299/128000000) :=
  (append_part (offset:=88) (length:=8) (s:=(798237939/1280000000)) (t:=(65051/1280000000)) p1k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k12 : partialSum (adjPanel box1) 104 = (798390511/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(79830299/128000000)) (t:=(87521/1280000000)) p1k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k13 : partialSum (adjPanel box1) 112 = (199627209/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(798390511/1280000000)) (t:=(4733/51200000)) p1k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k14 : partialSum (adjPanel box1) 120 = (159734529/256000000) :=
  (append_part (offset:=112) (length:=8) (s:=(199627209/320000000)) (t:=(163809/1280000000)) p1k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k15 : partialSum (adjPanel box1) 128 = (79888377/128000000) :=
  (append_part (offset:=120) (length:=8) (s:=(159734529/256000000)) (t:=(1689/10240000)) p1k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k16 : partialSum (adjPanel box1) 136 = (399561247/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(79888377/128000000)) (t:=(59681/320000000)) p1k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k17 : partialSum (adjPanel box1) 144 = (799390519/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(399561247/640000000)) (t:=(10721/51200000)) p1k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k18 : partialSum (adjPanel box1) 152 = (199922313/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(799390519/1280000000)) (t:=(298733/1280000000)) p1k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p1k19 : partialSum (adjPanel box1) 160 = (200005167/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(199922313/320000000)) (t:=(41427/160000000)) p1k18 (by decide +kernel)).trans (by decide +kernel)

theorem price1 : AdjointPrice (9/500) (1/20) box1 0 (33/40) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box1) = (200005167/320000000) from p1k19]
  decide +kernel

def box2 : Box := ⟨(53/250),(509/1000),(141/10),(4/25)⟩
private theorem p2k0 : partialSum (adjPanel box2) 8 = (50574281/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(50574281/640000000)) (rfl : partialSum (adjPanel box2) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p2k1 : partialSum (adjPanel box2) 16 = (20109153/64000000) :=
  (append_part (offset:=8) (length:=8) (s:=(50574281/640000000)) (t:=(150517249/640000000)) p2k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k2 : partialSum (adjPanel box2) 24 = (164347289/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(20109153/64000000)) (t:=(15950381/80000000)) p2k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k3 : partialSum (adjPanel box2) 32 = (9909539/16000000) :=
  (append_part (offset:=24) (length:=8) (s:=(164347289/320000000)) (t:=(33843491/320000000)) p2k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k4 : partialSum (adjPanel box2) 40 = (426116161/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(9909539/16000000)) (t:=(29734601/640000000)) p2k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k5 : partialSum (adjPanel box2) 48 = (434111323/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(426116161/640000000)) (t:=(3997581/320000000)) p2k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k6 : partialSum (adjPanel box2) 56 = (218108263/320000000) :=
  (append_part (offset:=48) (length:=8) (s:=(434111323/640000000)) (t:=(2105203/640000000)) p2k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k7 : partialSum (adjPanel box2) 64 = (873684817/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(218108263/320000000)) (t:=(250353/256000000)) p2k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k8 : partialSum (adjPanel box2) 72 = (437067247/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(873684817/1280000000)) (t:=(449677/1280000000)) p2k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k9 : partialSum (adjPanel box2) 80 = (437169127/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(437067247/640000000)) (t:=(2547/16000000)) p2k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k10 : partialSum (adjPanel box2) 88 = (874466269/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(437169127/640000000)) (t:=(25603/256000000)) p2k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k11 : partialSum (adjPanel box2) 96 = (874607649/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(874466269/1280000000)) (t:=(7069/64000000)) p2k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k12 : partialSum (adjPanel box2) 104 = (874773333/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(874607649/1280000000)) (t:=(41421/320000000)) p2k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k13 : partialSum (adjPanel box2) 112 = (874966089/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(874773333/1280000000)) (t:=(48189/320000000)) p2k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k14 : partialSum (adjPanel box2) 120 = (175037593/256000000) :=
  (append_part (offset:=112) (length:=8) (s:=(874966089/1280000000)) (t:=(55469/320000000)) p2k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k15 : partialSum (adjPanel box2) 128 = (875441009/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(175037593/256000000)) (t:=(63261/320000000)) p2k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k16 : partialSum (adjPanel box2) 136 = (875727269/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(875441009/1280000000)) (t:=(14313/64000000)) p2k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k17 : partialSum (adjPanel box2) 144 = (876048793/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(875727269/1280000000)) (t:=(80381/320000000)) p2k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k18 : partialSum (adjPanel box2) 152 = (876406429/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(876048793/1280000000)) (t:=(89409/320000000)) p2k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p2k19 : partialSum (adjPanel box2) 160 = (876802129/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(876406429/1280000000)) (t:=(3957/12800000)) p2k18 (by decide +kernel)).trans (by decide +kernel)

theorem price2 : AdjointPrice (9/500) (1/20) box2 0 (7/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box2) = (876802129/1280000000) from p2k19]
  decide +kernel

def box3 : Box := ⟨(509/1000),(403/500),(68/5),(23/100)⟩
private theorem p3k0 : partialSum (adjPanel box3) 8 = (2321451/32000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(2321451/32000000)) (rfl : partialSum (adjPanel box3) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p3k1 : partialSum (adjPanel box3) 16 = (175191601/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(2321451/32000000)) (t:=(128762581/640000000)) p3k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k2 : partialSum (adjPanel box3) 24 = (567456627/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(175191601/640000000)) (t:=(8682937/51200000)) p3k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k3 : partialSum (adjPanel box3) 32 = (701937721/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(567456627/1280000000)) (t:=(67240547/640000000)) p3k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k4 : partialSum (adjPanel box3) 40 = (773546881/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(701937721/1280000000)) (t:=(1790229/32000000)) p3k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k5 : partialSum (adjPanel box3) 48 = (396623237/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(773546881/1280000000)) (t:=(19699593/1280000000)) p3k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k6 : partialSum (adjPanel box3) 56 = (798586619/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(396623237/640000000)) (t:=(1068029/256000000)) p3k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k7 : partialSum (adjPanel box3) 64 = (400111927/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(798586619/1280000000)) (t:=(327447/256000000)) p3k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k8 : partialSum (adjPanel box3) 72 = (200205933/320000000) :=
  (append_part (offset:=64) (length:=8) (s:=(400111927/640000000)) (t:=(299939/640000000)) p3k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k9 : partialSum (adjPanel box3) 80 = (400549421/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(200205933/320000000)) (t:=(27511/128000000)) p3k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k10 : partialSum (adjPanel box3) 88 = (25039839/40000000) :=
  (append_part (offset:=80) (length:=8) (s:=(400549421/640000000)) (t:=(88003/640000000)) p3k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k11 : partialSum (adjPanel box3) 96 = (400719537/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(25039839/40000000)) (t:=(82113/640000000)) p3k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k12 : partialSum (adjPanel box3) 104 = (801632573/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(400719537/640000000)) (t:=(193499/1280000000)) p3k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k13 : partialSum (adjPanel box3) 112 = (801857741/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(801632573/1280000000)) (t:=(14073/80000000)) p3k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k14 : partialSum (adjPanel box3) 120 = (802117213/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(801857741/1280000000)) (t:=(16217/80000000)) p3k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k15 : partialSum (adjPanel box3) 128 = (802412929/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(802117213/1280000000)) (t:=(73929/320000000)) p3k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k16 : partialSum (adjPanel box3) 136 = (802747779/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(802412929/1280000000)) (t:=(6697/25600000)) p3k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k17 : partialSum (adjPanel box3) 144 = (401561959/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(802747779/1280000000)) (t:=(376139/1280000000)) p3k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k18 : partialSum (adjPanel box3) 152 = (401771871/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(401561959/640000000)) (t:=(26239/80000000)) p3k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p3k19 : partialSum (adjPanel box3) 160 = (402004983/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(401771871/640000000)) (t:=(29139/80000000)) p3k18 (by decide +kernel)).trans (by decide +kernel)

theorem price3 : AdjointPrice (9/500) (1/20) box3 0 (7/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box3) = (402004983/640000000) from p3k19]
  decide +kernel

def box4 : Box := ⟨(403/500),(7/5),(129/10),(23/100)⟩
private theorem p4k0 : partialSum (adjPanel box4) 8 = (16653263/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(16653263/320000000)) (rfl : partialSum (adjPanel box4) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p4k1 : partialSum (adjPanel box4) 16 = (108713629/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(16653263/320000000)) (t:=(75407103/640000000)) p4k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k2 : partialSum (adjPanel box4) 24 = (64398977/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(108713629/640000000)) (t:=(104567627/1280000000)) p4k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k3 : partialSum (adjPanel box4) 32 = (376691269/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(64398977/256000000)) (t:=(854631/20000000)) p4k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k4 : partialSum (adjPanel box4) 40 = (16584553/51200000) :=
  (append_part (offset:=32) (length:=8) (s:=(376691269/1280000000)) (t:=(9480639/320000000)) p4k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k5 : partialSum (adjPanel box4) 48 = (218400499/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(16584553/51200000)) (t:=(22187173/1280000000)) p4k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k6 : partialSum (adjPanel box4) 56 = (88619899/256000000) :=
  (append_part (offset:=48) (length:=8) (s:=(218400499/640000000)) (t:=(6298497/1280000000)) p4k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k7 : partialSum (adjPanel box4) 64 = (89021587/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(88619899/256000000)) (t:=(50211/32000000)) p4k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k8 : partialSum (adjPanel box4) 72 = (13933719/40000000) :=
  (append_part (offset:=64) (length:=8) (s:=(89021587/256000000)) (t:=(771073/1280000000)) p4k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k9 : partialSum (adjPanel box4) 80 = (22312379/64000000) :=
  (append_part (offset:=72) (length:=8) (s:=(13933719/40000000)) (t:=(92143/320000000)) p4k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k10 : partialSum (adjPanel box4) 88 = (446454557/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(22312379/64000000)) (t:=(206977/1280000000)) p4k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k11 : partialSum (adjPanel box4) 96 = (446622839/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(446454557/1280000000)) (t:=(84141/640000000)) p4k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k12 : partialSum (adjPanel box4) 104 = (446821339/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(446622839/1280000000)) (t:=(397/2560000)) p4k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k13 : partialSum (adjPanel box4) 112 = (447052991/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(446821339/1280000000)) (t:=(57913/320000000)) p4k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k14 : partialSum (adjPanel box4) 120 = (89464071/256000000) :=
  (append_part (offset:=112) (length:=8) (s:=(447052991/1280000000)) (t:=(66841/320000000)) p4k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k15 : partialSum (adjPanel box4) 128 = (447625501/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(89464071/256000000)) (t:=(152573/640000000)) p4k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k16 : partialSum (adjPanel box4) 136 = (447971447/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(447625501/1280000000)) (t:=(172973/640000000)) p4k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k17 : partialSum (adjPanel box4) 144 = (44836047/128000000) :=
  (append_part (offset:=136) (length:=8) (s:=(447971447/1280000000)) (t:=(389023/1280000000)) p4k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k18 : partialSum (adjPanel box4) 152 = (224397553/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(44836047/128000000)) (t:=(108659/320000000)) p4k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p4k19 : partialSum (adjPanel box4) 160 = (44927819/128000000) :=
  (append_part (offset:=152) (length:=8) (s:=(224397553/640000000)) (t:=(120771/320000000)) p4k18 (by decide +kernel)).trans (by decide +kernel)

theorem price4 : AdjointPrice (9/500) (1/20) box4 0 (7/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box4) = (44927819/128000000) from p4k19]
  decide +kernel

def box5 : Box := ⟨(53/250),(361/1000),(93/5),(39/200)⟩

def box6 : Box := ⟨(361/1000),(87/200),(209/10),(209/1000)⟩

def box7 : Box := ⟨(87/200),(509/1000),(104/5),(49/200)⟩
private theorem p7k0 : partialSum (adjPanel box7) 8 = (6644363/128000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(6644363/128000000)) (rfl : partialSum (adjPanel box7) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p7k1 : partialSum (adjPanel box7) 16 = (128237211/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(6644363/128000000)) (t:=(23753849/160000000)) p7k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k2 : partialSum (adjPanel box7) 24 = (205764617/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(128237211/640000000)) (t:=(38763703/320000000)) p7k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k3 : partialSum (adjPanel box7) 32 = (30477233/80000000) :=
  (append_part (offset:=24) (length:=8) (s:=(205764617/640000000)) (t:=(38053247/640000000)) p7k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k4 : partialSum (adjPanel box7) 40 = (128866913/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(30477233/80000000)) (t:=(6957981/320000000)) p7k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k5 : partialSum (adjPanel box7) 48 = (20859729/51200000) :=
  (append_part (offset:=40) (length:=8) (s:=(128866913/320000000)) (t:=(6025573/1280000000)) p7k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k6 : partialSum (adjPanel box7) 56 = (52278461/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(20859729/51200000)) (t:=(258277/256000000)) p7k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k7 : partialSum (adjPanel box7) 64 = (104621951/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(52278461/128000000)) (t:=(65029/256000000)) p7k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k8 : partialSum (adjPanel box7) 72 = (4087551/10000000) :=
  (append_part (offset:=64) (length:=8) (s:=(104621951/256000000)) (t:=(96773/1280000000)) p7k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k9 : partialSum (adjPanel box7) 80 = (523249539/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(4087551/10000000)) (t:=(43011/1280000000)) p7k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k10 : partialSum (adjPanel box7) 88 = (16352889/40000000) :=
  (append_part (offset:=80) (length:=8) (s:=(523249539/1280000000)) (t:=(42909/1280000000)) p7k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k11 : partialSum (adjPanel box7) 96 = (130837301/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(16352889/40000000)) (t:=(14189/320000000)) p7k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k12 : partialSum (adjPanel box7) 104 = (5234241/12800000) :=
  (append_part (offset:=96) (length:=8) (s:=(130837301/320000000)) (t:=(4681/80000000)) p7k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k13 : partialSum (adjPanel box7) 112 = (523522943/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(5234241/12800000)) (t:=(98843/1280000000)) p7k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k14 : partialSum (adjPanel box7) 120 = (523654887/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(523522943/1280000000)) (t:=(16493/160000000)) p7k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k15 : partialSum (adjPanel box7) 128 = (130958483/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(523654887/1280000000)) (t:=(35809/256000000)) p7k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k16 : partialSum (adjPanel box7) 136 = (65507763/160000000) :=
  (append_part (offset:=128) (length:=8) (s:=(130958483/320000000)) (t:=(57043/320000000)) p7k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k17 : partialSum (adjPanel box7) 144 = (524318929/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(65507763/160000000)) (t:=(10273/51200000)) p7k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k18 : partialSum (adjPanel box7) 152 = (20984221/51200000) :=
  (append_part (offset:=144) (length:=8) (s:=(524318929/1280000000)) (t:=(71649/320000000)) p7k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p7k19 : partialSum (adjPanel box7) 160 = (262461759/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(20984221/51200000)) (t:=(317993/1280000000)) p7k18 (by decide +kernel)).trans (by decide +kernel)

theorem price7 : AdjointPrice (9/500) (1/20) box7 (23/100) (2/5) (367/500) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box7) = (262461759/640000000) from p7k19]
  decide +kernel

def box8 : Box := ⟨(361/1000),(509/1000),(181/10),(197/1000)⟩

def box9 : Box := ⟨(509/1000),(73/125),(103/5),(71/250)⟩
private theorem p9k0 : partialSum (adjPanel box9) 8 = (69910981/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(69910981/1280000000)) (rfl : partialSum (adjPanel box9) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p9k1 : partialSum (adjPanel box9) 16 = (269801713/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(69910981/1280000000)) (t:=(49972683/320000000)) p9k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k2 : partialSum (adjPanel box9) 24 = (111231519/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(269801713/1280000000)) (t:=(175124363/1280000000)) p9k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k3 : partialSum (adjPanel box9) 32 = (544723699/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(111231519/320000000)) (t:=(99797623/1280000000)) p9k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k4 : partialSum (adjPanel box9) 40 = (288196419/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(544723699/1280000000)) (t:=(31669139/1280000000)) p9k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k5 : partialSum (adjPanel box9) 48 = (116621431/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(288196419/640000000)) (t:=(6714317/1280000000)) p9k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k6 : partialSum (adjPanel box9) 56 = (584563181/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(116621431/256000000)) (t:=(728013/640000000)) p9k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k7 : partialSum (adjPanel box9) 64 = (584924623/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(584563181/1280000000)) (t:=(180721/640000000)) p9k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k8 : partialSum (adjPanel box9) 72 = (117007083/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(584924623/1280000000)) (t:=(13849/160000000)) p9k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k9 : partialSum (adjPanel box9) 80 = (585083403/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(117007083/256000000)) (t:=(11997/320000000)) p9k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k10 : partialSum (adjPanel box9) 88 = (585131523/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(585083403/1280000000)) (t:=(1203/32000000)) p9k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k11 : partialSum (adjPanel box9) 96 = (585195639/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(585131523/1280000000)) (t:=(16029/320000000)) p9k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k12 : partialSum (adjPanel box9) 104 = (585280157/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(585195639/1280000000)) (t:=(42259/640000000)) p9k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k13 : partialSum (adjPanel box9) 112 = (292696201/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(585280157/1280000000)) (t:=(22449/256000000)) p9k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k14 : partialSum (adjPanel box9) 120 = (29277147/64000000) :=
  (append_part (offset:=112) (length:=8) (s:=(292696201/640000000)) (t:=(75269/640000000)) p9k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k15 : partialSum (adjPanel box9) 128 = (585748821/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(29277147/64000000)) (t:=(205881/1280000000)) p9k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k16 : partialSum (adjPanel box9) 136 = (586003917/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(585748821/1280000000)) (t:=(31887/160000000)) p9k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k17 : partialSum (adjPanel box9) 144 = (117258141/256000000) :=
  (append_part (offset:=136) (length:=8) (s:=(586003917/1280000000)) (t:=(71697/320000000)) p9k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k18 : partialSum (adjPanel box9) 152 = (586611049/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(117258141/256000000)) (t:=(40043/160000000)) p9k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p9k19 : partialSum (adjPanel box9) 160 = (586966813/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(586611049/1280000000)) (t:=(88941/320000000)) p9k18 (by decide +kernel)).trans (by decide +kernel)

theorem price9 : AdjointPrice (9/500) (1/20) box9 (23/100) (1/2) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box9) = (586966813/1280000000) from p9k19]
  decide +kernel

def box10 : Box := ⟨(73/125),(329/500),(41/2),(321/1000)⟩
private theorem p10k0 : partialSum (adjPanel box10) 8 = (69682473/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(69682473/1280000000)) (rfl : partialSum (adjPanel box10) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p10k1 : partialSum (adjPanel box10) 16 = (135181651/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(69682473/1280000000)) (t:=(200680829/1280000000)) p10k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k2 : partialSum (adjPanel box10) 24 = (92866707/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(135181651/640000000)) (t:=(193970233/1280000000)) p10k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k3 : partialSum (adjPanel box10) 32 = (584251687/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(92866707/256000000)) (t:=(14989769/160000000)) p10k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k4 : partialSum (adjPanel box10) 40 = (123813833/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(584251687/1280000000)) (t:=(17408739/640000000)) p10k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k5 : partialSum (adjPanel box10) 48 = (125304079/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(123813833/256000000)) (t:=(745123/128000000)) p10k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k6 : partialSum (adjPanel box10) 56 = (628144549/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(125304079/256000000)) (t:=(812077/640000000)) p10k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k7 : partialSum (adjPanel box10) 64 = (157137397/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(628144549/1280000000)) (t:=(405039/1280000000)) p10k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k8 : partialSum (adjPanel box10) 72 = (628676937/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(157137397/320000000)) (t:=(127349/1280000000)) p10k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k9 : partialSum (adjPanel box10) 80 = (157182703/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(628676937/1280000000)) (t:=(431/10240000)) p10k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k10 : partialSum (adjPanel box10) 88 = (39299083/80000000) :=
  (append_part (offset:=80) (length:=8) (s:=(157182703/320000000)) (t:=(13629/320000000)) p10k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k11 : partialSum (adjPanel box10) 96 = (628857371/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(39299083/80000000)) (t:=(72043/1280000000)) p10k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k12 : partialSum (adjPanel box10) 104 = (628953097/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(628857371/1280000000)) (t:=(47863/640000000)) p10k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k13 : partialSum (adjPanel box10) 112 = (15727023/32000000) :=
  (append_part (offset:=104) (length:=8) (s:=(628953097/1280000000)) (t:=(127823/1280000000)) p10k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k14 : partialSum (adjPanel box10) 120 = (15731309/32000000) :=
  (append_part (offset:=112) (length:=8) (s:=(15727023/32000000)) (t:=(2143/16000000)) p10k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k15 : partialSum (adjPanel box10) 128 = (629488031/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(15731309/32000000)) (t:=(235671/1280000000)) p10k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k16 : partialSum (adjPanel box10) 136 = (629776403/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(629488031/1280000000)) (t:=(72093/320000000)) p10k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k17 : partialSum (adjPanel box10) 144 = (630100167/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(629776403/1280000000)) (t:=(80941/320000000)) p10k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k18 : partialSum (adjPanel box10) 152 = (630462571/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(630100167/1280000000)) (t:=(90601/320000000)) p10k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p10k19 : partialSum (adjPanel box10) 160 = (630865759/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(630462571/1280000000)) (t:=(100797/320000000)) p10k18 (by decide +kernel)).trans (by decide +kernel)

theorem price10 : AdjointPrice (9/500) (1/20) box10 (23/100) (1/2) (841/1000) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box10) = (630865759/1280000000) from p10k19]
  decide +kernel

def box11 : Box := ⟨(329/500),(183/250),(41/2),(179/500)⟩
private theorem p11k0 : partialSum (adjPanel box11) 8 = (65057227/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(65057227/1280000000)) (rfl : partialSum (adjPanel box11) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p11k1 : partialSum (adjPanel box11) 16 = (53248379/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(65057227/1280000000)) (t:=(50296167/320000000)) p11k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k2 : partialSum (adjPanel box11) 24 = (120469557/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(53248379/256000000)) (t:=(215636333/1280000000)) p11k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k3 : partialSum (adjPanel box11) 32 = (310101827/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(120469557/320000000)) (t:=(69162713/640000000)) p11k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k4 : partialSum (adjPanel box11) 40 = (329325509/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(310101827/640000000)) (t:=(9611841/320000000)) p11k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k5 : partialSum (adjPanel box11) 48 = (166740213/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(329325509/640000000)) (t:=(4154917/640000000)) p11k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k6 : partialSum (adjPanel box11) 56 = (66878561/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(166740213/320000000)) (t:=(912379/640000000)) p11k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k7 : partialSum (adjPanel box11) 64 = (167310877/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(66878561/128000000)) (t:=(228949/640000000)) p11k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k8 : partialSum (adjPanel box11) 72 = (133877667/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(167310877/320000000)) (t:=(144827/1280000000)) p11k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k9 : partialSum (adjPanel box11) 80 = (669449603/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(133877667/256000000)) (t:=(15317/320000000)) p11k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k10 : partialSum (adjPanel box11) 88 = (334755679/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(669449603/1280000000)) (t:=(12351/256000000)) p11k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k11 : partialSum (adjPanel box11) 96 = (669594093/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(334755679/640000000)) (t:=(16547/256000000)) p11k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k12 : partialSum (adjPanel box11) 104 = (334852019/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(669594093/1280000000)) (t:=(21989/256000000)) p11k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k13 : partialSum (adjPanel box11) 112 = (669850897/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(334852019/640000000)) (t:=(146859/1280000000)) p11k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k14 : partialSum (adjPanel box11) 120 = (670049289/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(669850897/1280000000)) (t:=(24799/160000000)) p11k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k15 : partialSum (adjPanel box11) 128 = (670321971/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(670049289/1280000000)) (t:=(136341/640000000)) p11k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k16 : partialSum (adjPanel box11) 136 = (670655767/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(670321971/1280000000)) (t:=(83449/320000000)) p11k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k17 : partialSum (adjPanel box11) 144 = (335515953/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(670655767/1280000000)) (t:=(376139/1280000000)) p11k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k18 : partialSum (adjPanel box11) 152 = (5371621/10240000) :=
  (append_part (offset:=144) (length:=8) (s:=(335515953/640000000)) (t:=(420719/1280000000)) p11k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p11k19 : partialSum (adjPanel box11) 160 = (671920733/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(5371621/10240000)) (t:=(117027/320000000)) p11k18 (by decide +kernel)).trans (by decide +kernel)

theorem price11 : AdjointPrice (9/500) (1/20) box11 (23/100) (1/2) (349/500) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box11) = (671920733/1280000000) from p11k19]
  decide +kernel

def box12 : Box := ⟨(183/250),(769/1000),(104/5),(37/100)⟩
private theorem p12k0 : partialSum (adjPanel box12) 8 = (5706387/128000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(5706387/128000000)) (rfl : partialSum (adjPanel box12) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p12k1 : partialSum (adjPanel box12) 16 = (233092433/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(5706387/128000000)) (t:=(176028563/1280000000)) p12k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k2 : partialSum (adjPanel box12) 24 = (210318977/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(233092433/1280000000)) (t:=(187545521/1280000000)) p12k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k3 : partialSum (adjPanel box12) 32 = (274822677/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(210318977/640000000)) (t:=(645037/6400000)) p12k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k4 : partialSum (adjPanel box12) 40 = (146855479/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(274822677/640000000)) (t:=(18888281/640000000)) p12k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k5 : partialSum (adjPanel box12) 48 = (119118487/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(146855479/320000000)) (t:=(8170519/1280000000)) p12k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k6 : partialSum (adjPanel box12) 56 = (298691263/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(119118487/256000000)) (t:=(1790091/1280000000)) p12k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k7 : partialSum (adjPanel box12) 64 = (597841051/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(298691263/640000000)) (t:=(18341/51200000)) p12k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k8 : partialSum (adjPanel box12) 72 = (597979433/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(597841051/1280000000)) (t:=(69191/640000000)) p12k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k9 : partialSum (adjPanel box12) 80 = (598041301/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(597979433/1280000000)) (t:=(15467/320000000)) p12k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k10 : partialSum (adjPanel box12) 88 = (598103881/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(598041301/1280000000)) (t:=(3129/64000000)) p12k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k11 : partialSum (adjPanel box12) 96 = (18693343/40000000) :=
  (append_part (offset:=88) (length:=8) (s:=(598103881/1280000000)) (t:=(16619/256000000)) p12k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k12 : partialSum (adjPanel box12) 104 = (7478719/16000000) :=
  (append_part (offset:=96) (length:=8) (s:=(18693343/40000000)) (t:=(6909/80000000)) p12k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k13 : partialSum (adjPanel box12) 112 = (37402787/80000000) :=
  (append_part (offset:=104) (length:=8) (s:=(7478719/16000000)) (t:=(1149/10000000)) p12k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k14 : partialSum (adjPanel box12) 120 = (149660629/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(37402787/80000000)) (t:=(49481/320000000)) p12k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k15 : partialSum (adjPanel box12) 128 = (299456107/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(149660629/320000000)) (t:=(134849/640000000)) p12k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k16 : partialSum (adjPanel box12) 136 = (3745357/8000000) :=
  (append_part (offset:=128) (length:=8) (s:=(299456107/640000000)) (t:=(172453/640000000)) p12k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k17 : partialSum (adjPanel box12) 144 = (299823213/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(3745357/8000000)) (t:=(194653/640000000)) p12k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k18 : partialSum (adjPanel box12) 152 = (150020709/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(299823213/640000000)) (t:=(43641/128000000)) p12k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p12k19 : partialSum (adjPanel box12) 160 = (18767763/40000000) :=
  (append_part (offset:=152) (length:=8) (s:=(150020709/320000000)) (t:=(24279/64000000)) p12k18 (by decide +kernel)).trans (by decide +kernel)

theorem price12 : AdjointPrice (9/500) (1/20) box12 (23/100) (3/10) (77/100) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box12) = (18767763/40000000) from p12k19]
  decide +kernel

def box13 : Box := ⟨(769/1000),(403/500),(104/5),(97/250)⟩
private theorem p13k0 : partialSum (adjPanel box13) 8 = (55232919/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(55232919/1280000000)) (rfl : partialSum (adjPanel box13) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p13k1 : partialSum (adjPanel box13) 16 = (231090429/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(55232919/1280000000)) (t:=(17585751/128000000)) p13k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k2 : partialSum (adjPanel box13) 24 = (214228587/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(231090429/1280000000)) (t:=(39473349/256000000)) p13k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k3 : partialSum (adjPanel box13) 32 = (886601/2000000) :=
  (append_part (offset:=24) (length:=8) (s:=(214228587/640000000)) (t:=(69483733/640000000)) p13k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k4 : partialSum (adjPanel box13) 40 = (607355127/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(886601/2000000)) (t:=(39930487/1280000000)) p13k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k5 : partialSum (adjPanel box13) 48 = (38503399/80000000) :=
  (append_part (offset:=40) (length:=8) (s:=(607355127/1280000000)) (t:=(8699257/1280000000)) p13k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k6 : partialSum (adjPanel box13) 56 = (617971029/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(38503399/80000000)) (t:=(383329/256000000)) p13k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k7 : partialSum (adjPanel box13) 64 = (309232163/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(617971029/1280000000)) (t:=(493297/1280000000)) p13k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k8 : partialSum (adjPanel box13) 72 = (618613613/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(309232163/640000000)) (t:=(149287/1280000000)) p13k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k9 : partialSum (adjPanel box13) 80 = (618680923/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(618613613/1280000000)) (t:=(6731/128000000)) p13k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k10 : partialSum (adjPanel box13) 88 = (123749713/256000000) :=
  (append_part (offset:=80) (length:=8) (s:=(618680923/1280000000)) (t:=(33821/640000000)) p13k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k11 : partialSum (adjPanel box13) 96 = (618839221/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(123749713/256000000)) (t:=(2833/40000000)) p13k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k12 : partialSum (adjPanel box13) 104 = (309479791/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(618839221/1280000000)) (t:=(120361/1280000000)) p13k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k13 : partialSum (adjPanel box13) 112 = (309560249/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(309479791/640000000)) (t:=(40229/320000000)) p13k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k14 : partialSum (adjPanel box13) 120 = (619336777/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(309560249/640000000)) (t:=(216279/1280000000)) p13k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k15 : partialSum (adjPanel box13) 128 = (619632801/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(619336777/1280000000)) (t:=(37003/160000000)) p13k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k16 : partialSum (adjPanel box13) 136 = (2421921/5000000) :=
  (append_part (offset:=128) (length:=8) (s:=(619632801/1280000000)) (t:=(15159/51200000)) p13k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k17 : partialSum (adjPanel box13) 144 = (31021987/64000000) :=
  (append_part (offset:=136) (length:=8) (s:=(2421921/5000000)) (t:=(106991/320000000)) p13k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k18 : partialSum (adjPanel box13) 152 = (62091997/128000000) :=
  (append_part (offset:=144) (length:=8) (s:=(31021987/64000000)) (t:=(48023/128000000)) p13k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p13k19 : partialSum (adjPanel box13) 160 = (77681857/160000000) :=
  (append_part (offset:=152) (length:=8) (s:=(62091997/128000000)) (t:=(267443/640000000)) p13k18 (by decide +kernel)).trans (by decide +kernel)

theorem price13 : AdjointPrice (9/500) (1/20) box13 (23/100) (3/10) (143/200) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box13) = (77681857/160000000) from p13k19]
  decide +kernel

def box14 : Box := ⟨(183/250),(403/500),(102/5),(343/1000)⟩
private theorem p14k0 : partialSum (adjPanel box14) 8 = (27676369/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(27676369/640000000)) (rfl : partialSum (adjPanel box14) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p14k1 : partialSum (adjPanel box14) 16 = (214393699/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(27676369/640000000)) (t:=(159040961/1280000000)) p14k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k2 : partialSum (adjPanel box14) 24 = (73245687/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(214393699/1280000000)) (t:=(9489671/80000000)) p14k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k3 : partialSum (adjPanel box14) 32 = (117009181/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(73245687/256000000)) (t:=(101808289/1280000000)) p14k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k4 : partialSum (adjPanel box14) 40 = (503775233/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(117009181/320000000)) (t:=(35738509/1280000000)) p14k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k5 : partialSum (adjPanel box14) 48 = (511532551/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(503775233/1280000000)) (t:=(3878659/640000000)) p14k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k6 : partialSum (adjPanel box14) 56 = (513243253/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(511532551/1280000000)) (t:=(855351/640000000)) p14k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k7 : partialSum (adjPanel box14) 64 = (4109439/10240000) :=
  (append_part (offset:=56) (length:=8) (s:=(513243253/1280000000)) (t:=(218311/640000000)) p14k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k8 : partialSum (adjPanel box14) 72 = (256907241/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(4109439/10240000)) (t:=(134607/1280000000)) p14k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k9 : partialSum (adjPanel box14) 80 = (256935913/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(256907241/640000000)) (t:=(7/156250)) p14k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k10 : partialSum (adjPanel box14) 88 = (256964689/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(256935913/640000000)) (t:=(3597/80000000)) p14k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k11 : partialSum (adjPanel box14) 96 = (102801317/256000000) :=
  (append_part (offset:=88) (length:=8) (s:=(256964689/640000000)) (t:=(77207/1280000000)) p14k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k12 : partialSum (adjPanel box14) 104 = (128527431/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(102801317/256000000)) (t:=(103139/1280000000)) p14k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k13 : partialSum (adjPanel box14) 112 = (514247507/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(128527431/320000000)) (t:=(137783/1280000000)) p14k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k14 : partialSum (adjPanel box14) 120 = (514434287/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(514247507/1280000000)) (t:=(9339/64000000)) p14k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k15 : partialSum (adjPanel box14) 128 = (514691061/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(514434287/1280000000)) (t:=(128387/640000000)) p14k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k16 : partialSum (adjPanel box14) 136 = (4120013/10240000) :=
  (append_part (offset:=128) (length:=8) (s:=(514691061/1280000000)) (t:=(77641/320000000)) p14k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k17 : partialSum (adjPanel box14) 144 = (128837861/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(4120013/10240000)) (t:=(349819/1280000000)) p14k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k18 : partialSum (adjPanel box14) 152 = (128935713/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(128837861/320000000)) (t:=(24463/80000000)) p14k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p14k19 : partialSum (adjPanel box14) 160 = (516178183/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(128935713/320000000)) (t:=(435331/1280000000)) p14k18 (by decide +kernel)).trans (by decide +kernel)

theorem price14 : AdjointPrice (9/500) (1/20) box14 (23/100) (1/2) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box14) = (516178183/1280000000) from p14k19]
  decide +kernel

def box15 : Box := ⟨(509/1000),(403/500),(87/5),(139/500)⟩
private theorem p15k0 : partialSum (adjPanel box15) 8 = (20473279/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(20473279/320000000)) (rfl : partialSum (adjPanel box15) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p15k1 : partialSum (adjPanel box15) 16 = (318631519/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(20473279/320000000)) (t:=(236738403/1280000000)) p15k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k2 : partialSum (adjPanel box15) 24 = (133213661/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(318631519/1280000000)) (t:=(342757/2048000)) p15k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k3 : partialSum (adjPanel box15) 32 = (166302493/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(133213661/320000000)) (t:=(517013/5000000)) p15k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k4 : partialSum (adjPanel box15) 40 = (355180901/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(166302493/320000000)) (t:=(4515183/128000000)) p15k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k5 : partialSum (adjPanel box15) 48 = (360402039/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(355180901/640000000)) (t:=(2610569/320000000)) p15k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k6 : partialSum (adjPanel box15) 56 = (723256207/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(360402039/640000000)) (t:=(2452129/1280000000)) p15k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k7 : partialSum (adjPanel box15) 64 = (72391421/128000000) :=
  (append_part (offset:=56) (length:=8) (s:=(723256207/1280000000)) (t:=(658003/1280000000)) p15k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k8 : partialSum (adjPanel box15) 72 = (724129271/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(72391421/128000000)) (t:=(215061/1280000000)) p15k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k9 : partialSum (adjPanel box15) 80 = (362112507/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(724129271/1280000000)) (t:=(95743/1280000000)) p15k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k10 : partialSum (adjPanel box15) 88 = (362147179/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(362112507/640000000)) (t:=(2167/40000000)) p15k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k11 : partialSum (adjPanel box15) 96 = (362195657/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(362147179/640000000)) (t:=(24239/320000000)) p15k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k12 : partialSum (adjPanel box15) 104 = (724528971/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(362195657/640000000)) (t:=(137657/1280000000)) p15k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k13 : partialSum (adjPanel box15) 112 = (181180843/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(724528971/1280000000)) (t:=(194401/1280000000)) p15k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k14 : partialSum (adjPanel box15) 120 = (22654771/40000000) :=
  (append_part (offset:=112) (length:=8) (s:=(181180843/320000000)) (t:=(2293/12800000)) p15k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k15 : partialSum (adjPanel box15) 128 = (36260733/64000000) :=
  (append_part (offset:=120) (length:=8) (s:=(22654771/40000000)) (t:=(65497/320000000)) p15k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k16 : partialSum (adjPanel box15) 136 = (18137787/32000000) :=
  (append_part (offset:=128) (length:=8) (s:=(36260733/64000000)) (t:=(14841/64000000)) p15k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k17 : partialSum (adjPanel box15) 144 = (181461051/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(18137787/32000000)) (t:=(83181/320000000)) p15k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k18 : partialSum (adjPanel box15) 152 = (726216959/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(181461051/320000000)) (t:=(74551/256000000)) p15k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p15k19 : partialSum (adjPanel box15) 160 = (726630131/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(726216959/1280000000)) (t:=(103293/320000000)) p15k18 (by decide +kernel)).trans (by decide +kernel)

theorem price15 : AdjointPrice (9/500) (1/20) box15 (23/100) 1 (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box15) = (726630131/1280000000) from p15k19]
  decide +kernel

end Borcea.ScaledDrift.Window.M450
