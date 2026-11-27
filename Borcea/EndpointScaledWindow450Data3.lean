import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box46 : Box := ⟨(403/500),(7/5),(199/10),(501/1000)⟩

def box47 : Box := ⟨(403/500),(1103/1000),(92/5),(9/25)⟩
private theorem p47k0 : partialSum (adjPanel box47) 8 = (11197583/256000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(11197583/256000000)) (rfl : partialSum (adjPanel box47) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p47k1 : partialSum (adjPanel box47) 16 = (43979073/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(11197583/256000000)) (t:=(3278149/25600000)) p47k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k2 : partialSum (adjPanel box47) 24 = (48037411/160000000) :=
  (append_part (offset:=16) (length:=8) (s:=(43979073/256000000)) (t:=(164403923/1280000000)) p47k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k3 : partialSum (adjPanel box47) 32 = (101345531/256000000) :=
  (append_part (offset:=24) (length:=8) (s:=(48037411/160000000)) (t:=(122428367/1280000000)) p47k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k4 : partialSum (adjPanel box47) 40 = (552749697/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(101345531/256000000)) (t:=(23011021/640000000)) p47k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k5 : partialSum (adjPanel box47) 48 = (281675091/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(552749697/1280000000)) (t:=(2120097/256000000)) p47k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k6 : partialSum (adjPanel box47) 56 = (56581881/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(281675091/640000000)) (t:=(617157/320000000)) p47k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k7 : partialSum (adjPanel box47) 64 = (566474783/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(56581881/128000000)) (t:=(655973/1280000000)) p47k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k8 : partialSum (adjPanel box47) 72 = (566691781/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(566474783/1280000000)) (t:=(108499/640000000)) p47k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k9 : partialSum (adjPanel box47) 80 = (56678537/128000000) :=
  (append_part (offset:=72) (length:=8) (s:=(566691781/1280000000)) (t:=(93589/1280000000)) p47k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k10 : partialSum (adjPanel box47) 88 = (566861951/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(56678537/128000000)) (t:=(76581/1280000000)) p47k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k11 : partialSum (adjPanel box47) 96 = (14174189/32000000) :=
  (append_part (offset:=88) (length:=8) (s:=(566861951/1280000000)) (t:=(105609/1280000000)) p47k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k12 : partialSum (adjPanel box47) 104 = (113422881/256000000) :=
  (append_part (offset:=96) (length:=8) (s:=(14174189/32000000)) (t:=(29369/256000000)) p47k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k13 : partialSum (adjPanel box47) 112 = (70915239/160000000) :=
  (append_part (offset:=104) (length:=8) (s:=(113422881/256000000)) (t:=(207507/1280000000)) p47k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k14 : partialSum (adjPanel box47) 120 = (567602107/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(70915239/160000000)) (t:=(56039/256000000)) p47k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k15 : partialSum (adjPanel box47) 128 = (56792537/128000000) :=
  (append_part (offset:=120) (length:=8) (s:=(567602107/1280000000)) (t:=(323263/1280000000)) p47k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k16 : partialSum (adjPanel box47) 136 = (568292713/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(56792537/128000000)) (t:=(367343/1280000000)) p47k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k17 : partialSum (adjPanel box47) 144 = (71088369/160000000) :=
  (append_part (offset:=136) (length:=8) (s:=(568292713/1280000000)) (t:=(414239/1280000000)) p47k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k18 : partialSum (adjPanel box47) 152 = (284585597/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(71088369/160000000)) (t:=(232121/640000000)) p47k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p47k19 : partialSum (adjPanel box47) 160 = (28484399/64000000) :=
  (append_part (offset:=152) (length:=8) (s:=(284585597/640000000)) (t:=(258393/640000000)) p47k18 (by decide +kernel)).trans (by decide +kernel)

theorem price47 : AdjointPrice (9/500) (1/20) box47 (23/100) (33/40) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box47) = (28484399/64000000) from p47k19]
  decide +kernel

def box48 : Box := ⟨(1103/1000),(7/5),(191/10),(11/25)⟩
private theorem p48k0 : partialSum (adjPanel box48) 8 = (38721857/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(38721857/1280000000)) (rfl : partialSum (adjPanel box48) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p48k1 : partialSum (adjPanel box48) 16 = (77212433/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(38721857/1280000000)) (t:=(115703009/1280000000)) p48k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k2 : partialSum (adjPanel box48) 24 = (141582337/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(77212433/640000000)) (t:=(4023119/40000000)) p48k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k3 : partialSum (adjPanel box48) 32 = (402796971/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(141582337/640000000)) (t:=(119632297/1280000000)) p48k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k4 : partialSum (adjPanel box48) 40 = (56707661/160000000) :=
  (append_part (offset:=32) (length:=8) (s:=(402796971/1280000000)) (t:=(50864317/1280000000)) p48k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k5 : partialSum (adjPanel box48) 48 = (465708717/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(56707661/160000000)) (t:=(12047429/1280000000)) p48k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k6 : partialSum (adjPanel box48) 56 = (234286933/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(465708717/1280000000)) (t:=(2865149/1280000000)) p48k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k7 : partialSum (adjPanel box48) 64 = (23467683/64000000) :=
  (append_part (offset:=56) (length:=8) (s:=(234286933/640000000)) (t:=(389897/640000000)) p48k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k8 : partialSum (adjPanel box48) 72 = (234802847/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(23467683/64000000)) (t:=(126017/640000000)) p48k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k9 : partialSum (adjPanel box48) 80 = (46971197/128000000) :=
  (append_part (offset:=72) (length:=8) (s:=(234802847/640000000)) (t:=(26569/320000000)) p48k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k10 : partialSum (adjPanel box48) 88 = (234907153/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(46971197/128000000)) (t:=(1599/20000000)) p48k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k11 : partialSum (adjPanel box48) 96 = (469956783/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(234907153/640000000)) (t:=(142477/1280000000)) p48k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k12 : partialSum (adjPanel box48) 104 = (235077257/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(469956783/1280000000)) (t:=(197731/1280000000)) p48k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k13 : partialSum (adjPanel box48) 112 = (11760797/32000000) :=
  (append_part (offset:=104) (length:=8) (s:=(235077257/640000000)) (t:=(138683/640000000)) p48k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k14 : partialSum (adjPanel box48) 120 = (235413681/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(11760797/32000000)) (t:=(197741/640000000)) p48k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k15 : partialSum (adjPanel box48) 128 = (471317367/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(235413681/640000000)) (t:=(98001/256000000)) p48k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k16 : partialSum (adjPanel box48) 136 = (471880423/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(471317367/1280000000)) (t:=(35191/80000000)) p48k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k17 : partialSum (adjPanel box48) 144 = (472522391/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(471880423/1280000000)) (t:=(40123/80000000)) p48k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k18 : partialSum (adjPanel box48) 152 = (473248391/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(472522391/1280000000)) (t:=(363/640000)) p48k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p48k19 : partialSum (adjPanel box48) 160 = (474063543/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(473248391/1280000000)) (t:=(50947/80000000)) p48k18 (by decide +kernel)).trans (by decide +kernel)

theorem price48 : AdjointPrice (9/500) (1/20) box48 (23/100) (663/1000) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box48) = (474063543/1280000000) from p48k19]
  decide +kernel

def box49 : Box := ⟨(1103/1000),(7/5),(179/10),(393/1000)⟩
private theorem p49k0 : partialSum (adjPanel box49) 8 = (38839213/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(38839213/1280000000)) (rfl : partialSum (adjPanel box49) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p49k1 : partialSum (adjPanel box49) 16 = (141846033/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(38839213/1280000000)) (t:=(5150341/64000000)) p49k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k2 : partialSum (adjPanel box49) 24 = (236433891/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(141846033/1280000000)) (t:=(47293929/640000000)) p49k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k3 : partialSum (adjPanel box49) 32 = (306858237/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(236433891/1280000000)) (t:=(35212173/640000000)) p49k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k4 : partialSum (adjPanel box49) 40 = (352174921/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(306858237/1280000000)) (t:=(11329171/320000000)) p49k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k5 : partialSum (adjPanel box49) 48 = (363839943/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(352174921/1280000000)) (t:=(5832511/640000000)) p49k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k6 : partialSum (adjPanel box49) 56 = (366649881/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(363839943/1280000000)) (t:=(1404969/640000000)) p49k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k7 : partialSum (adjPanel box49) 64 = (183707751/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(366649881/1280000000)) (t:=(765621/1280000000)) p49k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k8 : partialSum (adjPanel box49) 72 = (183832949/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(183707751/640000000)) (t:=(62599/320000000)) p49k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k9 : partialSum (adjPanel box49) 80 = (367772767/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(183832949/640000000)) (t:=(106869/1280000000)) p49k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k10 : partialSum (adjPanel box49) 88 = (183930907/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(367772767/1280000000)) (t:=(89047/1280000000)) p49k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k11 : partialSum (adjPanel box49) 96 = (91996791/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(183930907/640000000)) (t:=(2507/25600000)) p49k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k12 : partialSum (adjPanel box49) 104 = (368164889/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(91996791/320000000)) (t:=(7109/51200000)) p49k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k13 : partialSum (adjPanel box49) 112 = (184211087/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(368164889/1280000000)) (t:=(51457/256000000)) p49k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k14 : partialSum (adjPanel box49) 120 = (368747347/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(184211087/640000000)) (t:=(325173/1280000000)) p49k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k15 : partialSum (adjPanel box49) 128 = (369121973/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(368747347/1280000000)) (t:=(187313/640000000)) p49k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k16 : partialSum (adjPanel box49) 136 = (369549271/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(369121973/1280000000)) (t:=(213649/640000000)) p49k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k17 : partialSum (adjPanel box49) 144 = (74006651/256000000) :=
  (append_part (offset:=136) (length:=8) (s:=(369549271/1280000000)) (t:=(30249/80000000)) p49k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k18 : partialSum (adjPanel box49) 152 = (18528887/64000000) :=
  (append_part (offset:=144) (length:=8) (s:=(74006651/256000000)) (t:=(108897/256000000)) p49k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p49k19 : partialSum (adjPanel box49) 160 = (371185973/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(18528887/64000000)) (t:=(608233/1280000000)) p49k18 (by decide +kernel)).trans (by decide +kernel)

theorem price49 : AdjointPrice (9/500) (1/20) box49 (23/100) (33/40) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box49) = (371185973/1280000000) from p49k19]
  decide +kernel

def box50 : Box := ⟨(403/500),(1103/1000),(79/5),(309/1000)⟩
private theorem p50k0 : partialSum (adjPanel box50) 8 = (30209453/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(30209453/640000000)) (rfl : partialSum (adjPanel box50) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p50k1 : partialSum (adjPanel box50) 16 = (218980351/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(30209453/640000000)) (t:=(31712289/256000000)) p50k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k2 : partialSum (adjPanel box50) 24 = (71031563/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(218980351/1280000000)) (t:=(17022183/160000000)) p50k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k3 : partialSum (adjPanel box50) 32 = (13852397/40000000) :=
  (append_part (offset:=24) (length:=8) (s:=(71031563/256000000)) (t:=(88118889/1280000000)) p50k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k4 : partialSum (adjPanel box50) 40 = (247517529/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(13852397/40000000)) (t:=(25879177/640000000)) p50k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k5 : partialSum (adjPanel box50) 48 = (508990223/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(247517529/640000000)) (t:=(2791033/256000000)) p50k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k6 : partialSum (adjPanel box50) 56 = (512483291/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(508990223/1280000000)) (t:=(873267/320000000)) p50k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k7 : partialSum (adjPanel box50) 64 = (513473001/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(512483291/1280000000)) (t:=(98971/128000000)) p50k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k8 : partialSum (adjPanel box50) 72 = (256905191/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(513473001/1280000000)) (t:=(337381/1280000000)) p50k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k9 : partialSum (adjPanel box50) 80 = (64246039/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(256905191/640000000)) (t:=(15793/128000000)) p50k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k10 : partialSum (adjPanel box50) 88 = (257031639/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(64246039/160000000)) (t:=(47483/640000000)) p50k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k11 : partialSum (adjPanel box50) 96 = (514204359/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(257031639/640000000)) (t:=(141081/1280000000)) p50k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k12 : partialSum (adjPanel box50) 104 = (51440271/128000000) :=
  (append_part (offset:=96) (length:=8) (s:=(514204359/1280000000)) (t:=(198351/1280000000)) p50k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k13 : partialSum (adjPanel box50) 112 = (514635881/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(51440271/128000000)) (t:=(233171/1280000000)) p50k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k14 : partialSum (adjPanel box50) 120 = (25745267/64000000) :=
  (append_part (offset:=112) (length:=8) (s:=(514635881/1280000000)) (t:=(269459/1280000000)) p50k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k15 : partialSum (adjPanel box50) 128 = (103042743/256000000) :=
  (append_part (offset:=120) (length:=8) (s:=(25745267/64000000)) (t:=(2467/10240000)) p50k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k16 : partialSum (adjPanel box50) 136 = (515563359/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(103042743/256000000)) (t:=(87411/320000000)) p50k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k17 : partialSum (adjPanel box50) 144 = (103191429/256000000) :=
  (append_part (offset:=136) (length:=8) (s:=(515563359/1280000000)) (t:=(196893/640000000)) p50k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k18 : partialSum (adjPanel box50) 152 = (516397693/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(103191429/256000000)) (t:=(110137/320000000)) p50k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p50k19 : partialSum (adjPanel box50) 160 = (516887639/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(516397693/1280000000)) (t:=(244973/640000000)) p50k18 (by decide +kernel)).trans (by decide +kernel)

theorem price50 : AdjointPrice (9/500) (1/20) box50 (23/100) (139/125) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box50) = (516887639/1280000000) from p50k19]
  decide +kernel

def box51 : Box := ⟨(403/500),(1103/1000),(66/5),(159/500)⟩
private theorem p51k0 : partialSum (adjPanel box51) 8 = (74245533/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(74245533/1280000000)) (rfl : partialSum (adjPanel box51) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p51k1 : partialSum (adjPanel box51) 16 = (279322849/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(74245533/1280000000)) (t:=(51269329/320000000)) p51k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k2 : partialSum (adjPanel box51) 24 = (119569201/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(279322849/1280000000)) (t:=(39790791/256000000)) p51k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k3 : partialSum (adjPanel box51) 32 = (322430503/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(119569201/320000000)) (t:=(83292101/640000000)) p51k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k4 : partialSum (adjPanel box51) 40 = (735100083/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(322430503/640000000)) (t:=(90239077/1280000000)) p51k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k5 : partialSum (adjPanel box51) 48 = (152082321/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(735100083/1280000000)) (t:=(12655761/640000000)) p51k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k6 : partialSum (adjPanel box51) 56 = (383760683/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(152082321/256000000)) (t:=(7109761/1280000000)) p51k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k7 : partialSum (adjPanel box51) 64 = (769782693/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(383760683/640000000)) (t:=(2261327/1280000000)) p51k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k8 : partialSum (adjPanel box51) 72 = (770637881/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(769782693/1280000000)) (t:=(213797/320000000)) p51k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k9 : partialSum (adjPanel box51) 80 = (385525253/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(770637881/1280000000)) (t:=(3301/10240000)) p51k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k10 : partialSum (adjPanel box51) 88 = (385641029/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(385525253/640000000)) (t:=(1809/10000000)) p51k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k11 : partialSum (adjPanel box51) 96 = (12054533/20000000) :=
  (append_part (offset:=88) (length:=8) (s:=(385641029/640000000)) (t:=(104027/640000000)) p51k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k12 : partialSum (adjPanel box51) 104 = (385868123/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(12054533/20000000)) (t:=(123067/640000000)) p51k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k13 : partialSum (adjPanel box51) 112 = (6176191/10240000) :=
  (append_part (offset:=104) (length:=8) (s:=(385868123/640000000)) (t:=(287629/1280000000)) p51k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k14 : partialSum (adjPanel box51) 120 = (386177999/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(6176191/10240000)) (t:=(332123/1280000000)) p51k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k15 : partialSum (adjPanel box51) 128 = (154547263/256000000) :=
  (append_part (offset:=120) (length:=8) (s:=(386177999/640000000)) (t:=(380317/1280000000)) p51k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k16 : partialSum (adjPanel box51) 136 = (30926713/51200000) :=
  (append_part (offset:=128) (length:=8) (s:=(154547263/256000000)) (t:=(43151/128000000)) p51k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k17 : partialSum (adjPanel box51) 144 = (193413439/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(30926713/51200000)) (t:=(485931/1280000000)) p51k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k18 : partialSum (adjPanel box51) 152 = (774197641/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(193413439/320000000)) (t:=(108777/256000000)) p51k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p51k19 : partialSum (adjPanel box51) 160 = (774802431/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(774197641/1280000000)) (t:=(60479/128000000)) p51k18 (by decide +kernel)).trans (by decide +kernel)

theorem price51 : AdjointPrice (9/500) (1/20) box51 (23/100) (7/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box51) = (774802431/1280000000) from p51k19]
  decide +kernel

def box52 : Box := ⟨(1103/1000),(7/5),(153/10),(81/200)⟩
private theorem p52k0 : partialSum (adjPanel box52) 8 = (11649571/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(11649571/320000000)) (rfl : partialSum (adjPanel box52) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p52k1 : partialSum (adjPanel box52) 16 = (176923687/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(11649571/320000000)) (t:=(130325403/1280000000)) p52k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k2 : partialSum (adjPanel box52) 24 = (4863023/20000000) :=
  (append_part (offset:=16) (length:=8) (s:=(176923687/1280000000)) (t:=(26861957/256000000)) p52k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k3 : partialSum (adjPanel box52) 32 = (21809029/64000000) :=
  (append_part (offset:=24) (length:=8) (s:=(4863023/20000000)) (t:=(31236777/320000000)) p52k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k4 : partialSum (adjPanel box52) 40 = (254830291/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(21809029/64000000)) (t:=(36740001/640000000)) p52k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k5 : partialSum (adjPanel box52) 48 = (529019957/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(254830291/640000000)) (t:=(1239/81920)) p52k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k6 : partialSum (adjPanel box52) 56 = (133527717/320000000) :=
  (append_part (offset:=48) (length:=8) (s:=(529019957/1280000000)) (t:=(5090911/1280000000)) p52k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k7 : partialSum (adjPanel box52) 64 = (10712281/25600000) :=
  (append_part (offset:=56) (length:=8) (s:=(133527717/320000000)) (t:=(751591/640000000)) p52k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k8 : partialSum (adjPanel box52) 72 = (536144133/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(10712281/25600000)) (t:=(530083/1280000000)) p52k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k9 : partialSum (adjPanel box52) 80 = (536393181/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(536144133/1280000000)) (t:=(31131/160000000)) p52k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k10 : partialSum (adjPanel box52) 88 = (33533763/80000000) :=
  (append_part (offset:=80) (length:=8) (s:=(536393181/1280000000)) (t:=(147027/1280000000)) p52k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k11 : partialSum (adjPanel box52) 96 = (107353381/256000000) :=
  (append_part (offset:=88) (length:=8) (s:=(33533763/80000000)) (t:=(226697/1280000000)) p52k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k12 : partialSum (adjPanel box52) 104 = (6713291/16000000) :=
  (append_part (offset:=96) (length:=8) (s:=(107353381/256000000)) (t:=(2371/10240000)) p52k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k13 : partialSum (adjPanel box52) 112 = (134353237/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(6713291/16000000)) (t:=(87417/320000000)) p52k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k14 : partialSum (adjPanel box52) 120 = (134455131/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(134353237/320000000)) (t:=(50947/160000000)) p52k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k15 : partialSum (adjPanel box52) 128 = (538290671/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(134455131/320000000)) (t:=(470147/1280000000)) p52k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k16 : partialSum (adjPanel box52) 136 = (269414047/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(538290671/1280000000)) (t:=(537423/1280000000)) p52k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k17 : partialSum (adjPanel box52) 144 = (539437281/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(269414047/640000000)) (t:=(609187/1280000000)) p52k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k18 : partialSum (adjPanel box52) 152 = (540123001/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(539437281/1280000000)) (t:=(17143/32000000)) p52k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p52k19 : partialSum (adjPanel box52) 160 = (540890087/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(540123001/1280000000)) (t:=(383543/640000000)) p52k18 (by decide +kernel)).trans (by decide +kernel)

theorem price52 : AdjointPrice (9/500) (1/20) box52 (23/100) (139/125) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box52) = (540890087/1280000000) from p52k19]
  decide +kernel

def box53 : Box := ⟨(1103/1000),(7/5),(129/10),(413/1000)⟩
private theorem p53k0 : partialSum (adjPanel box53) 8 = (56531341/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(56531341/1280000000)) (rfl : partialSum (adjPanel box53) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p53k1 : partialSum (adjPanel box53) 16 = (222818719/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(56531341/1280000000)) (t:=(83143689/640000000)) p53k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k2 : partialSum (adjPanel box53) 24 = (416769059/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(222818719/1280000000)) (t:=(9697517/64000000)) p53k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k3 : partialSum (adjPanel box53) 32 = (320945821/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(416769059/1280000000)) (t:=(225122583/1280000000)) p53k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k4 : partialSum (adjPanel box53) 40 = (47431683/80000000) :=
  (append_part (offset:=32) (length:=8) (s:=(320945821/640000000)) (t:=(58507643/640000000)) p53k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k5 : partialSum (adjPanel box53) 48 = (793621819/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(47431683/80000000)) (t:=(34714891/1280000000)) p53k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k6 : partialSum (adjPanel box53) 56 = (10048333/16000000) :=
  (append_part (offset:=48) (length:=8) (s:=(793621819/1280000000)) (t:=(10244821/1280000000)) p53k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k7 : partialSum (adjPanel box53) 64 = (807239469/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(10048333/16000000)) (t:=(3372829/1280000000)) p53k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k8 : partialSum (adjPanel box53) 72 = (808569283/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(807239469/1280000000)) (t:=(664907/640000000)) p53k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k9 : partialSum (adjPanel box53) 80 = (809219223/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(808569283/1280000000)) (t:=(32497/64000000)) p53k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k10 : partialSum (adjPanel box53) 88 = (404795517/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(809219223/1280000000)) (t:=(371811/1280000000)) p53k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k11 : partialSum (adjPanel box53) 96 = (101237363/160000000) :=
  (append_part (offset:=88) (length:=8) (s:=(404795517/640000000)) (t:=(30787/128000000)) p53k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k12 : partialSum (adjPanel box53) 104 = (810267729/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(101237363/160000000)) (t:=(14753/51200000)) p53k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k13 : partialSum (adjPanel box53) 112 = (81070363/128000000) :=
  (append_part (offset:=104) (length:=8) (s:=(810267729/1280000000)) (t:=(435901/1280000000)) p53k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k14 : partialSum (adjPanel box53) 120 = (40560597/64000000) :=
  (append_part (offset:=112) (length:=8) (s:=(81070363/128000000)) (t:=(50831/128000000)) p53k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k15 : partialSum (adjPanel box53) 128 = (811799193/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(40560597/64000000)) (t:=(587253/1280000000)) p53k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k16 : partialSum (adjPanel box53) 136 = (162494209/256000000) :=
  (append_part (offset:=128) (length:=8) (s:=(811799193/1280000000)) (t:=(167963/320000000)) p53k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k17 : partialSum (adjPanel box53) 144 = (406616581/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(162494209/256000000)) (t:=(762117/1280000000)) p53k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k18 : partialSum (adjPanel box53) 152 = (814092091/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(406616581/640000000)) (t:=(858929/1280000000)) p53k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p53k19 : partialSum (adjPanel box53) 160 = (815053287/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(814092091/1280000000)) (t:=(240299/320000000)) p53k18 (by decide +kernel)).trans (by decide +kernel)

theorem price53 : AdjointPrice (9/500) (1/20) box53 (23/100) (7/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box53) = (815053287/1280000000) from p53k19]
  decide +kernel

def box54 : Box := ⟨(7/5),2,(78/5),(23/100)⟩
private theorem p54k0 : partialSum (adjPanel box54) 8 = (26557053/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(26557053/1280000000)) (rfl : partialSum (adjPanel box54) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p54k1 : partialSum (adjPanel box54) 16 = (67288561/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(26557053/1280000000)) (t:=(10182877/320000000)) p54k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k2 : partialSum (adjPanel box54) 24 = (83646061/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(67288561/1280000000)) (t:=(6543/512000)) p54k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k3 : partialSum (adjPanel box54) 32 = (1381789/20000000) :=
  (append_part (offset:=24) (length:=8) (s:=(83646061/1280000000)) (t:=(957687/256000000)) p54k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k4 : partialSum (adjPanel box54) 40 = (18026497/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(1381789/20000000)) (t:=(1697989/1280000000)) p54k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k5 : partialSum (adjPanel box54) 48 = (2846253/40000000) :=
  (append_part (offset:=40) (length:=8) (s:=(18026497/256000000)) (t:=(947611/1280000000)) p54k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k6 : partialSum (adjPanel box54) 56 = (92121821/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(2846253/40000000)) (t:=(41669/51200000)) p54k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k7 : partialSum (adjPanel box54) 64 = (92921799/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(92121821/1280000000)) (t:=(399989/640000000)) p54k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k8 : partialSum (adjPanel box54) 72 = (46597847/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(92921799/1280000000)) (t:=(54779/256000000)) p54k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k9 : partialSum (adjPanel box54) 80 = (46660633/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(46597847/640000000)) (t:=(31393/320000000)) p54k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k10 : partialSum (adjPanel box54) 88 = (46698689/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(46660633/640000000)) (t:=(4757/80000000)) p54k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k11 : partialSum (adjPanel box54) 96 = (935121/12800000) :=
  (append_part (offset:=88) (length:=8) (s:=(46698689/640000000)) (t:=(57361/640000000)) p54k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k12 : partialSum (adjPanel box54) 104 = (11708523/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(935121/12800000)) (t:=(39021/320000000)) p54k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k13 : partialSum (adjPanel box54) 112 = (11731377/160000000) :=
  (append_part (offset:=104) (length:=8) (s:=(11708523/160000000)) (t:=(11427/80000000)) p54k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k14 : partialSum (adjPanel box54) 120 = (23515903/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(11731377/160000000)) (t:=(53149/320000000)) p54k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k15 : partialSum (adjPanel box54) 128 = (5894171/80000000) :=
  (append_part (offset:=120) (length:=8) (s:=(23515903/320000000)) (t:=(60781/320000000)) p54k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k16 : partialSum (adjPanel box54) 136 = (23645609/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(5894171/80000000)) (t:=(2757/12800000)) p54k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k17 : partialSum (adjPanel box54) 144 = (2372319/32000000) :=
  (append_part (offset:=136) (length:=8) (s:=(23645609/320000000)) (t:=(77581/320000000)) p54k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k18 : partialSum (adjPanel box54) 152 = (23809939/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(2372319/32000000)) (t:=(86749/320000000)) p54k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p54k19 : partialSum (adjPanel box54) 160 = (373537/5000000) :=
  (append_part (offset:=152) (length:=8) (s:=(23809939/320000000)) (t:=(96429/320000000)) p54k18 (by decide +kernel)).trans (by decide +kernel)

theorem price54 : AdjointPrice (9/500) (1/20) box54 0 1 (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box54) = (373537/5000000) from p54k19]
  decide +kernel

def box55 : Box := ⟨(7/5),2,(78/5),(1/4)⟩
private theorem p55k0 : partialSum (adjPanel box55) 8 = (13523953/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(13523953/640000000)) (rfl : partialSum (adjPanel box55) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p55k1 : partialSum (adjPanel box55) 16 = (14040891/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(13523953/640000000)) (t:=(43156549/1280000000)) p55k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k2 : partialSum (adjPanel box55) 24 = (88812831/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(14040891/256000000)) (t:=(2326047/160000000)) p55k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k3 : partialSum (adjPanel box55) 32 = (23690039/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(88812831/1280000000)) (t:=(237893/51200000)) p55k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k4 : partialSum (adjPanel box55) 40 = (97071229/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(23690039/320000000)) (t:=(2311073/1280000000)) p55k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k5 : partialSum (adjPanel box55) 48 = (98502353/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(97071229/1280000000)) (t:=(357781/320000000)) p55k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k6 : partialSum (adjPanel box55) 56 = (4005747/51200000) :=
  (append_part (offset:=48) (length:=8) (s:=(98502353/1280000000)) (t:=(820661/640000000)) p55k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k7 : partialSum (adjPanel box55) 64 = (100973021/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(4005747/51200000)) (t:=(414673/640000000)) p55k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k8 : partialSum (adjPanel box55) 72 = (3164277/40000000) :=
  (append_part (offset:=64) (length:=8) (s:=(100973021/1280000000)) (t:=(283843/1280000000)) p55k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k9 : partialSum (adjPanel box55) 80 = (101387427/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(3164277/40000000)) (t:=(130563/1280000000)) p55k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k10 : partialSum (adjPanel box55) 88 = (50733369/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(101387427/1280000000)) (t:=(79311/1280000000)) p55k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k11 : partialSum (adjPanel box55) 96 = (4063443/51200000) :=
  (append_part (offset:=88) (length:=8) (s:=(50733369/640000000)) (t:=(119337/1280000000)) p55k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k12 : partialSum (adjPanel box55) 104 = (101748971/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(4063443/51200000)) (t:=(10181/80000000)) p55k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k13 : partialSum (adjPanel box55) 112 = (101939999/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(101748971/1280000000)) (t:=(47757/320000000)) p55k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k14 : partialSum (adjPanel box55) 120 = (10216073/128000000) :=
  (append_part (offset:=112) (length:=8) (s:=(101939999/1280000000)) (t:=(220731/1280000000)) p55k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k15 : partialSum (adjPanel box55) 128 = (51206887/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(10216073/128000000)) (t:=(63261/320000000)) p55k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k16 : partialSum (adjPanel box55) 136 = (51350553/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(51206887/640000000)) (t:=(71833/320000000)) p55k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k17 : partialSum (adjPanel box55) 144 = (10302487/128000000) :=
  (append_part (offset:=136) (length:=8) (s:=(51350553/640000000)) (t:=(80941/320000000)) p55k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k18 : partialSum (adjPanel box55) 152 = (51693931/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(10302487/128000000)) (t:=(22687/80000000)) p55k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p55k19 : partialSum (adjPanel box55) 160 = (103791369/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(51693931/640000000)) (t:=(403507/1280000000)) p55k18 (by decide +kernel)).trans (by decide +kernel)

theorem price55 : AdjointPrice (9/500) (1/20) box55 (23/100) 1 (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box55) = (103791369/1280000000) from p55k19]
  decide +kernel

def box56 : Box := ⟨(7/5),2,(78/5),(2/5)⟩
private theorem p56k0 : partialSum (adjPanel box56) 8 = (31381721/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(31381721/1280000000)) (rfl : partialSum (adjPanel box56) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p56k1 : partialSum (adjPanel box56) 16 = (100733617/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(31381721/1280000000)) (t:=(8668987/160000000)) p56k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k2 : partialSum (adjPanel box56) 24 = (77145069/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(100733617/1280000000)) (t:=(53556521/1280000000)) p56k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k3 : partialSum (adjPanel box56) 32 = (191051517/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(77145069/640000000)) (t:=(36761379/1280000000)) p56k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k4 : partialSum (adjPanel box56) 40 = (22575143/128000000) :=
  (append_part (offset:=32) (length:=8) (s:=(191051517/1280000000)) (t:=(34699913/1280000000)) p56k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k5 : partialSum (adjPanel box56) 48 = (60474593/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(22575143/128000000)) (t:=(8073471/640000000)) p56k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k6 : partialSum (adjPanel box56) 56 = (123062713/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(60474593/320000000)) (t:=(2113527/640000000)) p56k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k7 : partialSum (adjPanel box56) 64 = (247371953/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(123062713/640000000)) (t:=(1246527/1280000000)) p56k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k8 : partialSum (adjPanel box56) 72 = (123903709/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(247371953/1280000000)) (t:=(87093/256000000)) p56k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k9 : partialSum (adjPanel box56) 80 = (15500693/80000000) :=
  (append_part (offset:=72) (length:=8) (s:=(123903709/640000000)) (t:=(20367/128000000)) p56k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k10 : partialSum (adjPanel box56) 88 = (248136557/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(15500693/80000000)) (t:=(125469/1280000000)) p56k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k11 : partialSum (adjPanel box56) 96 = (24832821/128000000) :=
  (append_part (offset:=88) (length:=8) (s:=(248136557/1280000000)) (t:=(191653/1280000000)) p56k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k12 : partialSum (adjPanel box56) 104 = (248593373/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(24832821/128000000)) (t:=(265163/1280000000)) p56k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k13 : partialSum (adjPanel box56) 112 = (248906309/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(248593373/1280000000)) (t:=(39117/160000000)) p56k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k14 : partialSum (adjPanel box56) 120 = (249272109/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(248906309/1280000000)) (t:=(1829/6400000)) p56k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k15 : partialSum (adjPanel box56) 128 = (249694869/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(249272109/1280000000)) (t:=(10569/32000000)) p56k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k16 : partialSum (adjPanel box56) 136 = (10007169/51200000) :=
  (append_part (offset:=128) (length:=8) (s:=(249694869/1280000000)) (t:=(121089/320000000)) p56k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k17 : partialSum (adjPanel box56) 144 = (250730433/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(10007169/51200000)) (t:=(68901/160000000)) p56k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k18 : partialSum (adjPanel box56) 152 = (251351017/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(250730433/1280000000)) (t:=(77573/160000000)) p56k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p56k19 : partialSum (adjPanel box56) 160 = (252045709/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(251351017/1280000000)) (t:=(173673/320000000)) p56k18 (by decide +kernel)).trans (by decide +kernel)

theorem price56 : AdjointPrice (9/500) (1/20) box56 (1/4) 1 (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box56) = (252045709/1280000000) from p56k19]
  decide +kernel

def box57 : Box := ⟨(7/5),2,(203/10),(217/500)⟩
private theorem p57k0 : partialSum (adjPanel box57) 8 = (197453/10240000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(197453/10240000)) (rfl : partialSum (adjPanel box57) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p57k1 : partialSum (adjPanel box57) 16 = (41018933/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(197453/10240000)) (t:=(57356241/1280000000)) p57k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k2 : partialSum (adjPanel box57) 24 = (64407661/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(41018933/640000000)) (t:=(2923591/80000000)) p57k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k3 : partialSum (adjPanel box57) 32 = (80385837/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(64407661/640000000)) (t:=(249659/10000000)) p57k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k4 : partialSum (adjPanel box57) 40 = (185747283/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(80385837/640000000)) (t:=(24975609/1280000000)) p57k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k5 : partialSum (adjPanel box57) 48 = (194487891/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(185747283/1280000000)) (t:=(34143/5000000)) p57k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k6 : partialSum (adjPanel box57) 56 = (196517111/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(194487891/1280000000)) (t:=(101461/64000000)) p57k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k7 : partialSum (adjPanel box57) 64 = (197053467/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(196517111/1280000000)) (t:=(134089/320000000)) p57k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k8 : partialSum (adjPanel box57) 72 = (12326839/80000000) :=
  (append_part (offset:=64) (length:=8) (s:=(197053467/1280000000)) (t:=(175957/1280000000)) p57k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k9 : partialSum (adjPanel box57) 80 = (24663943/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(12326839/80000000)) (t:=(2053/32000000)) p57k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k10 : partialSum (adjPanel box57) 88 = (98694817/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(24663943/160000000)) (t:=(7809/128000000)) p57k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k11 : partialSum (adjPanel box57) 96 = (197496709/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(98694817/640000000)) (t:=(4283/51200000)) p57k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k12 : partialSum (adjPanel box57) 104 = (197642933/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(197496709/1280000000)) (t:=(9139/80000000)) p57k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k13 : partialSum (adjPanel box57) 112 = (49460647/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(197642933/1280000000)) (t:=(39931/256000000)) p57k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k14 : partialSum (adjPanel box57) 120 = (198117913/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(49460647/320000000)) (t:=(11013/51200000)) p57k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k15 : partialSum (adjPanel box57) 128 = (39700463/256000000) :=
  (append_part (offset:=120) (length:=8) (s:=(198117913/1280000000)) (t:=(192201/640000000)) p57k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k16 : partialSum (adjPanel box57) 136 = (99484489/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(39700463/256000000)) (t:=(466663/1280000000)) p57k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k17 : partialSum (adjPanel box57) 144 = (99750581/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(99484489/640000000)) (t:=(66523/160000000)) p57k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k18 : partialSum (adjPanel box57) 152 = (40020741/256000000) :=
  (append_part (offset:=144) (length:=8) (s:=(99750581/640000000)) (t:=(602543/1280000000)) p57k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p57k19 : partialSum (adjPanel box57) 160 = (200781553/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(40020741/256000000)) (t:=(84731/160000000)) p57k18 (by decide +kernel)).trans (by decide +kernel)

theorem price57 : AdjointPrice (9/500) (1/20) box57 (2/5) (3/10) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box57) = (200781553/1280000000) from p57k19]
  decide +kernel

def box58 : Box := ⟨(7/5),2,(199/10),(467/1000)⟩
private theorem p58k0 : partialSum (adjPanel box58) 8 = (1046137/51200000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(1046137/51200000)) (rfl : partialSum (adjPanel box58) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p58k1 : partialSum (adjPanel box58) 16 = (23115849/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(1046137/51200000)) (t:=(66309971/1280000000)) p58k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k2 : partialSum (adjPanel box58) 24 = (78110059/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(23115849/320000000)) (t:=(31878361/640000000)) p58k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k3 : partialSum (adjPanel box58) 32 = (211379973/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(78110059/640000000)) (t:=(11031971/256000000)) p58k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k4 : partialSum (adjPanel box58) 40 = (5054903/25600000) :=
  (append_part (offset:=32) (length:=8) (s:=(211379973/1280000000)) (t:=(41365177/1280000000)) p58k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k5 : partialSum (adjPanel box58) 48 = (263486951/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(5054903/25600000)) (t:=(10741801/1280000000)) p58k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k6 : partialSum (adjPanel box58) 56 = (53211797/256000000) :=
  (append_part (offset:=48) (length:=8) (s:=(263486951/1280000000)) (t:=(1286017/640000000)) p58k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k7 : partialSum (adjPanel box58) 64 = (266760241/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(53211797/256000000)) (t:=(87657/160000000)) p58k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k8 : partialSum (adjPanel box58) 72 = (266998587/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(266760241/1280000000)) (t:=(119173/640000000)) p58k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k9 : partialSum (adjPanel box58) 80 = (267105473/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(266998587/1280000000)) (t:=(53443/640000000)) p58k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k10 : partialSum (adjPanel box58) 88 = (267209499/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(267105473/1280000000)) (t:=(52013/640000000)) p58k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k11 : partialSum (adjPanel box58) 96 = (267354743/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(267209499/1280000000)) (t:=(36311/320000000)) p58k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k12 : partialSum (adjPanel box58) 104 = (33444609/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(267354743/1280000000)) (t:=(202129/1280000000)) p58k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k13 : partialSum (adjPanel box58) 112 = (133919489/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(33444609/160000000)) (t:=(141053/640000000)) p58k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k14 : partialSum (adjPanel box58) 120 = (5239/25000) :=
  (append_part (offset:=112) (length:=8) (s:=(133919489/640000000)) (t:=(198911/640000000)) p58k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k15 : partialSum (adjPanel box58) 128 = (134394179/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(5239/25000)) (t:=(275779/640000000)) p58k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k16 : partialSum (adjPanel box58) 136 = (33680089/160000000) :=
  (append_part (offset:=128) (length:=8) (s:=(134394179/640000000)) (t:=(326177/640000000)) p58k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k17 : partialSum (adjPanel box58) 144 = (270192231/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(33680089/160000000)) (t:=(751519/1280000000)) p58k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k18 : partialSum (adjPanel box58) 152 = (2117583/10000000) :=
  (append_part (offset:=144) (length:=8) (s:=(270192231/1280000000)) (t:=(858393/1280000000)) p58k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p58k19 : partialSum (adjPanel box58) 160 = (68006089/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(2117583/10000000)) (t:=(243433/320000000)) p58k18 (by decide +kernel)).trans (by decide +kernel)

theorem price58 : AdjointPrice (9/500) (1/20) box58 (2/5) (2/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box58) = (68006089/320000000) from p58k19]
  decide +kernel

def box59 : Box := ⟨(7/5),(17/10),(37/2),(567/1000)⟩
private theorem p59k0 : partialSum (dirPanel box59) 8 = (314794831/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(314794831/1280000000)) (rfl : partialSum (dirPanel box59) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p59k1 : partialSum (dirPanel box59) 16 = (669585073/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(314794831/1280000000)) (t:=(177395121/640000000)) p59k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k2 : partialSum (dirPanel box59) 24 = (470490339/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(669585073/1280000000)) (t:=(54279121/256000000)) p59k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k3 : partialSum (dirPanel box59) 32 = (1139651803/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(470490339/640000000)) (t:=(1589369/10240000)) p59k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k4 : partialSum (dirPanel box59) 40 = (1187728609/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(1139651803/1280000000)) (t:=(24038403/640000000)) p59k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k5 : partialSum (dirPanel box59) 48 = (1196633943/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1187728609/1280000000)) (t:=(4452667/640000000)) p59k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k6 : partialSum (dirPanel box59) 56 = (299589383/320000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1196633943/1280000000)) (t:=(1723589/1280000000)) p59k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k7 : partialSum (dirPanel box59) 64 = (1198747089/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(299589383/320000000)) (t:=(389557/1280000000)) p59k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k8 : partialSum (dirPanel box59) 72 = (1198858919/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1198747089/1280000000)) (t:=(11183/128000000)) p59k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k9 : partialSum (dirPanel box59) 80 = (599451369/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(1198858919/1280000000)) (t:=(43819/1280000000)) p59k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k10 : partialSum (dirPanel box59) 88 = (1198934853/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(599451369/640000000)) (t:=(6423/256000000)) p59k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k11 : partialSum (dirPanel box59) 96 = (599487409/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(1198934853/1280000000)) (t:=(7993/256000000)) p59k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k12 : partialSum (dirPanel box59) 104 = (299756417/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(599487409/640000000)) (t:=(1017/25600000)) p59k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k13 : partialSum (dirPanel box59) 112 = (74943213/80000000) :=
  (append_part (offset:=104) (length:=8) (s:=(299756417/320000000)) (t:=(3287/64000000)) p59k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k14 : partialSum (dirPanel box59) 120 = (1199174251/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(74943213/80000000)) (t:=(82843/1280000000)) p59k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k15 : partialSum (dirPanel box59) 128 = (1199263531/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(1199174251/1280000000)) (t:=(279/4000000)) p59k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k16 : partialSum (dirPanel box59) 136 = (1199358571/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(1199263531/1280000000)) (t:=(297/4000000)) p59k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k17 : partialSum (dirPanel box59) 144 = (1199459371/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(1199358571/1280000000)) (t:=(63/800000)) p59k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k18 : partialSum (dirPanel box59) 152 = (1199565931/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(1199459371/1280000000)) (t:=(333/4000000)) p59k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p59k19 : partialSum (dirPanel box59) 160 = (1199678251/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(1199565931/1280000000)) (t:=(351/4000000)) p59k18 (by decide +kernel)).trans (by decide +kernel)

theorem price59 : DirectPrice (9/500) (1/20) box59 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box59) = (1199678251/1280000000) from p59k19]
  decide +kernel

def box60 : Box := ⟨(17/10),2,(91/5),(567/1000)⟩
private theorem p60k0 : partialSum (dirPanel box60) 8 = (269633139/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(269633139/1280000000)) (rfl : partialSum (dirPanel box60) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p60k1 : partialSum (dirPanel box60) 16 = (503466107/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(269633139/1280000000)) (t:=(29229121/160000000)) p60k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k2 : partialSum (dirPanel box60) 24 = (318560081/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(503466107/1280000000)) (t:=(26730811/256000000)) p60k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k3 : partialSum (dirPanel box60) 32 = (92804163/160000000) :=
  (append_part (offset:=24) (length:=8) (s:=(318560081/640000000)) (t:=(52656571/640000000)) p60k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k4 : partialSum (dirPanel box60) 40 = (197870007/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(92804163/160000000)) (t:=(12261681/320000000)) p60k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k5 : partialSum (dirPanel box60) 48 = (200160413/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(197870007/320000000)) (t:=(1145203/160000000)) p60k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k6 : partialSum (dirPanel box60) 56 = (80243269/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(200160413/320000000)) (t:=(895519/640000000)) p60k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k7 : partialSum (dirPanel box60) 64 = (802843/1280000) :=
  (append_part (offset:=56) (length:=8) (s:=(80243269/128000000)) (t:=(41031/128000000)) p60k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k8 : partialSum (dirPanel box60) 72 = (100370233/160000000) :=
  (append_part (offset:=64) (length:=8) (s:=(802843/1280000)) (t:=(7429/80000000)) p60k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k9 : partialSum (dirPanel box60) 80 = (200751609/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(100370233/160000000)) (t:=(11143/320000000)) p60k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k10 : partialSum (dirPanel box60) 88 = (803039231/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(200751609/320000000)) (t:=(6559/256000000)) p60k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k11 : partialSum (dirPanel box60) 96 = (803080491/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(803039231/1280000000)) (t:=(2063/64000000)) p60k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k12 : partialSum (dirPanel box60) 104 = (803132953/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(803080491/1280000000)) (t:=(26231/640000000)) p60k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k13 : partialSum (dirPanel box60) 112 = (803201737/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(803132953/1280000000)) (t:=(4299/80000000)) p60k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k14 : partialSum (dirPanel box60) 120 = (803285257/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(803201737/1280000000)) (t:=(261/4000000)) p60k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k15 : partialSum (dirPanel box60) 128 = (803374537/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(803285257/1280000000)) (t:=(279/4000000)) p60k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k16 : partialSum (dirPanel box60) 136 = (803469577/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(803374537/1280000000)) (t:=(297/4000000)) p60k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k17 : partialSum (dirPanel box60) 144 = (803570377/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(803469577/1280000000)) (t:=(63/800000)) p60k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k18 : partialSum (dirPanel box60) 152 = (803676937/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(803570377/1280000000)) (t:=(333/4000000)) p60k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p60k19 : partialSum (dirPanel box60) 160 = (803789257/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(803676937/1280000000)) (t:=(351/4000000)) p60k18 (by decide +kernel)).trans (by decide +kernel)

theorem price60 : DirectPrice (9/500) (1/20) box60 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box60) = (803789257/1280000000) from p60k19]
  decide +kernel

end Borcea.ScaledDrift.Window.M450
