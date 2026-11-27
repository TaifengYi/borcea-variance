import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box61 : Box := ⟨(7/5),(17/10),(159/10),(13/25)⟩
private theorem p61k0 : partialSum (dirPanel box61) 8 = (154957037/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(154957037/640000000)) (rfl : partialSum (dirPanel box61) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p61k1 : partialSum (dirPanel box61) 16 = (635617759/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(154957037/640000000)) (t:=(65140737/256000000)) p61k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k2 : partialSum (dirPanel box61) 24 = (170923403/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(635617759/1280000000)) (t:=(27374907/160000000)) p61k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k3 : partialSum (dirPanel box61) 32 = (515724189/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(170923403/256000000)) (t:=(176831363/1280000000)) p61k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k4 : partialSum (dirPanel box61) 40 = (272483821/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(515724189/640000000)) (t:=(29243453/640000000)) p61k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k5 : partialSum (dirPanel box61) 48 = (1101731193/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(272483821/320000000)) (t:=(11795909/1280000000)) p61k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k6 : partialSum (dirPanel box61) 56 = (1104205489/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1101731193/1280000000)) (t:=(309287/160000000)) p61k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k7 : partialSum (dirPanel box61) 64 = (1104811/1280000) :=
  (append_part (offset:=56) (length:=8) (s:=(1104205489/1280000000)) (t:=(605511/1280000000)) p61k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k8 : partialSum (dirPanel box61) 72 = (8632757/10000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1104811/1280000)) (t:=(22737/160000000)) p61k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k9 : partialSum (dirPanel box61) 80 = (138133557/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(8632757/10000000)) (t:=(1889/32000000)) p61k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k10 : partialSum (dirPanel box61) 88 = (1105109337/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(138133557/160000000)) (t:=(40881/1280000000)) p61k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k11 : partialSum (dirPanel box61) 96 = (1105164621/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(1105109337/1280000000)) (t:=(13821/320000000)) p61k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k12 : partialSum (dirPanel box61) 104 = (27630901/32000000) :=
  (append_part (offset:=96) (length:=8) (s:=(1105164621/1280000000)) (t:=(71419/1280000000)) p61k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k13 : partialSum (dirPanel box61) 112 = (5526569/6400000) :=
  (append_part (offset:=104) (length:=8) (s:=(27630901/32000000)) (t:=(243/4000000)) p61k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k14 : partialSum (dirPanel box61) 120 = (27634933/32000000) :=
  (append_part (offset:=112) (length:=8) (s:=(5526569/6400000)) (t:=(261/4000000)) p61k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k15 : partialSum (dirPanel box61) 128 = (5527433/6400000) :=
  (append_part (offset:=120) (length:=8) (s:=(27634933/32000000)) (t:=(279/4000000)) p61k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k16 : partialSum (dirPanel box61) 136 = (27639541/32000000) :=
  (append_part (offset:=128) (length:=8) (s:=(5527433/6400000)) (t:=(297/4000000)) p61k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k17 : partialSum (dirPanel box61) 144 = (27642061/32000000) :=
  (append_part (offset:=136) (length:=8) (s:=(27639541/32000000)) (t:=(63/800000)) p61k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k18 : partialSum (dirPanel box61) 152 = (1105789/1280000) :=
  (append_part (offset:=144) (length:=8) (s:=(27642061/32000000)) (t:=(333/4000000)) p61k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p61k19 : partialSum (dirPanel box61) 160 = (27647533/32000000) :=
  (append_part (offset:=152) (length:=8) (s:=(1105789/1280000)) (t:=(351/4000000)) p61k18 (by decide +kernel)).trans (by decide +kernel)

theorem price61 : DirectPrice (9/500) (1/20) box61 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box61) = (27647533/32000000) from p61k19]
  decide +kernel

def box62 : Box := ⟨(17/10),2,(78/5),(623/1000)⟩
private theorem p62k0 : partialSum (dirPanel box62) 8 = (278853119/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(278853119/1280000000)) (rfl : partialSum (dirPanel box62) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p62k1 : partialSum (dirPanel box62) 16 = (554212637/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(278853119/1280000000)) (t:=(137679759/640000000)) p62k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k2 : partialSum (dirPanel box62) 24 = (765266357/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(554212637/1280000000)) (t:=(5276343/32000000)) p62k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k3 : partialSum (dirPanel box62) 32 = (967324499/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(765266357/1280000000)) (t:=(101029071/640000000)) p62k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k4 : partialSum (dirPanel box62) 40 = (1027383529/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(967324499/1280000000)) (t:=(6005903/128000000)) p62k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k5 : partialSum (dirPanel box62) 48 = (519819383/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1027383529/1280000000)) (t:=(12255237/1280000000)) p62k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k6 : partialSum (dirPanel box62) 56 = (16284969/20000000) :=
  (append_part (offset:=48) (length:=8) (s:=(519819383/640000000)) (t:=(10397/5120000)) p62k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k7 : partialSum (dirPanel box62) 64 = (521439251/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(16284969/20000000)) (t:=(320243/640000000)) p62k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k8 : partialSum (dirPanel box62) 72 = (521534967/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(521439251/640000000)) (t:=(23929/160000000)) p62k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k9 : partialSum (dirPanel box62) 80 = (1043148071/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(521534967/640000000)) (t:=(78137/1280000000)) p62k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k10 : partialSum (dirPanel box62) 88 = (13039883/16000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1043148071/1280000000)) (t:=(42569/1280000000)) p62k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k11 : partialSum (dirPanel box62) 96 = (521624261/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(13039883/16000000)) (t:=(28941/640000000)) p62k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k12 : partialSum (dirPanel box62) 104 = (521660261/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(521624261/640000000)) (t:=(9/160000)) p62k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k13 : partialSum (dirPanel box62) 112 = (521699141/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(521660261/640000000)) (t:=(243/4000000)) p62k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k14 : partialSum (dirPanel box62) 120 = (521740901/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(521699141/640000000)) (t:=(261/4000000)) p62k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k15 : partialSum (dirPanel box62) 128 = (521785541/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(521740901/640000000)) (t:=(279/4000000)) p62k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k16 : partialSum (dirPanel box62) 136 = (521833061/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(521785541/640000000)) (t:=(297/4000000)) p62k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k17 : partialSum (dirPanel box62) 144 = (521883461/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(521833061/640000000)) (t:=(63/800000)) p62k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k18 : partialSum (dirPanel box62) 152 = (521936741/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(521883461/640000000)) (t:=(333/4000000)) p62k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p62k19 : partialSum (dirPanel box62) 160 = (521992901/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(521936741/640000000)) (t:=(351/4000000)) p62k18 (by decide +kernel)).trans (by decide +kernel)

theorem price62 : DirectPrice (9/500) (1/20) box62 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box62) = (521992901/640000000) from p62k19]
  decide +kernel

def box63 : Box := ⟨(7/5),2,(78/5),(667/1000)⟩

def box64 : Box := ⟨(7/5),(31/20),(127/10),(489/1000)⟩
private theorem p64k0 : partialSum (dirPanel box64) 8 = (309341629/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(309341629/1280000000)) (rfl : partialSum (dirPanel box64) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p64k1 : partialSum (dirPanel box64) 16 = (627893447/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(309341629/1280000000)) (t:=(159275909/640000000)) p64k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k2 : partialSum (dirPanel box64) 24 = (33632381/51200000) :=
  (append_part (offset:=16) (length:=8) (s:=(627893447/1280000000)) (t:=(106458039/640000000)) p64k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k3 : partialSum (dirPanel box64) 32 = (518947889/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(33632381/51200000)) (t:=(197086253/1280000000)) p64k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k4 : partialSum (dirPanel box64) 40 = (56011553/64000000) :=
  (append_part (offset:=32) (length:=8) (s:=(518947889/640000000)) (t:=(41167641/640000000)) p64k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k5 : partialSum (dirPanel box64) 48 = (1139539833/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(56011553/64000000)) (t:=(19308773/1280000000)) p64k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k6 : partialSum (dirPanel box64) 56 = (28605717/32000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1139539833/1280000000)) (t:=(4688847/1280000000)) p64k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k7 : partialSum (dirPanel box64) 64 = (572768221/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(28605717/32000000)) (t:=(653881/640000000)) p64k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k8 : partialSum (dirPanel box64) 72 = (572991187/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(572768221/640000000)) (t:=(111483/320000000)) p64k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k9 : partialSum (dirPanel box64) 80 = (45847251/51200000) :=
  (append_part (offset:=72) (length:=8) (s:=(572991187/640000000)) (t:=(198901/1280000000)) p64k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k10 : partialSum (dirPanel box64) 88 = (45850851/51200000) :=
  (append_part (offset:=80) (length:=8) (s:=(45847251/51200000)) (t:=(9/128000)) p64k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k11 : partialSum (dirPanel box64) 96 = (229267503/256000000) :=
  (append_part (offset:=88) (length:=8) (s:=(45850851/51200000)) (t:=(207/4000000)) p64k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k12 : partialSum (dirPanel box64) 104 = (229281903/256000000) :=
  (append_part (offset:=96) (length:=8) (s:=(229267503/256000000)) (t:=(9/160000)) p64k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k13 : partialSum (dirPanel box64) 112 = (45859491/51200000) :=
  (append_part (offset:=104) (length:=8) (s:=(229281903/256000000)) (t:=(243/4000000)) p64k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k14 : partialSum (dirPanel box64) 120 = (229314159/256000000) :=
  (append_part (offset:=112) (length:=8) (s:=(45859491/51200000)) (t:=(261/4000000)) p64k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k15 : partialSum (dirPanel box64) 128 = (45866403/51200000) :=
  (append_part (offset:=120) (length:=8) (s:=(229314159/256000000)) (t:=(279/4000000)) p64k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k16 : partialSum (dirPanel box64) 136 = (229351023/256000000) :=
  (append_part (offset:=128) (length:=8) (s:=(45866403/51200000)) (t:=(297/4000000)) p64k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k17 : partialSum (dirPanel box64) 144 = (229371183/256000000) :=
  (append_part (offset:=136) (length:=8) (s:=(229351023/256000000)) (t:=(63/800000)) p64k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k18 : partialSum (dirPanel box64) 152 = (45878499/51200000) :=
  (append_part (offset:=144) (length:=8) (s:=(229371183/256000000)) (t:=(333/4000000)) p64k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p64k19 : partialSum (dirPanel box64) 160 = (229414959/256000000) :=
  (append_part (offset:=152) (length:=8) (s:=(45878499/51200000)) (t:=(351/4000000)) p64k18 (by decide +kernel)).trans (by decide +kernel)

theorem price64 : DirectPrice (9/500) (1/20) box64 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box64) = (229414959/256000000) from p64k19]
  decide +kernel

def box65 : Box := ⟨(31/20),(17/10),(63/5),(27/50)⟩
private theorem p65k0 : partialSum (dirPanel box65) 8 = (14665517/64000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(14665517/64000000)) (rfl : partialSum (dirPanel box65) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p65k1 : partialSum (dirPanel box65) 16 = (1464723/3200000) :=
  (append_part (offset:=8) (length:=8) (s:=(14665517/64000000)) (t:=(14628943/64000000)) p65k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k2 : partialSum (dirPanel box65) 24 = (397156207/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(1464723/3200000)) (t:=(104211607/640000000)) p65k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k3 : partialSum (dirPanel box65) 32 = (1007599703/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(397156207/640000000)) (t:=(213287289/1280000000)) p65k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k4 : partialSum (dirPanel box65) 40 = (1091037543/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(1007599703/1280000000)) (t:=(1042973/16000000)) p65k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k5 : partialSum (dirPanel box65) 48 = (277680731/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1091037543/1280000000)) (t:=(19685381/1280000000)) p65k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k6 : partialSum (dirPanel box65) 56 = (111553041/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(277680731/320000000)) (t:=(2403743/640000000)) p65k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k7 : partialSum (dirPanel box65) 64 = (1116882543/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(111553041/128000000)) (t:=(1352133/1280000000)) p65k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k8 : partialSum (dirPanel box65) 72 = (1117352177/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1116882543/1280000000)) (t:=(234817/640000000)) p65k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k9 : partialSum (dirPanel box65) 80 = (1117560111/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(1117352177/1280000000)) (t:=(103967/640000000)) p65k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k10 : partialSum (dirPanel box65) 88 = (279414429/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1117560111/1280000000)) (t:=(19521/256000000)) p65k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k11 : partialSum (dirPanel box65) 96 = (279430989/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(279414429/320000000)) (t:=(207/4000000)) p65k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k12 : partialSum (dirPanel box65) 104 = (279448989/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(279430989/320000000)) (t:=(9/160000)) p65k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k13 : partialSum (dirPanel box65) 112 = (279468429/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(279448989/320000000)) (t:=(243/4000000)) p65k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k14 : partialSum (dirPanel box65) 120 = (279489309/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(279468429/320000000)) (t:=(261/4000000)) p65k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k15 : partialSum (dirPanel box65) 128 = (279511629/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(279489309/320000000)) (t:=(279/4000000)) p65k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k16 : partialSum (dirPanel box65) 136 = (279535389/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(279511629/320000000)) (t:=(297/4000000)) p65k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k17 : partialSum (dirPanel box65) 144 = (279560589/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(279535389/320000000)) (t:=(63/800000)) p65k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k18 : partialSum (dirPanel box65) 152 = (279587229/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(279560589/320000000)) (t:=(333/4000000)) p65k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p65k19 : partialSum (dirPanel box65) 160 = (279615309/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(279587229/320000000)) (t:=(351/4000000)) p65k18 (by decide +kernel)).trans (by decide +kernel)

theorem price65 : DirectPrice (9/500) (1/20) box65 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box65) = (279615309/320000000) from p65k19]
  decide +kernel

def box66 : Box := ⟨(17/10),2,(69/5),(29/50)⟩
private theorem p66k0 : partialSum (dirPanel box66) 8 = (27512171/128000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(27512171/128000000)) (rfl : partialSum (dirPanel box66) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p66k1 : partialSum (dirPanel box66) 16 = (132578911/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(27512171/128000000)) (t:=(127596967/640000000)) p66k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k2 : partialSum (dirPanel box66) 24 = (88109967/160000000) :=
  (append_part (offset:=16) (length:=8) (s:=(132578911/320000000)) (t:=(43641023/320000000)) p66k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k3 : partialSum (dirPanel box66) 32 = (884770069/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(88109967/160000000)) (t:=(179890333/1280000000)) p66k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k4 : partialSum (dirPanel box66) 40 = (191352779/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(884770069/1280000000)) (t:=(35996913/640000000)) p66k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k5 : partialSum (dirPanel box66) 48 = (243168441/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(191352779/256000000)) (t:=(15909869/1280000000)) p66k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k6 : partialSum (dirPanel box66) 56 = (488157223/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(243168441/320000000)) (t:=(1820341/640000000)) p66k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k7 : partialSum (dirPanel box66) 64 = (195454333/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(488157223/640000000)) (t:=(957219/1280000000)) p66k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k8 : partialSum (dirPanel box66) 72 = (195516427/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(195454333/256000000)) (t:=(31047/128000000)) p66k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k9 : partialSum (dirPanel box66) 80 = (48885441/64000000) :=
  (append_part (offset:=72) (length:=8) (s:=(195516427/256000000)) (t:=(25337/256000000)) p66k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k10 : partialSum (dirPanel box66) 88 = (48888917/64000000) :=
  (append_part (offset:=80) (length:=8) (s:=(48885441/64000000)) (t:=(869/16000000)) p66k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k11 : partialSum (dirPanel box66) 96 = (48892229/64000000) :=
  (append_part (offset:=88) (length:=8) (s:=(48888917/64000000)) (t:=(207/4000000)) p66k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k12 : partialSum (dirPanel box66) 104 = (48895829/64000000) :=
  (append_part (offset:=96) (length:=8) (s:=(48892229/64000000)) (t:=(9/160000)) p66k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k13 : partialSum (dirPanel box66) 112 = (48899717/64000000) :=
  (append_part (offset:=104) (length:=8) (s:=(48895829/64000000)) (t:=(243/4000000)) p66k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k14 : partialSum (dirPanel box66) 120 = (48903893/64000000) :=
  (append_part (offset:=112) (length:=8) (s:=(48899717/64000000)) (t:=(261/4000000)) p66k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k15 : partialSum (dirPanel box66) 128 = (48908357/64000000) :=
  (append_part (offset:=120) (length:=8) (s:=(48903893/64000000)) (t:=(279/4000000)) p66k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k16 : partialSum (dirPanel box66) 136 = (48913109/64000000) :=
  (append_part (offset:=128) (length:=8) (s:=(48908357/64000000)) (t:=(297/4000000)) p66k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k17 : partialSum (dirPanel box66) 144 = (48918149/64000000) :=
  (append_part (offset:=136) (length:=8) (s:=(48913109/64000000)) (t:=(63/800000)) p66k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k18 : partialSum (dirPanel box66) 152 = (48923477/64000000) :=
  (append_part (offset:=144) (length:=8) (s:=(48918149/64000000)) (t:=(333/4000000)) p66k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p66k19 : partialSum (dirPanel box66) 160 = (48929093/64000000) :=
  (append_part (offset:=152) (length:=8) (s:=(48923477/64000000)) (t:=(351/4000000)) p66k18 (by decide +kernel)).trans (by decide +kernel)

theorem price66 : DirectPrice (9/500) (1/20) box66 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box66) = (48929093/64000000) from p66k19]
  decide +kernel

def box67 : Box := ⟨(17/10),2,(123/10),(597/1000)⟩
private theorem p67k0 : partialSum (dirPanel box67) 8 = (69835259/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(69835259/320000000)) (rfl : partialSum (dirPanel box67) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p67k1 : partialSum (dirPanel box67) 16 = (276612179/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(69835259/320000000)) (t:=(136941661/640000000)) p67k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k2 : partialSum (dirPanel box67) 24 = (769013261/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(276612179/640000000)) (t:=(215788903/1280000000)) p67k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k3 : partialSum (dirPanel box67) 32 = (126461701/160000000) :=
  (append_part (offset:=24) (length:=8) (s:=(769013261/1280000000)) (t:=(242680347/1280000000)) p67k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k4 : partialSum (dirPanel box67) 40 = (1098632541/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(126461701/160000000)) (t:=(86938933/1280000000)) p67k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k5 : partialSum (dirPanel box67) 48 = (1119523071/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1098632541/1280000000)) (t:=(2089053/128000000)) p67k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k6 : partialSum (dirPanel box67) 56 = (1124720461/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1119523071/1280000000)) (t:=(519739/128000000)) p67k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k7 : partialSum (dirPanel box67) 64 = (1126216149/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1124720461/1280000000)) (t:=(186961/160000000)) p67k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k8 : partialSum (dirPanel box67) 72 = (563368413/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1126216149/1280000000)) (t:=(520677/1280000000)) p67k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k9 : partialSum (dirPanel box67) 80 = (140870953/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(563368413/640000000)) (t:=(115399/640000000)) p67k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k10 : partialSum (dirPanel box67) 88 = (1127065229/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(140870953/160000000)) (t:=(19521/256000000)) p67k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k11 : partialSum (dirPanel box67) 96 = (1127131469/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(1127065229/1280000000)) (t:=(207/4000000)) p67k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k12 : partialSum (dirPanel box67) 104 = (1127203469/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(1127131469/1280000000)) (t:=(9/160000)) p67k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k13 : partialSum (dirPanel box67) 112 = (1127281229/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(1127203469/1280000000)) (t:=(243/4000000)) p67k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k14 : partialSum (dirPanel box67) 120 = (1127364749/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(1127281229/1280000000)) (t:=(261/4000000)) p67k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k15 : partialSum (dirPanel box67) 128 = (1127454029/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(1127364749/1280000000)) (t:=(279/4000000)) p67k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k16 : partialSum (dirPanel box67) 136 = (1127549069/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(1127454029/1280000000)) (t:=(297/4000000)) p67k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k17 : partialSum (dirPanel box67) 144 = (1127649869/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(1127549069/1280000000)) (t:=(63/800000)) p67k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k18 : partialSum (dirPanel box67) 152 = (1127756429/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(1127649869/1280000000)) (t:=(333/4000000)) p67k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p67k19 : partialSum (dirPanel box67) 160 = (1127868749/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(1127756429/1280000000)) (t:=(351/4000000)) p67k18 (by decide +kernel)).trans (by decide +kernel)

theorem price67 : DirectPrice (9/500) (1/20) box67 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box67) = (1127868749/1280000000) from p67k19]
  decide +kernel

def box68 : Box := ⟨(53/250),(659/1000),(141/10),(161/1000)⟩
private theorem p68k0 : partialSum (adjPanel box68) 8 = (50685019/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(50685019/640000000)) (rfl : partialSum (adjPanel box68) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p68k1 : partialSum (adjPanel box68) 16 = (403648457/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(50685019/640000000)) (t:=(302278419/1280000000)) p68k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k2 : partialSum (adjPanel box68) 24 = (660833473/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(403648457/1280000000)) (t:=(32148127/160000000)) p68k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k3 : partialSum (adjPanel box68) 32 = (798003547/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(660833473/1280000000)) (t:=(68585037/640000000)) p68k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k4 : partialSum (adjPanel box68) 40 = (34317107/51200000) :=
  (append_part (offset:=32) (length:=8) (s:=(798003547/1280000000)) (t:=(1872629/40000000)) p68k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k5 : partialSum (adjPanel box68) 48 = (174789519/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(34317107/51200000)) (t:=(200249/16000000)) p68k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k6 : partialSum (adjPanel box68) 56 = (878165763/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(174789519/256000000)) (t:=(527271/160000000)) p68k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k7 : partialSum (adjPanel box68) 64 = (879420013/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(878165763/1280000000)) (t:=(5017/5120000)) p68k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k8 : partialSum (adjPanel box68) 72 = (879870361/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(879420013/1280000000)) (t:=(112587/320000000)) p68k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k9 : partialSum (adjPanel box68) 80 = (176014943/256000000) :=
  (append_part (offset:=72) (length:=8) (s:=(879870361/1280000000)) (t:=(102177/640000000)) p68k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k10 : partialSum (adjPanel box68) 88 = (440101529/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(176014943/256000000)) (t:=(128343/1280000000)) p68k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k11 : partialSum (adjPanel box68) 96 = (88034519/128000000) :=
  (append_part (offset:=88) (length:=8) (s:=(440101529/640000000)) (t:=(35533/320000000)) p68k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k12 : partialSum (adjPanel box68) 104 = (440256031/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(88034519/128000000)) (t:=(20859/160000000)) p68k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k13 : partialSum (adjPanel box68) 112 = (440352409/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(440256031/640000000)) (t:=(48189/320000000)) p68k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k14 : partialSum (adjPanel box68) 120 = (440463347/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(440352409/640000000)) (t:=(55469/320000000)) p68k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k15 : partialSum (adjPanel box68) 128 = (440589869/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(440463347/640000000)) (t:=(63261/320000000)) p68k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k16 : partialSum (adjPanel box68) 136 = (440732999/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(440589869/640000000)) (t:=(14313/64000000)) p68k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k17 : partialSum (adjPanel box68) 144 = (440893761/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(440732999/640000000)) (t:=(80381/320000000)) p68k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k18 : partialSum (adjPanel box68) 152 = (441073179/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(440893761/640000000)) (t:=(89709/320000000)) p68k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p68k19 : partialSum (adjPanel box68) 160 = (441272277/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(441073179/640000000)) (t:=(99549/320000000)) p68k18 (by decide +kernel)).trans (by decide +kernel)

theorem price68 : AdjointPrice (9/500) (1/20) box68 0 (9/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box68) = (441272277/640000000) from p68k19]
  decide +kernel

def box69 : Box := ⟨(659/1000),(883/1000),(27/2),(9/40)⟩
private theorem p69k0 : partialSum (adjPanel box69) 8 = (39170783/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(39170783/640000000)) (rfl : partialSum (adjPanel box69) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p69k1 : partialSum (adjPanel box69) 16 = (16609819/80000000) :=
  (append_part (offset:=8) (length:=8) (s:=(39170783/640000000)) (t:=(93707769/640000000)) p69k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k2 : partialSum (adjPanel box69) 24 = (101194927/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(16609819/80000000)) (t:=(34755651/320000000)) p69k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k3 : partialSum (adjPanel box69) 32 = (29984593/80000000) :=
  (append_part (offset:=24) (length:=8) (s:=(101194927/320000000)) (t:=(3748689/64000000)) p69k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k4 : partialSum (adjPanel box69) 40 = (527587407/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(29984593/80000000)) (t:=(47833919/1280000000)) p69k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k5 : partialSum (adjPanel box69) 48 = (136744747/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(527587407/1280000000)) (t:=(19391581/1280000000)) p69k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k6 : partialSum (adjPanel box69) 56 = (110456521/256000000) :=
  (append_part (offset:=48) (length:=8) (s:=(136744747/320000000)) (t:=(5303617/1280000000)) p69k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k7 : partialSum (adjPanel box69) 64 = (276961041/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(110456521/256000000)) (t:=(1639477/1280000000)) p69k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k8 : partialSum (adjPanel box69) 72 = (277260607/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(276961041/640000000)) (t:=(149783/320000000)) p69k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k9 : partialSum (adjPanel box69) 80 = (138701427/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(277260607/640000000)) (t:=(142247/640000000)) p69k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k10 : partialSum (adjPanel box69) 88 = (55498067/128000000) :=
  (append_part (offset:=80) (length:=8) (s:=(138701427/320000000)) (t:=(87481/640000000)) p69k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k11 : partialSum (adjPanel box69) 96 = (8674093/20000000) :=
  (append_part (offset:=88) (length:=8) (s:=(55498067/128000000)) (t:=(80641/640000000)) p69k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k12 : partialSum (adjPanel box69) 104 = (555332251/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(8674093/20000000)) (t:=(190299/1280000000)) p69k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k13 : partialSum (adjPanel box69) 112 = (444443/1024000) :=
  (append_part (offset:=104) (length:=8) (s:=(555332251/1280000000)) (t:=(221499/1280000000)) p69k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k14 : partialSum (adjPanel box69) 120 = (69476131/160000000) :=
  (append_part (offset:=112) (length:=8) (s:=(444443/1024000)) (t:=(127649/640000000)) p69k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k15 : partialSum (adjPanel box69) 128 = (556100547/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(69476131/160000000)) (t:=(291499/1280000000)) p69k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k16 : partialSum (adjPanel box69) 136 = (556430643/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(556100547/1280000000)) (t:=(20631/80000000)) p69k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k17 : partialSum (adjPanel box69) 144 = (556802019/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(556430643/1280000000)) (t:=(23211/80000000)) p69k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k18 : partialSum (adjPanel box69) 152 = (557216519/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(556802019/1280000000)) (t:=(829/2560000)) p69k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p69k19 : partialSum (adjPanel box69) 160 = (557676503/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(557216519/1280000000)) (t:=(28749/80000000)) p69k18 (by decide +kernel)).trans (by decide +kernel)

theorem price69 : AdjointPrice (9/500) (1/20) box69 0 (9/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box69) = (557676503/1280000000) from p69k19]
  decide +kernel

def box70 : Box := ⟨(883/1000),(553/500),13,(73/250)⟩
private theorem p70k0 : partialSum (adjPanel box70) 8 = (32262989/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(32262989/640000000)) (rfl : partialSum (adjPanel box70) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p70k1 : partialSum (adjPanel box70) 16 = (225561969/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(32262989/640000000)) (t:=(161035991/1280000000)) p70k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k2 : partialSum (adjPanel box70) 24 = (11217799/40000000) :=
  (append_part (offset:=16) (length:=8) (s:=(225561969/1280000000)) (t:=(133407599/1280000000)) p70k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k3 : partialSum (adjPanel box70) 32 = (225354949/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(11217799/40000000)) (t:=(9174033/128000000)) p70k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k4 : partialSum (adjPanel box70) 40 = (130727129/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(225354949/640000000)) (t:=(36099309/640000000)) p70k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k5 : partialSum (adjPanel box70) 48 = (273639547/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(130727129/320000000)) (t:=(12185289/640000000)) p70k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k6 : partialSum (adjPanel box70) 56 = (277099981/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(273639547/640000000)) (t:=(1730217/320000000)) p70k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k7 : partialSum (adjPanel box70) 64 = (139104859/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(277099981/640000000)) (t:=(1109737/640000000)) p70k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k8 : partialSum (adjPanel box70) 72 = (278629277/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(139104859/320000000)) (t:=(419559/640000000)) p70k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k9 : partialSum (adjPanel box70) 80 = (139414371/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(278629277/640000000)) (t:=(39893/128000000)) p70k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k10 : partialSum (adjPanel box70) 88 = (17434187/40000000) :=
  (append_part (offset:=80) (length:=8) (s:=(139414371/320000000)) (t:=(473/2560000)) p70k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k11 : partialSum (adjPanel box70) 96 = (27904347/64000000) :=
  (append_part (offset:=88) (length:=8) (s:=(17434187/40000000)) (t:=(48239/320000000)) p70k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k12 : partialSum (adjPanel box70) 104 = (139578767/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(27904347/64000000)) (t:=(7129/40000000)) p70k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k13 : partialSum (adjPanel box70) 112 = (111716303/256000000) :=
  (append_part (offset:=104) (length:=8) (s:=(139578767/320000000)) (t:=(266447/1280000000)) p70k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k14 : partialSum (adjPanel box70) 120 = (279444749/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(111716303/256000000)) (t:=(307983/1280000000)) p70k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k15 : partialSum (adjPanel box70) 128 = (279620893/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(279444749/640000000)) (t:=(11009/40000000)) p70k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k16 : partialSum (adjPanel box70) 136 = (559641337/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(279620893/640000000)) (t:=(399551/1280000000)) p70k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k17 : partialSum (adjPanel box70) 144 = (560091701/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(559641337/1280000000)) (t:=(112591/320000000)) p70k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k18 : partialSum (adjPanel box70) 152 = (560595029/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(560091701/1280000000)) (t:=(15729/40000000)) p70k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p70k19 : partialSum (adjPanel box70) 160 = (56115519/128000000) :=
  (append_part (offset:=152) (length:=8) (s:=(560595029/1280000000)) (t:=(560161/1280000000)) p70k18 (by decide +kernel)).trans (by decide +kernel)

theorem price70 : AdjointPrice (9/500) (1/20) box70 0 (9/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box70) = (56115519/128000000) from p70k19]
  decide +kernel

def box71 : Box := ⟨(553/500),(1553/1000),(133/10),(401/1000)⟩
private theorem p71k0 : partialSum (adjPanel box71) 8 = (6699539/160000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(6699539/160000000)) (rfl : partialSum (adjPanel box71) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p71k1 : partialSum (adjPanel box71) 16 = (51269971/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(6699539/160000000)) (t:=(37870893/320000000)) p71k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k2 : partialSum (adjPanel box71) 24 = (368902747/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(51269971/320000000)) (t:=(163822863/1280000000)) p71k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k3 : partialSum (adjPanel box71) 32 = (543803487/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(368902747/1280000000)) (t:=(8745037/64000000)) p71k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k4 : partialSum (adjPanel box71) 40 = (646864383/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(543803487/1280000000)) (t:=(3220653/40000000)) p71k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k5 : partialSum (adjPanel box71) 48 = (676622499/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(646864383/1280000000)) (t:=(7439529/320000000)) p71k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k6 : partialSum (adjPanel box71) 56 = (68517849/128000000) :=
  (append_part (offset:=48) (length:=8) (s:=(676622499/1280000000)) (t:=(8555991/1280000000)) p71k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k7 : partialSum (adjPanel box71) 64 = (10748981/20000000) :=
  (append_part (offset:=56) (length:=8) (s:=(68517849/128000000)) (t:=(1378147/640000000)) p71k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k8 : partialSum (adjPanel box71) 72 = (86121559/160000000) :=
  (append_part (offset:=64) (length:=8) (s:=(10748981/20000000)) (t:=(129711/160000000)) p71k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k9 : partialSum (adjPanel box71) 80 = (344750053/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(86121559/160000000)) (t:=(263817/640000000)) p71k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k10 : partialSum (adjPanel box71) 88 = (34490191/64000000) :=
  (append_part (offset:=80) (length:=8) (s:=(344750053/640000000)) (t:=(151857/640000000)) p71k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k11 : partialSum (adjPanel box71) 96 = (690082039/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(34490191/64000000)) (t:=(278219/1280000000)) p71k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k12 : partialSum (adjPanel box71) 104 = (345207417/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(690082039/1280000000)) (t:=(66559/256000000)) p71k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k13 : partialSum (adjPanel box71) 112 = (86350911/160000000) :=
  (append_part (offset:=104) (length:=8) (s:=(345207417/640000000)) (t:=(196227/640000000)) p71k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k14 : partialSum (adjPanel box71) 120 = (691264763/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(86350911/160000000)) (t:=(18299/51200000)) p71k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k15 : partialSum (adjPanel box71) 128 = (345895983/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(691264763/1280000000)) (t:=(527203/1280000000)) p71k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k16 : partialSum (adjPanel box71) 136 = (86549327/160000000) :=
  (append_part (offset:=128) (length:=8) (s:=(345895983/640000000)) (t:=(12053/25600000)) p71k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k17 : partialSum (adjPanel box71) 144 = (346538729/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(86549327/160000000)) (t:=(341421/640000000)) p71k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k18 : partialSum (adjPanel box71) 152 = (346923041/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(346538729/640000000)) (t:=(48039/80000000)) p71k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p71k19 : partialSum (adjPanel box71) 160 = (347352459/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(346923041/640000000)) (t:=(214709/320000000)) p71k18 (by decide +kernel)).trans (by decide +kernel)

theorem price71 : AdjointPrice (9/500) (1/20) box71 0 (8/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box71) = (347352459/640000000) from p71k19]
  decide +kernel

def box72 : Box := ⟨(553/500),(1553/1000),(67/5),(377/1000)⟩
private theorem p72k0 : partialSum (adjPanel box72) 8 = (25746269/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(25746269/640000000)) (rfl : partialSum (adjPanel box72) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p72k1 : partialSum (adjPanel box72) 16 = (188093253/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(25746269/640000000)) (t:=(27320143/256000000)) p72k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k2 : partialSum (adjPanel box72) 24 = (160189391/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(188093253/1280000000)) (t:=(132285529/1280000000)) p72k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k3 : partialSum (adjPanel box72) 32 = (88108283/256000000) :=
  (append_part (offset:=24) (length:=8) (s:=(160189391/640000000)) (t:=(120162633/1280000000)) p72k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k4 : partialSum (adjPanel box72) 40 = (106377639/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(88108283/256000000)) (t:=(4567339/64000000)) p72k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k5 : partialSum (adjPanel box72) 48 = (558434027/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(106377639/256000000)) (t:=(3318229/160000000)) p72k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k6 : partialSum (adjPanel box72) 56 = (565974019/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(558434027/1280000000)) (t:=(942499/160000000)) p72k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k7 : partialSum (adjPanel box72) 64 = (284183771/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(565974019/1280000000)) (t:=(2393523/1280000000)) p72k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k8 : partialSum (adjPanel box72) 72 = (569268947/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(284183771/640000000)) (t:=(180281/256000000)) p72k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k9 : partialSum (adjPanel box72) 80 = (142424279/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(569268947/1280000000)) (t:=(428169/1280000000)) p72k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k10 : partialSum (adjPanel box72) 88 = (284981089/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(142424279/320000000)) (t:=(132531/640000000)) p72k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k11 : partialSum (adjPanel box72) 96 = (285103349/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(284981089/640000000)) (t:=(6113/32000000)) p72k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k12 : partialSum (adjPanel box72) 104 = (570498681/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(285103349/640000000)) (t:=(291983/1280000000)) p72k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k13 : partialSum (adjPanel box72) 112 = (570842721/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(570498681/1280000000)) (t:=(8601/32000000)) p72k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k14 : partialSum (adjPanel box72) 120 = (571241929/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(570842721/1280000000)) (t:=(49901/160000000)) p72k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k15 : partialSum (adjPanel box72) 128 = (14292529/32000000) :=
  (append_part (offset:=120) (length:=8) (s:=(571241929/1280000000)) (t:=(459231/1280000000)) p72k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k16 : partialSum (adjPanel box72) 136 = (35764069/80000000) :=
  (append_part (offset:=128) (length:=8) (s:=(14292529/32000000)) (t:=(65493/160000000)) p72k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k17 : partialSum (adjPanel box72) 144 = (572817487/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(35764069/80000000)) (t:=(592383/1280000000)) p72k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k18 : partialSum (adjPanel box72) 152 = (573483063/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(572817487/1280000000)) (t:=(83197/160000000)) p72k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p72k19 : partialSum (adjPanel box72) 160 = (574225807/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(573483063/1280000000)) (t:=(92843/160000000)) p72k18 (by decide +kernel)).trans (by decide +kernel)

theorem price72 : AdjointPrice (9/500) (1/20) box72 0 (9/5) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box72) = (574225807/1280000000) from p72k19]
  decide +kernel

def box73 : Box := ⟨(1553/1000),2,(62/5),(553/1000)⟩
private theorem p73k0 : partialSum (dirPanel box73) 8 = (294994553/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(294994553/1280000000)) (rfl : partialSum (dirPanel box73) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p73k1 : partialSum (dirPanel box73) 16 = (149239761/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(294994553/1280000000)) (t:=(301964491/1280000000)) p73k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k2 : partialSum (dirPanel box73) 24 = (825615249/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(149239761/320000000)) (t:=(45731241/256000000)) p73k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k3 : partialSum (dirPanel box73) 32 = (1062969841/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(825615249/1280000000)) (t:=(7417331/40000000)) p73k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k4 : partialSum (dirPanel box73) 40 = (1148706909/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(1062969841/1280000000)) (t:=(21434267/320000000)) p73k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k5 : partialSum (dirPanel box73) 48 = (146147919/160000000) :=
  (append_part (offset:=40) (length:=8) (s:=(1148706909/1280000000)) (t:=(20476443/1280000000)) p73k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k6 : partialSum (dirPanel box73) 56 = (1174244483/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(146147919/160000000)) (t:=(5061131/1280000000)) p73k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k7 : partialSum (dirPanel box73) 64 = (1175685871/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1174244483/1280000000)) (t:=(360347/320000000)) p73k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k8 : partialSum (dirPanel box73) 72 = (235238591/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(1175685871/1280000000)) (t:=(126771/320000000)) p73k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k9 : partialSum (dirPanel box73) 80 = (1176413853/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(235238591/256000000)) (t:=(110449/640000000)) p73k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k10 : partialSum (dirPanel box73) 88 = (588255729/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(1176413853/1280000000)) (t:=(19521/256000000)) p73k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k11 : partialSum (dirPanel box73) 96 = (588288849/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(588255729/640000000)) (t:=(207/4000000)) p73k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k12 : partialSum (dirPanel box73) 104 = (588324849/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(588288849/640000000)) (t:=(9/160000)) p73k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k13 : partialSum (dirPanel box73) 112 = (588363729/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(588324849/640000000)) (t:=(243/4000000)) p73k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k14 : partialSum (dirPanel box73) 120 = (588405489/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(588363729/640000000)) (t:=(261/4000000)) p73k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k15 : partialSum (dirPanel box73) 128 = (588450129/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(588405489/640000000)) (t:=(279/4000000)) p73k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k16 : partialSum (dirPanel box73) 136 = (588497649/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(588450129/640000000)) (t:=(297/4000000)) p73k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k17 : partialSum (dirPanel box73) 144 = (588548049/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(588497649/640000000)) (t:=(63/800000)) p73k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k18 : partialSum (dirPanel box73) 152 = (588601329/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(588548049/640000000)) (t:=(333/4000000)) p73k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p73k19 : partialSum (dirPanel box73) 160 = (588657489/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(588601329/640000000)) (t:=(351/4000000)) p73k18 (by decide +kernel)).trans (by decide +kernel)

theorem price73 : DirectPrice (9/500) (1/20) box73 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box73) = (588657489/640000000) from p73k19]
  decide +kernel

def box74 : Box := ⟨(1553/1000),2,(64/5),(127/250)⟩
private theorem p74k0 : partialSum (dirPanel box74) 8 = (288131749/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(288131749/1280000000)) (rfl : partialSum (dirPanel box74) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p74k1 : partialSum (dirPanel box74) 16 = (556841337/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(288131749/1280000000)) (t:=(67177397/320000000)) p74k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k2 : partialSum (dirPanel box74) 24 = (361350699/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(556841337/1280000000)) (t:=(165860061/1280000000)) p74k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k3 : partialSum (dirPanel box74) 32 = (878517949/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(361350699/640000000)) (t:=(155816551/1280000000)) p74k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k4 : partialSum (dirPanel box74) 40 = (959781181/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(878517949/1280000000)) (t:=(634869/10000000)) p74k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k5 : partialSum (dirPanel box74) 48 = (978727159/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(959781181/1280000000)) (t:=(9472989/640000000)) p74k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k6 : partialSum (dirPanel box74) 56 = (983299381/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(978727159/1280000000)) (t:=(2286111/640000000)) p74k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k7 : partialSum (dirPanel box74) 64 = (492287733/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(983299381/1280000000)) (t:=(255217/256000000)) p74k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k8 : partialSum (dirPanel box74) 72 = (985009723/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(492287733/640000000)) (t:=(434257/1280000000)) p74k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k9 : partialSum (dirPanel box74) 80 = (246299351/320000000) :=
  (append_part (offset:=72) (length:=8) (s:=(985009723/1280000000)) (t:=(187681/1280000000)) p74k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k10 : partialSum (dirPanel box74) 88 = (246321851/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(246299351/320000000)) (t:=(9/128000)) p74k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k11 : partialSum (dirPanel box74) 96 = (246338411/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(246321851/320000000)) (t:=(207/4000000)) p74k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k12 : partialSum (dirPanel box74) 104 = (246356411/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(246338411/320000000)) (t:=(9/160000)) p74k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k13 : partialSum (dirPanel box74) 112 = (246375851/320000000) :=
  (append_part (offset:=104) (length:=8) (s:=(246356411/320000000)) (t:=(243/4000000)) p74k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k14 : partialSum (dirPanel box74) 120 = (246396731/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(246375851/320000000)) (t:=(261/4000000)) p74k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k15 : partialSum (dirPanel box74) 128 = (246419051/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(246396731/320000000)) (t:=(279/4000000)) p74k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k16 : partialSum (dirPanel box74) 136 = (246442811/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(246419051/320000000)) (t:=(297/4000000)) p74k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k17 : partialSum (dirPanel box74) 144 = (246468011/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(246442811/320000000)) (t:=(63/800000)) p74k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k18 : partialSum (dirPanel box74) 152 = (246494651/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(246468011/320000000)) (t:=(333/4000000)) p74k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p74k19 : partialSum (dirPanel box74) 160 = (246522731/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(246494651/320000000)) (t:=(351/4000000)) p74k18 (by decide +kernel)).trans (by decide +kernel)

theorem price74 : DirectPrice (9/500) (1/20) box74 := by
  unfold DirectPrice
  rw [show sumPrice (dirPanel box74) = (246522731/320000000) from p74k19]
  decide +kernel

def box75 : Box := ⟨2,(29/10),20,(217/500)⟩
private theorem p75k0 : partialSum (adjPanel box75) 8 = (6825121/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(6825121/640000000)) (rfl : partialSum (adjPanel box75) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p75k1 : partialSum (adjPanel box75) 16 = (33430629/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(6825121/640000000)) (t:=(19780387/1280000000)) p75k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k2 : partialSum (adjPanel box75) 24 = (21544771/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(33430629/1280000000)) (t:=(9658913/1280000000)) p75k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k3 : partialSum (adjPanel box75) 32 = (11858247/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(21544771/640000000)) (t:=(2171723/640000000)) p75k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k4 : partialSum (adjPanel box75) 40 = (49996291/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(11858247/320000000)) (t:=(2563303/1280000000)) p75k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k5 : partialSum (adjPanel box75) 48 = (26142863/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(49996291/1280000000)) (t:=(457887/256000000)) p75k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k6 : partialSum (adjPanel box75) 56 = (53997291/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(26142863/640000000)) (t:=(342313/256000000)) p75k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k7 : partialSum (adjPanel box75) 64 = (54472907/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(53997291/1280000000)) (t:=(14863/40000000)) p75k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k8 : partialSum (adjPanel box75) 72 = (54633679/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(54472907/1280000000)) (t:=(40193/320000000)) p75k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k9 : partialSum (adjPanel box75) 80 = (854767/20000000) :=
  (append_part (offset:=72) (length:=8) (s:=(54633679/1280000000)) (t:=(71409/1280000000)) p75k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k10 : partialSum (adjPanel box75) 88 = (13693439/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(854767/20000000)) (t:=(17167/320000000)) p75k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k11 : partialSum (adjPanel box75) 96 = (54868669/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(13693439/320000000)) (t:=(94913/1280000000)) p75k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k12 : partialSum (adjPanel box75) 104 = (54999679/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(54868669/1280000000)) (t:=(13101/128000000)) p75k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k13 : partialSum (adjPanel box75) 112 = (55180963/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(54999679/1280000000)) (t:=(45321/320000000)) p75k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k14 : partialSum (adjPanel box75) 120 = (13858617/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(55180963/1280000000)) (t:=(50701/256000000)) p75k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k15 : partialSum (adjPanel box75) 128 = (55785243/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(13858617/320000000)) (t:=(14031/51200000)) p75k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k16 : partialSum (adjPanel box75) 136 = (2248059/51200000) :=
  (append_part (offset:=128) (length:=8) (s:=(55785243/1280000000)) (t:=(52029/160000000)) p75k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k17 : partialSum (adjPanel box75) 144 = (56678763/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(2248059/51200000)) (t:=(59661/160000000)) p75k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k18 : partialSum (adjPanel box75) 152 = (57221203/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(56678763/1280000000)) (t:=(13561/32000000)) p75k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p75k19 : partialSum (adjPanel box75) 160 = (57832891/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(57221203/1280000000)) (t:=(76461/160000000)) p75k18 (by decide +kernel)).trans (by decide +kernel)

theorem price75 : AdjointPrice (9/500) (1/20) box75 0 (3/10) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box75) = (57832891/1280000000) from p75k19]
  decide +kernel

end Borcea.ScaledDrift.Window.M450
