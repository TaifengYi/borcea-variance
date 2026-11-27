import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box31 : Box := ⟨(881/1000),(459/500),(104/5),(53/125)⟩
private theorem p31k0 : partialSum (adjPanel box31) 8 = (48570009/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(48570009/1280000000)) (rfl : partialSum (adjPanel box31) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p31k1 : partialSum (adjPanel box31) 16 = (20923679/128000000) :=
  (append_part (offset:=8) (length:=8) (s:=(48570009/1280000000)) (t:=(160666781/1280000000)) p31k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k2 : partialSum (adjPanel box31) 24 = (202122373/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(20923679/128000000)) (t:=(48751989/320000000)) p31k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k3 : partialSum (adjPanel box31) 32 = (277170051/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(202122373/640000000)) (t:=(37523839/320000000)) p31k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k4 : partialSum (adjPanel box31) 40 = (299353723/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(277170051/640000000)) (t:=(2772959/80000000)) p31k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k5 : partialSum (adjPanel box31) 48 = (152146357/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(299353723/640000000)) (t:=(4938991/640000000)) p31k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k6 : partialSum (adjPanel box31) 56 = (610800853/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(152146357/320000000)) (t:=(88617/51200000)) p31k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k7 : partialSum (adjPanel box31) 64 = (152844833/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(610800853/1280000000)) (t:=(578479/1280000000)) p31k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k8 : partialSum (adjPanel box31) 72 = (38222281/80000000) :=
  (append_part (offset:=64) (length:=8) (s:=(152844833/320000000)) (t:=(44291/320000000)) p31k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k9 : partialSum (adjPanel box31) 80 = (611636937/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(38222281/80000000)) (t:=(80441/1280000000)) p31k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k10 : partialSum (adjPanel box31) 88 = (30585961/64000000) :=
  (append_part (offset:=80) (length:=8) (s:=(611636937/1280000000)) (t:=(82283/1280000000)) p31k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k11 : partialSum (adjPanel box31) 96 = (152957447/320000000) :=
  (append_part (offset:=88) (length:=8) (s:=(30585961/64000000)) (t:=(13821/160000000)) p31k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k12 : partialSum (adjPanel box31) 104 = (152994499/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(152957447/320000000)) (t:=(9263/80000000)) p31k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k13 : partialSum (adjPanel box31) 112 = (61217699/128000000) :=
  (append_part (offset:=104) (length:=8) (s:=(152994499/320000000)) (t:=(99497/640000000)) p31k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k14 : partialSum (adjPanel box31) 120 = (612446249/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(61217699/128000000)) (t:=(269259/1280000000)) p31k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k15 : partialSum (adjPanel box31) 128 = (612816781/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(612446249/1280000000)) (t:=(92633/320000000)) p31k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k16 : partialSum (adjPanel box31) 136 = (613293219/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(612816781/1280000000)) (t:=(238219/640000000)) p31k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k17 : partialSum (adjPanel box31) 144 = (613833227/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(613293219/1280000000)) (t:=(67501/160000000)) p31k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k18 : partialSum (adjPanel box31) 152 = (614441971/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(613833227/1280000000)) (t:=(76093/160000000)) p31k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p31k19 : partialSum (adjPanel box31) 160 = (153780807/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(614441971/1280000000)) (t:=(681257/1280000000)) p31k18 (by decide +kernel)).trans (by decide +kernel)

theorem price31 : AdjointPrice (9/500) (1/20) box31 (207/500) (11/40) (86/125) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box31) = (153780807/320000000) from p31k19]
  decide +kernel

def box32 : Box := ⟨(459/500),(191/200),(104/5),(213/500)⟩
private theorem p32k0 : partialSum (adjPanel box32) 8 = (45846871/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(45846871/1280000000)) (rfl : partialSum (adjPanel box32) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p32k1 : partialSum (adjPanel box32) 16 = (194669283/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(45846871/1280000000)) (t:=(37205603/320000000)) p32k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k2 : partialSum (adjPanel box32) 24 = (18576101/64000000) :=
  (append_part (offset:=16) (length:=8) (s:=(194669283/1280000000)) (t:=(176852737/1280000000)) p32k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k3 : partialSum (adjPanel box32) 32 = (10266807/25600000) :=
  (append_part (offset:=24) (length:=8) (s:=(18576101/64000000)) (t:=(14181833/128000000)) p32k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k4 : partialSum (adjPanel box32) 40 = (139302709/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(10266807/25600000)) (t:=(21935243/640000000)) p32k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k5 : partialSum (adjPanel box32) 48 = (567009079/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(139302709/320000000)) (t:=(9798243/1280000000)) p32k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k6 : partialSum (adjPanel box32) 56 = (284606159/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(567009079/1280000000)) (t:=(2203239/1280000000)) p32k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k7 : partialSum (adjPanel box32) 64 = (71223601/160000000) :=
  (append_part (offset:=56) (length:=8) (s:=(284606159/640000000)) (t:=(57649/128000000)) p32k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k8 : partialSum (adjPanel box32) 72 = (56996571/128000000) :=
  (append_part (offset:=64) (length:=8) (s:=(71223601/160000000)) (t:=(88451/640000000)) p32k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k9 : partialSum (adjPanel box32) 80 = (570046151/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(56996571/128000000)) (t:=(80441/1280000000)) p32k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k10 : partialSum (adjPanel box32) 88 = (285064217/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(570046151/1280000000)) (t:=(82283/1280000000)) p32k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k11 : partialSum (adjPanel box32) 96 = (570239179/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(285064217/640000000)) (t:=(22149/256000000)) p32k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k12 : partialSum (adjPanel box32) 104 = (71298499/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(570239179/1280000000)) (t:=(148813/1280000000)) p32k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k13 : partialSum (adjPanel box32) 112 = (35661767/80000000) :=
  (append_part (offset:=104) (length:=8) (s:=(71298499/160000000)) (t:=(5007/32000000)) p32k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k14 : partialSum (adjPanel box32) 120 = (285429577/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(35661767/80000000)) (t:=(135441/640000000)) p32k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k15 : partialSum (adjPanel box32) 128 = (57123167/128000000) :=
  (append_part (offset:=120) (length:=8) (s:=(285429577/640000000)) (t:=(93129/320000000)) p32k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k16 : partialSum (adjPanel box32) 136 = (142927687/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(57123167/128000000)) (t:=(239539/640000000)) p32k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k17 : partialSum (adjPanel box32) 144 = (143063809/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(142927687/320000000)) (t:=(68061/160000000)) p32k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k18 : partialSum (adjPanel box32) 152 = (143217179/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(143063809/320000000)) (t:=(15337/32000000)) p32k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p32k19 : partialSum (adjPanel box32) 160 = (143388821/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(143217179/320000000)) (t:=(85821/160000000)) p32k18 (by decide +kernel)).trans (by decide +kernel)

theorem price32 : AdjointPrice (9/500) (1/20) box32 (207/500) (11/40) (3/4) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box32) = (143388821/320000000) from p32k19]
  decide +kernel

def box33 : Box := ⟨(881/1000),(191/200),(104/5),(213/500)⟩

def box34 : Box := ⟨(881/1000),(459/500),(104/5),(41/100)⟩
private theorem p34k0 : partialSum (adjPanel box34) 8 = (4739371/128000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(4739371/128000000)) (rfl : partialSum (adjPanel box34) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p34k1 : partialSum (adjPanel box34) 16 = (39558101/256000000) :=
  (append_part (offset:=8) (length:=8) (s:=(4739371/128000000)) (t:=(30079359/256000000)) p34k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k2 : partialSum (adjPanel box34) 24 = (368676499/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(39558101/256000000)) (t:=(85442997/640000000)) p34k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k3 : partialSum (adjPanel box34) 32 = (501813717/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(368676499/1280000000)) (t:=(66568609/640000000)) p34k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k4 : partialSum (adjPanel box34) 40 = (543343311/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(501813717/1280000000)) (t:=(20764797/640000000)) p34k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k5 : partialSum (adjPanel box34) 48 = (552526991/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(543343311/1280000000)) (t:=(28699/4000000)) p34k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k6 : partialSum (adjPanel box34) 56 = (69321879/160000000) :=
  (append_part (offset:=48) (length:=8) (s:=(552526991/1280000000)) (t:=(2048041/1280000000)) p34k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k7 : partialSum (adjPanel box34) 64 = (277553639/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(69321879/160000000)) (t:=(266123/640000000)) p34k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k8 : partialSum (adjPanel box34) 72 = (55526963/128000000) :=
  (append_part (offset:=64) (length:=8) (s:=(277553639/640000000)) (t:=(10147/80000000)) p34k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k9 : partialSum (adjPanel box34) 80 = (555343127/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(55526963/128000000)) (t:=(73497/1280000000)) p34k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k10 : partialSum (adjPanel box34) 88 = (69427251/160000000) :=
  (append_part (offset:=80) (length:=8) (s:=(555343127/1280000000)) (t:=(74881/1280000000)) p34k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k11 : partialSum (adjPanel box34) 96 = (69439781/160000000) :=
  (append_part (offset:=88) (length:=8) (s:=(69427251/160000000)) (t:=(1253/16000000)) p34k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k12 : partialSum (adjPanel box34) 104 = (277826219/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(69439781/160000000)) (t:=(13419/128000000)) p34k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k13 : partialSum (adjPanel box34) 112 = (277915979/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(277826219/640000000)) (t:=(561/4000000)) p34k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k14 : partialSum (adjPanel box34) 120 = (556074719/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(277915979/640000000)) (t:=(242761/1280000000)) p34k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k15 : partialSum (adjPanel box34) 128 = (556407501/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(556074719/1280000000)) (t:=(166391/640000000)) p34k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k16 : partialSum (adjPanel box34) 136 = (139208771/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(556407501/1280000000)) (t:=(427583/1280000000)) p34k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k17 : partialSum (adjPanel box34) 144 = (55731963/128000000) :=
  (append_part (offset:=136) (length:=8) (s:=(139208771/320000000)) (t:=(242273/640000000)) p34k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k18 : partialSum (adjPanel box34) 152 = (278932207/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(55731963/128000000)) (t:=(34049/80000000)) p34k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p34k19 : partialSum (adjPanel box34) 160 = (436307/1000000) :=
  (append_part (offset:=152) (length:=8) (s:=(278932207/640000000)) (t:=(304273/640000000)) p34k18 (by decide +kernel)).trans (by decide +kernel)

theorem price34 : AdjointPrice (9/500) (1/20) box34 (2/5) (3/10) (157/200) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box34) = (436307/1000000) from p34k19]
  decide +kernel

def box35 : Box := ⟨(459/500),(191/200),(104/5),(213/500)⟩
private theorem p35k0 : partialSum (adjPanel box35) 8 = (45846871/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(45846871/1280000000)) (rfl : partialSum (adjPanel box35) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p35k1 : partialSum (adjPanel box35) 16 = (194669283/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(45846871/1280000000)) (t:=(37205603/320000000)) p35k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k2 : partialSum (adjPanel box35) 24 = (18576101/64000000) :=
  (append_part (offset:=16) (length:=8) (s:=(194669283/1280000000)) (t:=(176852737/1280000000)) p35k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k3 : partialSum (adjPanel box35) 32 = (10266807/25600000) :=
  (append_part (offset:=24) (length:=8) (s:=(18576101/64000000)) (t:=(14181833/128000000)) p35k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k4 : partialSum (adjPanel box35) 40 = (139302709/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(10266807/25600000)) (t:=(21935243/640000000)) p35k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k5 : partialSum (adjPanel box35) 48 = (567009079/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(139302709/320000000)) (t:=(9798243/1280000000)) p35k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k6 : partialSum (adjPanel box35) 56 = (284606159/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(567009079/1280000000)) (t:=(2203239/1280000000)) p35k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k7 : partialSum (adjPanel box35) 64 = (71223601/160000000) :=
  (append_part (offset:=56) (length:=8) (s:=(284606159/640000000)) (t:=(57649/128000000)) p35k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k8 : partialSum (adjPanel box35) 72 = (56996571/128000000) :=
  (append_part (offset:=64) (length:=8) (s:=(71223601/160000000)) (t:=(88451/640000000)) p35k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k9 : partialSum (adjPanel box35) 80 = (570046151/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(56996571/128000000)) (t:=(80441/1280000000)) p35k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k10 : partialSum (adjPanel box35) 88 = (285064217/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(570046151/1280000000)) (t:=(82283/1280000000)) p35k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k11 : partialSum (adjPanel box35) 96 = (570239179/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(285064217/640000000)) (t:=(22149/256000000)) p35k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k12 : partialSum (adjPanel box35) 104 = (71298499/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(570239179/1280000000)) (t:=(148813/1280000000)) p35k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k13 : partialSum (adjPanel box35) 112 = (35661767/80000000) :=
  (append_part (offset:=104) (length:=8) (s:=(71298499/160000000)) (t:=(5007/32000000)) p35k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k14 : partialSum (adjPanel box35) 120 = (285429577/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(35661767/80000000)) (t:=(135441/640000000)) p35k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k15 : partialSum (adjPanel box35) 128 = (57123167/128000000) :=
  (append_part (offset:=120) (length:=8) (s:=(285429577/640000000)) (t:=(93129/320000000)) p35k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k16 : partialSum (adjPanel box35) 136 = (142927687/320000000) :=
  (append_part (offset:=128) (length:=8) (s:=(57123167/128000000)) (t:=(239539/640000000)) p35k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k17 : partialSum (adjPanel box35) 144 = (143063809/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(142927687/320000000)) (t:=(68061/160000000)) p35k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k18 : partialSum (adjPanel box35) 152 = (143217179/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(143063809/320000000)) (t:=(15337/32000000)) p35k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p35k19 : partialSum (adjPanel box35) 160 = (143388821/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(143217179/320000000)) (t:=(85821/160000000)) p35k18 (by decide +kernel)).trans (by decide +kernel)

theorem price35 : AdjointPrice (9/500) (1/20) box35 (2/5) (3/10) (3/4) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box35) = (143388821/320000000) from p35k19]
  decide +kernel

def box36 : Box := ⟨(403/500),(191/200),(207/10),(2/5)⟩
private theorem p36k0 : partialSum (adjPanel box36) 8 = (26581823/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(26581823/640000000)) (rfl : partialSum (adjPanel box36) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p36k1 : partialSum (adjPanel box36) 16 = (449749/2560000) :=
  (append_part (offset:=8) (length:=8) (s:=(26581823/640000000)) (t:=(85855427/640000000)) p36k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k2 : partialSum (adjPanel box36) 24 = (422948377/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(449749/2560000)) (t:=(198073877/1280000000)) p36k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k3 : partialSum (adjPanel box36) 32 = (566660843/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(422948377/1280000000)) (t:=(71856233/640000000)) p36k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k4 : partialSum (adjPanel box36) 40 = (24334821/51200000) :=
  (append_part (offset:=32) (length:=8) (s:=(566660843/1280000000)) (t:=(20854841/640000000)) p36k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k5 : partialSum (adjPanel box36) 48 = (1235067/2560000) :=
  (append_part (offset:=40) (length:=8) (s:=(24334821/51200000)) (t:=(366519/51200000)) p36k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k6 : partialSum (adjPanel box36) 56 = (309786627/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(1235067/2560000)) (t:=(1019877/640000000)) p36k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k7 : partialSum (adjPanel box36) 64 = (310047649/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(309786627/640000000)) (t:=(130511/320000000)) p36k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k8 : partialSum (adjPanel box36) 72 = (310129003/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(310047649/640000000)) (t:=(40677/320000000)) p36k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k9 : partialSum (adjPanel box36) 80 = (124065939/256000000) :=
  (append_part (offset:=72) (length:=8) (s:=(310129003/640000000)) (t:=(71689/1280000000)) p36k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k10 : partialSum (adjPanel box36) 88 = (77550277/160000000) :=
  (append_part (offset:=80) (length:=8) (s:=(124065939/256000000)) (t:=(72521/1280000000)) p36k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k11 : partialSum (adjPanel box36) 96 = (24819973/51200000) :=
  (append_part (offset:=88) (length:=8) (s:=(77550277/160000000)) (t:=(97109/1280000000)) p36k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k12 : partialSum (adjPanel box36) 104 = (6206293/12800000) :=
  (append_part (offset:=96) (length:=8) (s:=(24819973/51200000)) (t:=(5199/51200000)) p36k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k13 : partialSum (adjPanel box36) 112 = (124160683/256000000) :=
  (append_part (offset:=104) (length:=8) (s:=(6206293/12800000)) (t:=(34823/256000000)) p36k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k14 : partialSum (adjPanel box36) 120 = (621038513/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(124160683/256000000)) (t:=(117549/640000000)) p36k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k15 : partialSum (adjPanel box36) 128 = (621360871/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(621038513/1280000000)) (t:=(161179/640000000)) p36k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k16 : partialSum (adjPanel box36) 136 = (621769149/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(621360871/1280000000)) (t:=(204139/640000000)) p36k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k17 : partialSum (adjPanel box36) 144 = (622230163/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(621769149/1280000000)) (t:=(230507/640000000)) p36k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k18 : partialSum (adjPanel box36) 152 = (155687/320000) :=
  (append_part (offset:=144) (length:=8) (s:=(622230163/1280000000)) (t:=(517837/1280000000)) p36k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p36k19 : partialSum (adjPanel box36) 160 = (311662667/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(155687/320000)) (t:=(288667/640000000)) p36k18 (by decide +kernel)).trans (by decide +kernel)

theorem price36 : AdjointPrice (9/500) (1/20) box36 (2/5) (13/40) (141/200) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box36) = (311662667/640000000) from p36k19]
  decide +kernel

def box37 : Box := ⟨(191/200),(1103/1000),(103/5),(221/500)⟩
private theorem p37k0 : partialSum (adjPanel box37) 8 = (44824143/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(44824143/1280000000)) (rfl : partialSum (adjPanel box37) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p37k1 : partialSum (adjPanel box37) 16 = (48445687/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(44824143/1280000000)) (t:=(29791721/256000000)) p37k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k2 : partialSum (adjPanel box37) 24 = (2373173/8000000) :=
  (append_part (offset:=16) (length:=8) (s:=(48445687/320000000)) (t:=(46481233/320000000)) p37k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k3 : partialSum (adjPanel box37) 32 = (533792341/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(2373173/8000000)) (t:=(154084661/1280000000)) p37k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k4 : partialSum (adjPanel box37) 40 = (36332661/80000000) :=
  (append_part (offset:=32) (length:=8) (s:=(533792341/1280000000)) (t:=(9506047/256000000)) p37k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k5 : partialSum (adjPanel box37) 48 = (148027981/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(36332661/80000000)) (t:=(2697337/320000000)) p37k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k6 : partialSum (adjPanel box37) 56 = (1486457/3200000) :=
  (append_part (offset:=48) (length:=8) (s:=(148027981/320000000)) (t:=(617719/320000000)) p37k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k7 : partialSum (adjPanel box37) 64 = (297611833/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(1486457/3200000)) (t:=(320433/640000000)) p37k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k8 : partialSum (adjPanel box37) 72 = (297713641/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(297611833/640000000)) (t:=(6363/40000000)) p37k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k9 : partialSum (adjPanel box37) 80 = (595518293/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(297713641/640000000)) (t:=(91011/1280000000)) p37k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k10 : partialSum (adjPanel box37) 88 = (595611853/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(595518293/1280000000)) (t:=(2339/32000000)) p37k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k11 : partialSum (adjPanel box37) 96 = (297869597/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(595611853/1280000000)) (t:=(127341/1280000000)) p37k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k12 : partialSum (adjPanel box37) 104 = (297955723/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(297869597/640000000)) (t:=(43063/320000000)) p37k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k13 : partialSum (adjPanel box37) 112 = (119228967/256000000) :=
  (append_part (offset:=104) (length:=8) (s:=(297955723/640000000)) (t:=(233389/1280000000)) p37k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k14 : partialSum (adjPanel box37) 120 = (596463587/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(119228967/256000000)) (t:=(9961/40000000)) p37k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k15 : partialSum (adjPanel box37) 128 = (37306651/80000000) :=
  (append_part (offset:=120) (length:=8) (s:=(596463587/1280000000)) (t:=(442829/1280000000)) p37k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k16 : partialSum (adjPanel box37) 136 = (298731301/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(37306651/80000000)) (t:=(278093/640000000)) p37k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k17 : partialSum (adjPanel box37) 144 = (23923813/51200000) :=
  (append_part (offset:=136) (length:=8) (s:=(298731301/640000000)) (t:=(632723/1280000000)) p37k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k18 : partialSum (adjPanel box37) 152 = (37425611/80000000) :=
  (append_part (offset:=144) (length:=8) (s:=(23923813/51200000)) (t:=(714451/1280000000)) p37k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p37k19 : partialSum (adjPanel box37) 160 = (599611509/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(37425611/80000000)) (t:=(801733/1280000000)) p37k18 (by decide +kernel)).trans (by decide +kernel)

theorem price37 : AdjointPrice (9/500) (1/20) box37 (2/5) (13/40) (71/100) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box37) = (599611509/1280000000) from p37k19]
  decide +kernel

def box38 : Box := ⟨(403/500),(1103/1000),(103/5),(221/500)⟩

def box39 : Box := ⟨(403/500),(191/200),(41/2),(19/50)⟩

def box40 : Box := ⟨(191/200),(1103/1000),(41/2),(439/1000)⟩
private theorem p40k0 : partialSum (adjPanel box40) 8 = (8965411/256000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(8965411/256000000)) (rfl : partialSum (adjPanel box40) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p40k1 : partialSum (adjPanel box40) 16 = (192520351/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(8965411/256000000)) (t:=(9230831/80000000)) p40k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k2 : partialSum (adjPanel box40) 24 = (374444091/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(192520351/1280000000)) (t:=(9096187/64000000)) p40k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k3 : partialSum (adjPanel box40) 32 = (262841383/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(374444091/1280000000)) (t:=(6049547/51200000)) p40k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k4 : partialSum (adjPanel box40) 40 = (286476267/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(262841383/640000000)) (t:=(5908721/160000000)) p40k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k5 : partialSum (adjPanel box40) 48 = (116736981/256000000) :=
  (append_part (offset:=40) (length:=8) (s:=(286476267/640000000)) (t:=(10732371/1280000000)) p40k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k6 : partialSum (adjPanel box40) 56 = (14653453/32000000) :=
  (append_part (offset:=48) (length:=8) (s:=(116736981/256000000)) (t:=(490643/256000000)) p40k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k7 : partialSum (adjPanel box40) 64 = (293387107/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(14653453/32000000)) (t:=(318047/640000000)) p40k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k8 : partialSum (adjPanel box40) 72 = (586980679/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(293387107/640000000)) (t:=(41293/256000000)) p40k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k9 : partialSum (adjPanel box40) 80 = (36691887/80000000) :=
  (append_part (offset:=72) (length:=8) (s:=(586980679/1280000000)) (t:=(89513/1280000000)) p40k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k10 : partialSum (adjPanel box40) 88 = (73395301/160000000) :=
  (append_part (offset:=80) (length:=8) (s:=(36691887/80000000)) (t:=(11527/160000000)) p40k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k11 : partialSum (adjPanel box40) 96 = (14682193/32000000) :=
  (append_part (offset:=88) (length:=8) (s:=(73395301/160000000)) (t:=(979/10000000)) p40k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k12 : partialSum (adjPanel box40) 104 = (587457367/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(14682193/32000000)) (t:=(169647/1280000000)) p40k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k13 : partialSum (adjPanel box40) 112 = (73460967/160000000) :=
  (append_part (offset:=104) (length:=8) (s:=(587457367/1280000000)) (t:=(230369/1280000000)) p40k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k14 : partialSum (adjPanel box40) 120 = (73500347/160000000) :=
  (append_part (offset:=112) (length:=8) (s:=(73460967/160000000)) (t:=(1969/8000000)) p40k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k15 : partialSum (adjPanel box40) 128 = (73555109/160000000) :=
  (append_part (offset:=120) (length:=8) (s:=(73500347/160000000)) (t:=(27381/80000000)) p40k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k16 : partialSum (adjPanel box40) 136 = (294491659/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(73555109/160000000)) (t:=(271223/640000000)) p40k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k17 : partialSum (adjPanel box40) 144 = (589599793/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(294491659/640000000)) (t:=(24659/51200000)) p40k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k18 : partialSum (adjPanel box40) 152 = (147573971/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(589599793/1280000000)) (t:=(696091/1280000000)) p40k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p40k19 : partialSum (adjPanel box40) 160 = (118215403/256000000) :=
  (append_part (offset:=152) (length:=8) (s:=(147573971/320000000)) (t:=(781131/1280000000)) p40k18 (by decide +kernel)).trans (by decide +kernel)

theorem price40 : AdjointPrice (9/500) (1/20) box40 (2/5) (2/5) (731/1000) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box40) = (118215403/256000000) from p40k19]
  decide +kernel

def box41 : Box := ⟨(403/500),(1103/1000),(201/10),(77/200)⟩

def box42 : Box := ⟨(1103/1000),(7/5),(203/10),(467/1000)⟩
private theorem p42k0 : partialSum (adjPanel box42) 8 = (37789827/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(37789827/1280000000)) (rfl : partialSum (adjPanel box42) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p42k1 : partialSum (adjPanel box42) 16 = (1273277/10240000) :=
  (append_part (offset:=8) (length:=8) (s:=(37789827/1280000000)) (t:=(60684899/640000000)) p42k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k2 : partialSum (adjPanel box42) 24 = (155820251/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(1273277/10240000)) (t:=(152480877/1280000000)) p42k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k3 : partialSum (adjPanel box42) 32 = (457404817/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(155820251/640000000)) (t:=(29152863/256000000)) p42k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k4 : partialSum (adjPanel box42) 40 = (101721787/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(457404817/1280000000)) (t:=(25602059/640000000)) p42k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k5 : partialSum (adjPanel box42) 48 = (520633623/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(101721787/256000000)) (t:=(751543/80000000)) p42k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k6 : partialSum (adjPanel box42) 56 = (523467509/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(520633623/1280000000)) (t:=(1416943/640000000)) p42k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k7 : partialSum (adjPanel box42) 64 = (65528357/160000000) :=
  (append_part (offset:=56) (length:=8) (s:=(523467509/1280000000)) (t:=(759347/1280000000)) p42k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k8 : partialSum (adjPanel box42) 72 = (524478921/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(65528357/160000000)) (t:=(50413/256000000)) p42k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k9 : partialSum (adjPanel box42) 80 = (524597577/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(524478921/1280000000)) (t:=(927/10000000)) p42k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k10 : partialSum (adjPanel box42) 88 = (262355931/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(524597577/1280000000)) (t:=(22857/256000000)) p42k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k11 : partialSum (adjPanel box42) 96 = (262435001/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(262355931/640000000)) (t:=(7907/64000000)) p42k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k12 : partialSum (adjPanel box42) 104 = (105017629/256000000) :=
  (append_part (offset:=96) (length:=8) (s:=(262435001/640000000)) (t:=(218143/1280000000)) p42k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k13 : partialSum (adjPanel box42) 112 = (16418381/40000000) :=
  (append_part (offset:=104) (length:=8) (s:=(105017629/256000000)) (t:=(300047/1280000000)) p42k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k14 : partialSum (adjPanel box42) 120 = (52580643/128000000) :=
  (append_part (offset:=112) (length:=8) (s:=(16418381/40000000)) (t:=(209119/640000000)) p42k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k15 : partialSum (adjPanel box42) 128 = (65799311/160000000) :=
  (append_part (offset:=120) (length:=8) (s:=(52580643/128000000)) (t:=(294029/640000000)) p42k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k16 : partialSum (adjPanel box42) 136 = (4118061/10000000) :=
  (append_part (offset:=128) (length:=8) (s:=(65799311/160000000)) (t:=(17933/32000000)) p42k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k17 : partialSum (adjPanel box42) 144 = (52793587/128000000) :=
  (append_part (offset:=136) (length:=8) (s:=(4118061/10000000)) (t:=(412031/640000000)) p42k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k18 : partialSum (adjPanel box42) 152 = (132218623/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(52793587/128000000)) (t:=(469311/640000000)) p42k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p42k19 : partialSum (adjPanel box42) 160 = (264968109/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(132218623/320000000)) (t:=(530863/640000000)) p42k18 (by decide +kernel)).trans (by decide +kernel)

theorem price42 : AdjointPrice (9/500) (1/20) box42 (2/5) (2/5) (799/1000) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box42) = (264968109/640000000) from p42k19]
  decide +kernel

def box43 : Box := ⟨(1103/1000),(313/250),20,(439/1000)⟩
private theorem p43k0 : partialSum (adjPanel box43) 8 = (18422407/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(18422407/640000000)) (rfl : partialSum (adjPanel box43) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p43k1 : partialSum (adjPanel box43) 16 = (146046391/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(18422407/640000000)) (t:=(109201577/1280000000)) p43k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k2 : partialSum (adjPanel box43) 24 = (53039651/256000000) :=
  (append_part (offset:=16) (length:=8) (s:=(146046391/1280000000)) (t:=(14893983/160000000)) p43k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k3 : partialSum (adjPanel box43) 32 = (186235611/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(53039651/256000000)) (t:=(107272967/1280000000)) p43k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k4 : partialSum (adjPanel box43) 40 = (52286541/160000000) :=
  (append_part (offset:=32) (length:=8) (s:=(186235611/640000000)) (t:=(22910553/640000000)) p43k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k5 : partialSum (adjPanel box43) 48 = (428890593/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(52286541/160000000)) (t:=(2119653/256000000)) p43k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k6 : partialSum (adjPanel box43) 56 = (431355229/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(428890593/1280000000)) (t:=(616159/320000000)) p43k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k7 : partialSum (adjPanel box43) 64 = (216006659/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(431355229/1280000000)) (t:=(658089/1280000000)) p43k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k8 : partialSum (adjPanel box43) 72 = (432232899/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(216006659/640000000)) (t:=(219581/1280000000)) p43k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k9 : partialSum (adjPanel box43) 80 = (86465901/256000000) :=
  (append_part (offset:=72) (length:=8) (s:=(432232899/1280000000)) (t:=(48303/640000000)) p43k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k10 : partialSum (adjPanel box43) 88 = (432421389/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(86465901/256000000)) (t:=(22971/320000000)) p43k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k11 : partialSum (adjPanel box43) 96 = (432547453/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(432421389/1280000000)) (t:=(7879/80000000)) p43k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k12 : partialSum (adjPanel box43) 104 = (54089989/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(432547453/1280000000)) (t:=(172459/1280000000)) p43k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k13 : partialSum (adjPanel box43) 112 = (432956351/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(54089989/160000000)) (t:=(236439/1280000000)) p43k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k14 : partialSum (adjPanel box43) 120 = (433284903/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(432956351/1280000000)) (t:=(41069/160000000)) p43k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k15 : partialSum (adjPanel box43) 128 = (216868721/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(433284903/1280000000)) (t:=(452539/1280000000)) p43k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k16 : partialSum (adjPanel box43) 136 = (3474161/10240000) :=
  (append_part (offset:=128) (length:=8) (s:=(216868721/640000000)) (t:=(532683/1280000000)) p43k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k17 : partialSum (adjPanel box43) 144 = (10871927/32000000) :=
  (append_part (offset:=136) (length:=8) (s:=(3474161/10240000)) (t:=(121391/256000000)) p43k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k18 : partialSum (adjPanel box43) 152 = (43556341/128000000) :=
  (append_part (offset:=144) (length:=8) (s:=(10871927/32000000)) (t:=(68633/128000000)) p43k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p43k19 : partialSum (adjPanel box43) 160 = (436333941/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(43556341/128000000)) (t:=(770531/1280000000)) p43k18 (by decide +kernel)).trans (by decide +kernel)

theorem price43 : AdjointPrice (9/500) (1/20) box43 (2/5) (1/2) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box43) = (436333941/1280000000) from p43k19]
  decide +kernel

def box44 : Box := ⟨(313/250),(7/5),(199/10),(493/1000)⟩
private theorem p44k0 : partialSum (adjPanel box44) 8 = (32578543/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(32578543/1280000000)) (rfl : partialSum (adjPanel box44) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p44k1 : partialSum (adjPanel box44) 16 = (66842077/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(32578543/1280000000)) (t:=(101105611/1280000000)) p44k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k2 : partialSum (adjPanel box44) 24 = (261668391/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(66842077/640000000)) (t:=(127984237/1280000000)) p44k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k3 : partialSum (adjPanel box44) 32 = (199850093/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(261668391/1280000000)) (t:=(27606359/256000000)) p44k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k4 : partialSum (adjPanel box44) 40 = (91194437/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(199850093/640000000)) (t:=(56271999/1280000000)) p44k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k5 : partialSum (adjPanel box44) 48 = (234880997/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(91194437/256000000)) (t:=(13789809/1280000000)) p44k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k6 : partialSum (adjPanel box44) 56 = (473149023/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(234880997/640000000)) (t:=(3387029/1280000000)) p44k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k7 : partialSum (adjPanel box44) 64 = (94819123/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(473149023/1280000000)) (t:=(29581/40000000)) p44k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k8 : partialSum (adjPanel box44) 72 = (94884959/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(94819123/256000000)) (t:=(16459/64000000)) p44k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k9 : partialSum (adjPanel box44) 80 = (237287977/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(94884959/256000000)) (t:=(151159/1280000000)) p44k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k10 : partialSum (adjPanel box44) 88 = (118681531/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(237287977/640000000)) (t:=(15017/128000000)) p44k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k11 : partialSum (adjPanel box44) 96 = (237469981/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(118681531/320000000)) (t:=(106919/640000000)) p44k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k12 : partialSum (adjPanel box44) 104 = (4752441/12800000) :=
  (append_part (offset:=96) (length:=8) (s:=(237469981/640000000)) (t:=(152069/640000000)) p44k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k13 : partialSum (adjPanel box44) 112 = (475676193/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(4752441/12800000)) (t:=(432093/1280000000)) p44k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k14 : partialSum (adjPanel box44) 120 = (238148697/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(475676193/1280000000)) (t:=(621201/1280000000)) p44k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k15 : partialSum (adjPanel box44) 128 = (59646713/160000000) :=
  (append_part (offset:=120) (length:=8) (s:=(238148697/640000000)) (t:=(87631/128000000)) p44k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k16 : partialSum (adjPanel box44) 136 = (478227859/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(59646713/160000000)) (t:=(210831/256000000)) p44k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k17 : partialSum (adjPanel box44) 144 = (479462093/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(478227859/1280000000)) (t:=(617117/640000000)) p44k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k18 : partialSum (adjPanel box44) 152 = (480894717/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(479462093/1280000000)) (t:=(89539/80000000)) p44k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p44k19 : partialSum (adjPanel box44) 160 = (60318029/160000000) :=
  (append_part (offset:=152) (length:=8) (s:=(480894717/1280000000)) (t:=(329903/256000000)) p44k18 (by decide +kernel)).trans (by decide +kernel)

theorem price44 : AdjointPrice (9/500) (1/20) box44 (2/5) (1/2) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box44) = (60318029/160000000) from p44k19]
  decide +kernel

def box45 : Box := ⟨(403/500),(7/5),(199/10),(501/1000)⟩

end Borcea.ScaledDrift.Window.M450
