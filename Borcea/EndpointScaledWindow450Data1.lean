import Borcea.EndpointScaledWindowParts

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

def box16 : Box := ⟨(53/250),(403/500),(77/5),(21/100)⟩

def box17 : Box := ⟨(53/250),(403/500),(71/5),(209/1000)⟩

def box18 : Box := ⟨(53/250),(403/500),(68/5),(593/1000)⟩

def box19 : Box := ⟨(403/500),(7/5),(199/10),(1/4)⟩
private theorem p19k0 : partialSum (adjPanel box19) 8 = (10831071/320000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(10831071/320000000)) (rfl : partialSum (adjPanel box19) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p19k1 : partialSum (adjPanel box19) 16 = (69878153/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(10831071/320000000)) (t:=(48216011/640000000)) p19k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k2 : partialSum (adjPanel box19) 24 = (50119431/320000000) :=
  (append_part (offset:=16) (length:=8) (s:=(69878153/640000000)) (t:=(30360709/640000000)) p19k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k3 : partialSum (adjPanel box19) 32 = (112178723/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(50119431/320000000)) (t:=(11939861/640000000)) p19k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k4 : partialSum (adjPanel box19) 40 = (29141097/160000000) :=
  (append_part (offset:=32) (length:=8) (s:=(112178723/640000000)) (t:=(877133/128000000)) p19k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k5 : partialSum (adjPanel box19) 48 = (59273601/320000000) :=
  (append_part (offset:=40) (length:=8) (s:=(29141097/160000000)) (t:=(991407/320000000)) p19k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k6 : partialSum (adjPanel box19) 56 = (238495251/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(59273601/320000000)) (t:=(1400847/1280000000)) p19k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k7 : partialSum (adjPanel box19) 64 = (238852991/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(238495251/1280000000)) (t:=(17887/64000000)) p19k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k8 : partialSum (adjPanel box19) 72 = (238967939/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(238852991/1280000000)) (t:=(28737/320000000)) p19k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k9 : partialSum (adjPanel box19) 80 = (239017143/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(238967939/1280000000)) (t:=(12301/320000000)) p19k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k10 : partialSum (adjPanel box19) 88 = (11953137/64000000) :=
  (append_part (offset:=80) (length:=8) (s:=(239017143/1280000000)) (t:=(45597/1280000000)) p19k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k11 : partialSum (adjPanel box19) 96 = (29890489/160000000) :=
  (append_part (offset:=88) (length:=8) (s:=(11953137/64000000)) (t:=(15293/320000000)) p19k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k12 : partialSum (adjPanel box19) 104 = (29900753/160000000) :=
  (append_part (offset:=96) (length:=8) (s:=(29890489/160000000)) (t:=(1283/20000000)) p19k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k13 : partialSum (adjPanel box19) 112 = (239316993/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(29900753/160000000)) (t:=(110969/1280000000)) p19k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k14 : partialSum (adjPanel box19) 120 = (119734121/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(239316993/1280000000)) (t:=(151249/1280000000)) p19k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k15 : partialSum (adjPanel box19) 128 = (119836131/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(119734121/640000000)) (t:=(10201/64000000)) p19k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k16 : partialSum (adjPanel box19) 136 = (119953647/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(119836131/640000000)) (t:=(29379/160000000)) p19k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k17 : partialSum (adjPanel box19) 144 = (120085841/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(119953647/640000000)) (t:=(66097/320000000)) p19k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k18 : partialSum (adjPanel box19) 152 = (48093491/256000000) :=
  (append_part (offset:=144) (length:=8) (s:=(120085841/640000000)) (t:=(295773/1280000000)) p19k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p19k19 : partialSum (adjPanel box19) 160 = (60199017/320000000) :=
  (append_part (offset:=152) (length:=8) (s:=(48093491/256000000)) (t:=(328613/1280000000)) p19k18 (by decide +kernel)).trans (by decide +kernel)

theorem price19 : AdjointPrice (9/500) (1/20) box19 (23/100) (1/2) (17/20) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box19) = (60199017/320000000) from p19k19]
  decide +kernel

def box20 : Box := ⟨(403/500),(7/5),(199/10),(2/5)⟩
private theorem p20k0 : partialSum (adjPanel box20) 8 = (2770127/64000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(2770127/64000000)) (rfl : partialSum (adjPanel box20) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p20k1 : partialSum (adjPanel box20) 16 = (235131543/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(2770127/64000000)) (t:=(179729003/1280000000)) p20k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k2 : partialSum (adjPanel box20) 24 = (222491349/640000000) :=
  (append_part (offset:=16) (length:=8) (s:=(235131543/1280000000)) (t:=(41970231/256000000)) p20k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k3 : partialSum (adjPanel box20) 32 = (299532739/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(222491349/640000000)) (t:=(7704139/64000000)) p20k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k4 : partialSum (adjPanel box20) 40 = (161107161/320000000) :=
  (append_part (offset:=32) (length:=8) (s:=(299532739/640000000)) (t:=(22681583/640000000)) p20k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k5 : partialSum (adjPanel box20) 48 = (654585867/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(161107161/320000000)) (t:=(10157223/1280000000)) p20k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k6 : partialSum (adjPanel box20) 56 = (328443081/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(654585867/1280000000)) (t:=(460059/256000000)) p20k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k7 : partialSum (adjPanel box20) 64 = (164370879/320000000) :=
  (append_part (offset:=56) (length:=8) (s:=(328443081/640000000)) (t:=(298677/640000000)) p20k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k8 : partialSum (adjPanel box20) 72 = (657678027/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(164370879/320000000)) (t:=(194511/1280000000)) p20k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k9 : partialSum (adjPanel box20) 80 = (6577621/12800000) :=
  (append_part (offset:=72) (length:=8) (s:=(657678027/1280000000)) (t:=(84073/1280000000)) p20k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k10 : partialSum (adjPanel box20) 88 = (164460213/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(6577621/12800000)) (t:=(2461/40000000)) p20k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k11 : partialSum (adjPanel box20) 96 = (657947181/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(164460213/320000000)) (t:=(106329/1280000000)) p20k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k12 : partialSum (adjPanel box20) 104 = (329045597/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(657947181/1280000000)) (t:=(144013/1280000000)) p20k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k13 : partialSum (adjPanel box20) 112 = (65828717/128000000) :=
  (append_part (offset:=104) (length:=8) (s:=(329045597/640000000)) (t:=(24497/160000000)) p20k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k14 : partialSum (adjPanel box20) 120 = (329278577/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(65828717/128000000)) (t:=(8437/40000000)) p20k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k15 : partialSum (adjPanel box20) 128 = (164730871/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(329278577/640000000)) (t:=(36633/128000000)) p20k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k16 : partialSum (adjPanel box20) 136 = (659347873/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(164730871/320000000)) (t:=(424389/1280000000)) p20k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k17 : partialSum (adjPanel box20) 144 = (329913827/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(659347873/1280000000)) (t:=(479781/1280000000)) p20k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k18 : partialSum (adjPanel box20) 152 = (165091479/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(329913827/640000000)) (t:=(269131/640000000)) p20k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p20k19 : partialSum (adjPanel box20) 160 = (330483171/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(165091479/320000000)) (t:=(300213/640000000)) p20k18 (by decide +kernel)).trans (by decide +kernel)

theorem price20 : AdjointPrice (9/500) (1/20) box20 (1/4) (1/2) (141/200) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box20) = (330483171/640000000) from p20k19]
  decide +kernel

def box21 : Box := ⟨(403/500),(33/40),(104/5),(397/1000)⟩

def box22 : Box := ⟨(33/40),(211/250),(104/5),(203/500)⟩
private theorem p22k0 : partialSum (adjPanel box22) 8 = (10347859/256000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(10347859/256000000)) (rfl : partialSum (adjPanel box22) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p22k1 : partialSum (adjPanel box22) 16 = (109906183/640000000) :=
  (append_part (offset:=8) (length:=8) (s:=(10347859/256000000)) (t:=(168073071/1280000000)) p22k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k2 : partialSum (adjPanel box22) 24 = (415893763/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(109906183/640000000)) (t:=(196081397/1280000000)) p22k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k3 : partialSum (adjPanel box22) 32 = (56014289/128000000) :=
  (append_part (offset:=24) (length:=8) (s:=(415893763/1280000000)) (t:=(144249127/1280000000)) p22k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k4 : partialSum (adjPanel box22) 40 = (602144419/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(56014289/128000000)) (t:=(42001529/1280000000)) p22k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k5 : partialSum (adjPanel box22) 48 = (305693097/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(602144419/1280000000)) (t:=(369671/51200000)) p22k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k6 : partialSum (adjPanel box22) 56 = (38339921/80000000) :=
  (append_part (offset:=48) (length:=8) (s:=(305693097/640000000)) (t:=(1026271/640000000)) p22k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k7 : partialSum (adjPanel box22) 64 = (306985243/640000000) :=
  (append_part (offset:=56) (length:=8) (s:=(38339921/80000000)) (t:=(2127/5120000)) p22k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k8 : partialSum (adjPanel box22) 72 = (61413203/128000000) :=
  (append_part (offset:=64) (length:=8) (s:=(306985243/640000000)) (t:=(20193/160000000)) p22k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k9 : partialSum (adjPanel box22) 80 = (307102539/640000000) :=
  (append_part (offset:=72) (length:=8) (s:=(61413203/128000000)) (t:=(9131/160000000)) p22k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k10 : partialSum (adjPanel box22) 88 = (122855857/256000000) :=
  (append_part (offset:=80) (length:=8) (s:=(307102539/640000000)) (t:=(74207/1280000000)) p22k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k11 : partialSum (adjPanel box22) 96 = (614378791/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(122855857/256000000)) (t:=(49753/640000000)) p22k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k12 : partialSum (adjPanel box22) 104 = (614511381/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(614378791/1280000000)) (t:=(13259/128000000)) p22k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k13 : partialSum (adjPanel box22) 112 = (614689173/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(614511381/1280000000)) (t:=(1389/10000000)) p22k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k14 : partialSum (adjPanel box22) 120 = (307464111/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(614689173/1280000000)) (t:=(239049/1280000000)) p22k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k15 : partialSum (adjPanel box22) 128 = (153814133/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(307464111/640000000)) (t:=(32831/128000000)) p22k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k16 : partialSum (adjPanel box22) 136 = (615677243/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(153814133/320000000)) (t:=(420711/1280000000)) p22k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k17 : partialSum (adjPanel box22) 144 = (616153381/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(615677243/1280000000)) (t:=(238069/640000000)) p22k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k18 : partialSum (adjPanel box22) 152 = (308344197/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(616153381/1280000000)) (t:=(535013/1280000000)) p22k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p22k19 : partialSum (adjPanel box22) 160 = (617285391/1280000000) :=
  (append_part (offset:=152) (length:=8) (s:=(308344197/640000000)) (t:=(596997/1280000000)) p22k18 (by decide +kernel)).trans (by decide +kernel)

theorem price22 : AdjointPrice (9/500) (1/20) box22 (2/5) (3/10) (351/500) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box22) = (617285391/1280000000) from p22k19]
  decide +kernel

def box23 : Box := ⟨(211/250),(863/1000),(104/5),(83/200)⟩
private theorem p23k0 : partialSum (adjPanel box23) 8 = (10179417/256000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(10179417/256000000)) (rfl : partialSum (adjPanel box23) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p23k1 : partialSum (adjPanel box23) 16 = (54683857/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(10179417/256000000)) (t:=(167838343/1280000000)) p23k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k2 : partialSum (adjPanel box23) 24 = (419889543/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(54683857/320000000)) (t:=(40230823/256000000)) p23k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k3 : partialSum (adjPanel box23) 32 = (142285631/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(419889543/1280000000)) (t:=(149252981/1280000000)) p23k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k4 : partialSum (adjPanel box23) 40 = (612501889/1280000000) :=
  (append_part (offset:=32) (length:=8) (s:=(142285631/320000000)) (t:=(8671873/256000000)) p23k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k5 : partialSum (adjPanel box23) 48 = (622091139/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(612501889/1280000000)) (t:=(38357/5120000)) p23k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k6 : partialSum (adjPanel box23) 56 = (31211497/64000000) :=
  (append_part (offset:=48) (length:=8) (s:=(622091139/1280000000)) (t:=(2138801/1280000000)) p23k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k7 : partialSum (adjPanel box23) 64 = (31239291/64000000) :=
  (append_part (offset:=56) (length:=8) (s:=(31211497/64000000)) (t:=(13897/32000000)) p23k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k8 : partialSum (adjPanel box23) 72 = (312477583/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(31239291/64000000)) (t:=(84673/640000000)) p23k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k9 : partialSum (adjPanel box23) 80 = (78129017/160000000) :=
  (append_part (offset:=72) (length:=8) (s:=(312477583/640000000)) (t:=(7697/128000000)) p23k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k10 : partialSum (adjPanel box23) 88 = (156277553/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(78129017/160000000)) (t:=(19519/320000000)) p23k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k11 : partialSum (adjPanel box23) 96 = (39075953/80000000) :=
  (append_part (offset:=88) (length:=8) (s:=(156277553/320000000)) (t:=(26259/320000000)) p23k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k12 : partialSum (adjPanel box23) 104 = (625355639/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(39075953/80000000)) (t:=(140391/1280000000)) p23k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k13 : partialSum (adjPanel box23) 112 = (625543811/1280000000) :=
  (append_part (offset:=104) (length:=8) (s:=(625355639/1280000000)) (t:=(47043/320000000)) p23k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k14 : partialSum (adjPanel box23) 120 = (625797491/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(625543811/1280000000)) (t:=(3171/16000000)) p23k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k15 : partialSum (adjPanel box23) 128 = (31307271/64000000) :=
  (append_part (offset:=120) (length:=8) (s:=(625797491/1280000000)) (t:=(347929/1280000000)) p23k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k16 : partialSum (adjPanel box23) 136 = (626592537/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(31307271/64000000)) (t:=(447117/1280000000)) p23k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k17 : partialSum (adjPanel box23) 144 = (62709977/128000000) :=
  (append_part (offset:=136) (length:=8) (s:=(626592537/1280000000)) (t:=(507233/1280000000)) p23k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k18 : partialSum (adjPanel box23) 152 = (627669723/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(62709977/128000000)) (t:=(569953/1280000000)) p23k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p23k19 : partialSum (adjPanel box23) 160 = (78538333/160000000) :=
  (append_part (offset:=152) (length:=8) (s:=(627669723/1280000000)) (t:=(636941/1280000000)) p23k18 (by decide +kernel)).trans (by decide +kernel)

theorem price23 : AdjointPrice (9/500) (1/20) box23 (2/5) (11/40) (337/500) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box23) = (78538333/160000000) from p23k19]
  decide +kernel

def box24 : Box := ⟨(863/1000),(881/1000),(104/5),(21/50)⟩
private theorem p24k0 : partialSum (adjPanel box24) 8 = (6214407/160000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(6214407/160000000)) (rfl : partialSum (adjPanel box24) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p24k1 : partialSum (adjPanel box24) 16 = (214127247/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(6214407/160000000)) (t:=(164411991/1280000000)) p24k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k2 : partialSum (adjPanel box24) 24 = (20640831/64000000) :=
  (append_part (offset:=16) (length:=8) (s:=(214127247/1280000000)) (t:=(198689373/1280000000)) p24k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k3 : partialSum (adjPanel box24) 32 = (281452671/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(20640831/64000000)) (t:=(75044361/640000000)) p24k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k4 : partialSum (adjPanel box24) 40 = (37928519/80000000) :=
  (append_part (offset:=32) (length:=8) (s:=(281452671/640000000)) (t:=(21975481/640000000)) p24k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k5 : partialSum (adjPanel box24) 48 = (616611069/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(37928519/80000000)) (t:=(1950953/256000000)) p24k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k6 : partialSum (adjPanel box24) 56 = (618793281/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(616611069/1280000000)) (t:=(545553/320000000)) p24k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k7 : partialSum (adjPanel box24) 64 = (123872391/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(618793281/1280000000)) (t:=(284337/640000000)) p24k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k8 : partialSum (adjPanel box24) 72 = (619535617/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(123872391/256000000)) (t:=(86831/640000000)) p24k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k9 : partialSum (adjPanel box24) 80 = (12392291/25600000) :=
  (append_part (offset:=72) (length:=8) (s:=(619535617/1280000000)) (t:=(78933/1280000000)) p24k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k10 : partialSum (adjPanel box24) 88 = (309847323/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(12392291/25600000)) (t:=(2503/40000000)) p24k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k11 : partialSum (adjPanel box24) 96 = (309901313/640000000) :=
  (append_part (offset:=88) (length:=8) (s:=(309847323/640000000)) (t:=(5399/64000000)) p24k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k12 : partialSum (adjPanel box24) 104 = (154986807/320000000) :=
  (append_part (offset:=96) (length:=8) (s:=(309901313/640000000)) (t:=(72301/640000000)) p24k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k13 : partialSum (adjPanel box24) 112 = (19379407/40000000) :=
  (append_part (offset:=104) (length:=8) (s:=(154986807/320000000)) (t:=(48449/320000000)) p24k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k14 : partialSum (adjPanel box24) 120 = (155100883/320000000) :=
  (append_part (offset:=112) (length:=8) (s:=(19379407/40000000)) (t:=(65627/320000000)) p24k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k15 : partialSum (adjPanel box24) 128 = (620763879/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(155100883/320000000)) (t:=(360347/1280000000)) p24k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k16 : partialSum (adjPanel box24) 136 = (621226581/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(620763879/1280000000)) (t:=(231351/640000000)) p24k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k17 : partialSum (adjPanel box24) 144 = (310875867/640000000) :=
  (append_part (offset:=136) (length:=8) (s:=(621226581/1280000000)) (t:=(525153/1280000000)) p24k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k18 : partialSum (adjPanel box24) 152 = (311171351/640000000) :=
  (append_part (offset:=144) (length:=8) (s:=(310875867/640000000)) (t:=(73871/160000000)) p24k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p24k19 : partialSum (adjPanel box24) 160 = (311501523/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(311171351/640000000)) (t:=(82543/160000000)) p24k18 (by decide +kernel)).trans (by decide +kernel)

theorem price24 : AdjointPrice (9/500) (1/20) box24 (2/5) (257/1000) (339/500) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box24) = (311501523/640000000) from p24k19]
  decide +kernel

def box25 : Box := ⟨(863/1000),(881/1000),(104/5),(83/200)⟩
private theorem p25k0 : partialSum (adjPanel box25) 8 = (24636041/640000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(24636041/640000000)) (rfl : partialSum (adjPanel box25) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p25k1 : partialSum (adjPanel box25) 16 = (8391841/51200000) :=
  (append_part (offset:=8) (length:=8) (s:=(24636041/640000000)) (t:=(160523943/1280000000)) p25k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k2 : partialSum (adjPanel box25) 24 = (399251723/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(8391841/51200000)) (t:=(94727849/640000000)) p25k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k3 : partialSum (adjPanel box25) 32 = (271799389/640000000) :=
  (append_part (offset:=24) (length:=8) (s:=(399251723/1280000000)) (t:=(28869411/256000000)) p25k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k4 : partialSum (adjPanel box25) 40 = (293253041/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(271799389/640000000)) (t:=(5363413/160000000)) p25k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k5 : partialSum (adjPanel box25) 48 = (298003089/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(293253041/640000000)) (t:=(148439/20000000)) p25k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k6 : partialSum (adjPanel box25) 56 = (598127053/1280000000) :=
  (append_part (offset:=48) (length:=8) (s:=(298003089/640000000)) (t:=(16967/10240000)) p25k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k7 : partialSum (adjPanel box25) 64 = (3741741/8000000) :=
  (append_part (offset:=56) (length:=8) (s:=(598127053/1280000000)) (t:=(551507/1280000000)) p25k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k8 : partialSum (adjPanel box25) 72 = (299423419/640000000) :=
  (append_part (offset:=64) (length:=8) (s:=(3741741/8000000)) (t:=(84139/640000000)) p25k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k9 : partialSum (adjPanel box25) 80 = (598923053/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(299423419/640000000)) (t:=(15243/256000000)) p25k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k10 : partialSum (adjPanel box25) 88 = (299500311/640000000) :=
  (append_part (offset:=80) (length:=8) (s:=(598923053/1280000000)) (t:=(77569/1280000000)) p25k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k11 : partialSum (adjPanel box25) 96 = (37444057/80000000) :=
  (append_part (offset:=88) (length:=8) (s:=(299500311/640000000)) (t:=(10429/128000000)) p25k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k12 : partialSum (adjPanel box25) 104 = (37452769/80000000) :=
  (append_part (offset:=96) (length:=8) (s:=(37444057/80000000)) (t:=(1089/10000000)) p25k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k13 : partialSum (adjPanel box25) 112 = (29971559/64000000) :=
  (append_part (offset:=104) (length:=8) (s:=(37452769/80000000)) (t:=(46719/320000000)) p25k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k14 : partialSum (adjPanel box25) 120 = (599684171/1280000000) :=
  (append_part (offset:=112) (length:=8) (s:=(29971559/64000000)) (t:=(252991/1280000000)) p25k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k15 : partialSum (adjPanel box25) 128 = (150007779/320000000) :=
  (append_part (offset:=120) (length:=8) (s:=(599684171/1280000000)) (t:=(69389/256000000)) p25k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k16 : partialSum (adjPanel box25) 136 = (600476647/1280000000) :=
  (append_part (offset:=128) (length:=8) (s:=(150007779/320000000)) (t:=(445531/1280000000)) p25k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k17 : partialSum (adjPanel box25) 144 = (15024541/32000000) :=
  (append_part (offset:=136) (length:=8) (s:=(600476647/1280000000)) (t:=(504993/1280000000)) p25k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k18 : partialSum (adjPanel box25) 152 = (24061969/51200000) :=
  (append_part (offset:=144) (length:=8) (s:=(15024541/32000000)) (t:=(113517/256000000)) p25k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p25k19 : partialSum (adjPanel box25) 160 = (60218367/128000000) :=
  (append_part (offset:=152) (length:=8) (s:=(24061969/51200000)) (t:=(126889/256000000)) p25k18 (by decide +kernel)).trans (by decide +kernel)

theorem price25 : AdjointPrice (9/500) (1/20) box25 (2/5) (263/1000) (717/1000) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box25) = (60218367/128000000) from p25k19]
  decide +kernel

def box26 : Box := ⟨(863/1000),(881/1000),(104/5),(407/1000)⟩
private theorem p26k0 : partialSum (adjPanel box26) 8 = (48579423/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(48579423/1280000000)) (rfl : partialSum (adjPanel box26) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p26k1 : partialSum (adjPanel box26) 16 = (203161403/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(48579423/1280000000)) (t:=(7729099/64000000)) p26k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k2 : partialSum (adjPanel box26) 24 = (378919343/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(203161403/1280000000)) (t:=(8787897/64000000)) p26k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k3 : partialSum (adjPanel box26) 32 = (513732271/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(378919343/1280000000)) (t:=(526613/5000000)) p26k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k4 : partialSum (adjPanel box26) 40 = (111018481/256000000) :=
  (append_part (offset:=32) (length:=8) (s:=(513732271/1280000000)) (t:=(20680067/640000000)) p26k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k5 : partialSum (adjPanel box26) 48 = (564217101/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(111018481/256000000)) (t:=(1140587/160000000)) p26k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k6 : partialSum (adjPanel box26) 56 = (141561989/320000000) :=
  (append_part (offset:=48) (length:=8) (s:=(564217101/1280000000)) (t:=(406171/256000000)) p26k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k7 : partialSum (adjPanel box26) 64 = (113355021/256000000) :=
  (append_part (offset:=56) (length:=8) (s:=(141561989/320000000)) (t:=(527149/1280000000)) p26k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k8 : partialSum (adjPanel box26) 72 = (70866963/160000000) :=
  (append_part (offset:=64) (length:=8) (s:=(113355021/256000000)) (t:=(160599/1280000000)) p26k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k9 : partialSum (adjPanel box26) 80 = (567008301/1280000000) :=
  (append_part (offset:=72) (length:=8) (s:=(70866963/160000000)) (t:=(72597/1280000000)) p26k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k10 : partialSum (adjPanel box26) 88 = (567082003/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(567008301/1280000000)) (t:=(36851/640000000)) p26k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k11 : partialSum (adjPanel box26) 96 = (567180771/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(567082003/1280000000)) (t:=(6173/80000000)) p26k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k12 : partialSum (adjPanel box26) 104 = (283656377/640000000) :=
  (append_part (offset:=96) (length:=8) (s:=(567180771/1280000000)) (t:=(131983/1280000000)) p26k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k13 : partialSum (adjPanel box26) 112 = (283744839/640000000) :=
  (append_part (offset:=104) (length:=8) (s:=(283656377/640000000)) (t:=(44231/320000000)) p26k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k14 : partialSum (adjPanel box26) 120 = (70966061/160000000) :=
  (append_part (offset:=112) (length:=8) (s:=(283744839/640000000)) (t:=(23881/128000000)) p26k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k15 : partialSum (adjPanel box26) 128 = (568055559/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(70966061/160000000)) (t:=(327071/1280000000)) p26k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k16 : partialSum (adjPanel box26) 136 = (284237869/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(568055559/1280000000)) (t:=(420179/1280000000)) p26k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k17 : partialSum (adjPanel box26) 144 = (142237969/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(284237869/640000000)) (t:=(238069/640000000)) p26k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k18 : partialSum (adjPanel box26) 152 = (569486889/1280000000) :=
  (append_part (offset:=144) (length:=8) (s:=(142237969/320000000)) (t:=(535013/1280000000)) p26k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p26k19 : partialSum (adjPanel box26) 160 = (285041943/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(569486889/1280000000)) (t:=(596997/1280000000)) p26k18 (by decide +kernel)).trans (by decide +kernel)

theorem price26 : AdjointPrice (9/500) (1/20) box26 (2/5) (11/40) (771/1000) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box26) = (285041943/640000000) from p26k19]
  decide +kernel

def box27 : Box := ⟨(211/250),(881/1000),(104/5),(53/125)⟩

def box28 : Box := ⟨(211/250),(881/1000),(104/5),(393/1000)⟩

def box29 : Box := ⟨(881/1000),(191/200),(104/5),(207/500)⟩
private theorem p29k0 : partialSum (adjPanel box29) 8 = (1491371/40000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(1491371/40000000)) (rfl : partialSum (adjPanel box29) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p29k1 : partialSum (adjPanel box29) 16 = (200952987/1280000000) :=
  (append_part (offset:=8) (length:=8) (s:=(1491371/40000000)) (t:=(30645823/256000000)) p29k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k2 : partialSum (adjPanel box29) 24 = (378335199/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(200952987/1280000000)) (t:=(44345553/320000000)) p29k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k3 : partialSum (adjPanel box29) 32 = (129066263/320000000) :=
  (append_part (offset:=24) (length:=8) (s:=(378335199/1280000000)) (t:=(137929853/1280000000)) p29k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k4 : partialSum (adjPanel box29) 40 = (279279243/640000000) :=
  (append_part (offset:=32) (length:=8) (s:=(129066263/320000000)) (t:=(21146717/640000000)) p29k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k5 : partialSum (adjPanel box29) 48 = (283963901/640000000) :=
  (append_part (offset:=40) (length:=8) (s:=(279279243/640000000)) (t:=(2342329/320000000)) p29k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k6 : partialSum (adjPanel box29) 56 = (285010219/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(283963901/640000000)) (t:=(523159/320000000)) p29k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k7 : partialSum (adjPanel box29) 64 = (35660311/80000000) :=
  (append_part (offset:=56) (length:=8) (s:=(285010219/640000000)) (t:=(272269/640000000)) p29k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k8 : partialSum (adjPanel box29) 72 = (570731231/1280000000) :=
  (append_part (offset:=64) (length:=8) (s:=(35660311/80000000)) (t:=(33251/256000000)) p29k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k9 : partialSum (adjPanel box29) 80 = (35675409/80000000) :=
  (append_part (offset:=72) (length:=8) (s:=(570731231/1280000000)) (t:=(75313/1280000000)) p29k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k10 : partialSum (adjPanel box29) 88 = (142720819/320000000) :=
  (append_part (offset:=80) (length:=8) (s:=(35675409/80000000)) (t:=(19183/320000000)) p29k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k11 : partialSum (adjPanel box29) 96 = (570986281/1280000000) :=
  (append_part (offset:=88) (length:=8) (s:=(142720819/320000000)) (t:=(20601/256000000)) p29k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k12 : partialSum (adjPanel box29) 104 = (571124073/1280000000) :=
  (append_part (offset:=96) (length:=8) (s:=(570986281/1280000000)) (t:=(2153/20000000)) p29k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k13 : partialSum (adjPanel box29) 112 = (571309/1280000) :=
  (append_part (offset:=104) (length:=8) (s:=(571124073/1280000000)) (t:=(184927/1280000000)) p29k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k14 : partialSum (adjPanel box29) 120 = (71444813/160000000) :=
  (append_part (offset:=112) (length:=8) (s:=(571309/1280000)) (t:=(7797/40000000)) p29k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k15 : partialSum (adjPanel box29) 128 = (571901467/1280000000) :=
  (append_part (offset:=120) (length:=8) (s:=(71444813/160000000)) (t:=(342963/1280000000)) p29k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k16 : partialSum (adjPanel box29) 136 = (286170861/640000000) :=
  (append_part (offset:=128) (length:=8) (s:=(571901467/1280000000)) (t:=(88051/256000000)) p29k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k17 : partialSum (adjPanel box29) 144 = (143210207/320000000) :=
  (append_part (offset:=136) (length:=8) (s:=(286170861/640000000)) (t:=(249553/640000000)) p29k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k18 : partialSum (adjPanel box29) 152 = (143350547/320000000) :=
  (append_part (offset:=144) (length:=8) (s:=(143210207/320000000)) (t:=(7017/16000000)) p29k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p29k19 : partialSum (adjPanel box29) 160 = (287014727/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(143350547/320000000)) (t:=(313633/640000000)) p29k18 (by decide +kernel)).trans (by decide +kernel)

theorem price29 : AdjointPrice (9/500) (1/20) box29 (2/5) (11/40) (19/25) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box29) = (287014727/640000000) from p29k19]
  decide +kernel

def box30 : Box := ⟨(881/1000),(459/500),(104/5),(211/500)⟩
private theorem p30k0 : partialSum (adjPanel box30) 8 = (48398373/1280000000) :=
  (append_part (offset:=0) (length:=8) (s:=0) (t:=(48398373/1280000000)) (rfl : partialSum (adjPanel box30) 0=0) (by decide +kernel)).trans (by decide +kernel)

private theorem p30k1 : partialSum (adjPanel box30) 16 = (51883773/320000000) :=
  (append_part (offset:=8) (length:=8) (s:=(48398373/1280000000)) (t:=(159136719/1280000000)) p30k0 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k2 : partialSum (adjPanel box30) 24 = (398849819/1280000000) :=
  (append_part (offset:=16) (length:=8) (s:=(51883773/320000000)) (t:=(191314727/1280000000)) p30k1 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k3 : partialSum (adjPanel box30) 32 = (546695221/1280000000) :=
  (append_part (offset:=24) (length:=8) (s:=(398849819/1280000000)) (t:=(73922701/640000000)) p30k2 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k4 : partialSum (adjPanel box30) 40 = (14765687/32000000) :=
  (append_part (offset:=32) (length:=8) (s:=(546695221/1280000000)) (t:=(43932259/1280000000)) p30k3 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k5 : partialSum (adjPanel box30) 48 = (600398449/1280000000) :=
  (append_part (offset:=40) (length:=8) (s:=(14765687/32000000)) (t:=(9770969/1280000000)) p30k4 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k6 : partialSum (adjPanel box30) 56 = (301293971/640000000) :=
  (append_part (offset:=48) (length:=8) (s:=(600398449/1280000000)) (t:=(2189493/1280000000)) p30k5 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k7 : partialSum (adjPanel box30) 64 = (603159327/1280000000) :=
  (append_part (offset:=56) (length:=8) (s:=(301293971/640000000)) (t:=(114277/256000000)) p30k6 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k8 : partialSum (adjPanel box30) 72 = (120666813/256000000) :=
  (append_part (offset:=64) (length:=8) (s:=(603159327/1280000000)) (t:=(87369/640000000)) p30k7 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k9 : partialSum (adjPanel box30) 80 = (6034133/12800000) :=
  (append_part (offset:=72) (length:=8) (s:=(120666813/256000000)) (t:=(15847/256000000)) p30k8 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k10 : partialSum (adjPanel box30) 88 = (603494239/1280000000) :=
  (append_part (offset:=80) (length:=8) (s:=(6034133/12800000)) (t:=(80939/1280000000)) p30k9 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k11 : partialSum (adjPanel box30) 96 = (120720667/256000000) :=
  (append_part (offset:=88) (length:=8) (s:=(603494239/1280000000)) (t:=(13637/160000000)) p30k10 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k12 : partialSum (adjPanel box30) 104 = (30187467/64000000) :=
  (append_part (offset:=96) (length:=8) (s:=(120720667/256000000)) (t:=(29201/256000000)) p30k11 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k13 : partialSum (adjPanel box30) 112 = (75493163/160000000) :=
  (append_part (offset:=104) (length:=8) (s:=(30187467/64000000)) (t:=(48991/320000000)) p30k12 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k14 : partialSum (adjPanel box30) 120 = (302105071/640000000) :=
  (append_part (offset:=112) (length:=8) (s:=(75493163/160000000)) (t:=(132419/640000000)) p30k13 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k15 : partialSum (adjPanel box30) 128 = (302287361/640000000) :=
  (append_part (offset:=120) (length:=8) (s:=(302105071/640000000)) (t:=(18229/64000000)) p30k14 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k16 : partialSum (adjPanel box30) 136 = (15126081/32000000) :=
  (append_part (offset:=128) (length:=8) (s:=(302287361/640000000)) (t:=(234259/640000000)) p30k15 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k17 : partialSum (adjPanel box30) 144 = (605574561/1280000000) :=
  (append_part (offset:=136) (length:=8) (s:=(15126081/32000000)) (t:=(531321/1280000000)) p30k16 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k18 : partialSum (adjPanel box30) 152 = (60617293/128000000) :=
  (append_part (offset:=144) (length:=8) (s:=(605574561/1280000000)) (t:=(598369/1280000000)) p30k17 (by decide +kernel)).trans (by decide +kernel)

private theorem p30k19 : partialSum (adjPanel box30) 160 = (303421013/640000000) :=
  (append_part (offset:=152) (length:=8) (s:=(60617293/128000000)) (t:=(83637/160000000)) p30k18 (by decide +kernel)).trans (by decide +kernel)

theorem price30 : AdjointPrice (9/500) (1/20) box30 (207/500) (263/1000) (703/1000) := by
  unfold AdjointPrice
  rw [show sumPrice (adjPanel box30) = (303421013/640000000) from p30k19]
  decide +kernel

end Borcea.ScaledDrift.Window.M450
