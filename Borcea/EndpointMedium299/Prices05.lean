import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1809 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (20626577799636007251) 250000000000000000), (Rat.mk' (928291) 8192), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (2474019) 4000000)⟩

private theorem f1809_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8721/10000)=f1809 := by decide +kernel

private theorem p1809k8 : fixed f1809 128 8=398220370667 :=
  step (rfl : fixed f1809 128 0=0) (by decide +kernel : part f1809 128 0 8=398220370667)

private theorem p1809k16 : fixed f1809 128 16=5795673724526 :=
  step p1809k8 (by decide +kernel : part f1809 128 8 8=5397453353859)

private theorem p1809k24 : fixed f1809 128 24=25109339882102 :=
  step p1809k16 (by decide +kernel : part f1809 128 16 8=19313666157576)

private theorem p1809k32 : fixed f1809 128 32=64405173819905 :=
  step p1809k24 (by decide +kernel : part f1809 128 24 8=39295833937803)

private theorem p1809k40 : fixed f1809 128 40=122224807714724 :=
  step p1809k32 (by decide +kernel : part f1809 128 32 8=57819633894819)

private theorem p1809k48 : fixed f1809 128 48=190920693859449 :=
  step p1809k40 (by decide +kernel : part f1809 128 40 8=68695886144725)

private theorem p1809k56 : fixed f1809 128 56=261178192593647 :=
  step p1809k48 (by decide +kernel : part f1809 128 48 8=70257498734198)

private theorem p1809k64 : fixed f1809 128 64=325585555114340 :=
  step p1809k56 (by decide +kernel : part f1809 128 56 8=64407362520693)

private theorem p1809k72 : fixed f1809 128 72=379627789668286 :=
  step p1809k64 (by decide +kernel : part f1809 128 64 8=54042234553946)

private theorem p1809k80 : fixed f1809 128 80=411565910489969 :=
  step p1809k72 (by decide +kernel : part f1809 128 72 8=31938120821683)

private theorem p1809k88 : fixed f1809 128 88=420959277883227 :=
  step p1809k80 (by decide +kernel : part f1809 128 80 8=9393367393258)

private theorem p1809k96 : fixed f1809 128 96=430175724620986 :=
  step p1809k88 (by decide +kernel : part f1809 128 88 8=9216446737759)

private theorem p1809k101 : fixed f1809 128 101=435509093421722 :=
  step p1809k96 (by decide +kernel : part f1809 128 96 5=5333368800736)

theorem n1809 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8721/10000)) 128 101=435509093421722 := f1809_eq ▸ p1809k101

private def f1810 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (896807730418956837) 10000000000000000), (Rat.mk' (499849) 4096), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (2474019) 4000000)⟩

private theorem f1810_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8721/10000)=f1810 := by decide +kernel

private theorem p1810k8 : fixed f1810 64 8=362770166304 :=
  step (rfl : fixed f1810 64 0=0) (by decide +kernel : part f1810 64 0 8=362770166304)

private theorem p1810k16 : fixed f1810 64 16=3952836172077 :=
  step p1810k8 (by decide +kernel : part f1810 64 8 8=3590066005773)

private theorem p1810k24 : fixed f1810 64 24=11463198204803 :=
  step p1810k16 (by decide +kernel : part f1810 64 16 8=7510362032726)

private theorem p1810k32 : fixed f1810 64 32=19148043537824 :=
  step p1810k24 (by decide +kernel : part f1810 64 24 8=7684845333021)

private theorem p1810k40 : fixed f1810 64 40=23758897609676 :=
  step p1810k32 (by decide +kernel : part f1810 64 32 8=4610854071852)

private theorem p1810k48 : fixed f1810 64 48=24661497966594 :=
  step p1810k40 (by decide +kernel : part f1810 64 40 8=902600356918)

private theorem p1810k51 : fixed f1810 64 51=24948852418137 :=
  step p1810k48 (by decide +kernel : part f1810 64 48 3=287354451543)

theorem n1810 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8721/10000)) 64 51=24948852418137 := f1810_eq ▸ p1810k51

private def f1811 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (813609219033) 10000000000), (Rat.mk' (499849) 4096), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1811_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8619/10000)=f1811 := by decide +kernel

private theorem p1811k8 : fixed f1811 128 8=396782444000 :=
  step (rfl : fixed f1811 128 0=0) (by decide +kernel : part f1811 128 0 8=396782444000)

private theorem p1811k16 : fixed f1811 128 16=5708774639023 :=
  step p1811k8 (by decide +kernel : part f1811 128 8 8=5311992195023)

private theorem p1811k24 : fixed f1811 128 24=24311111272086 :=
  step p1811k16 (by decide +kernel : part f1811 128 16 8=18602336633063)

private theorem p1811k32 : fixed f1811 128 32=61138379473265 :=
  step p1811k24 (by decide +kernel : part f1811 128 24 8=36827268201179)

private theorem p1811k40 : fixed f1811 128 40=113876194351007 :=
  step p1811k32 (by decide +kernel : part f1811 128 32 8=52737814877742)

private theorem p1811k48 : fixed f1811 128 48=175340967497740 :=
  step p1811k40 (by decide +kernel : part f1811 128 40 8=61464773146733)

private theorem p1811k56 : fixed f1811 128 56=238030006557776 :=
  step p1811k48 (by decide +kernel : part f1811 128 48 8=62689039060036)

private theorem p1811k64 : fixed f1811 128 64=296783133231243 :=
  step p1811k56 (by decide +kernel : part f1811 128 56 8=58753126673467)

private theorem p1811k72 : fixed f1811 128 72=348802809310747 :=
  step p1811k64 (by decide +kernel : part f1811 128 64 8=52019676079504)

private theorem p1811k80 : fixed f1811 128 80=382294680893379 :=
  step p1811k72 (by decide +kernel : part f1811 128 72 8=33491871582632)

private theorem p1811k88 : fixed f1811 128 88=392440518617660 :=
  step p1811k80 (by decide +kernel : part f1811 128 80 8=10145837724281)

private theorem p1811k96 : fixed f1811 128 96=402455687333016 :=
  step p1811k88 (by decide +kernel : part f1811 128 88 8=10015168715356)

private theorem p1811k101 : fixed f1811 128 101=410644910415800 :=
  step p1811k96 (by decide +kernel : part f1811 128 96 5=8189223082784)

theorem n1811 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8619/10000)) 128 101=410644910415800 := f1811_eq ▸ p1811k101

private def f1812 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (813609219033) 10000000000), (Rat.mk' (499849) 4096), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1812_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4217/5000)=f1812 := by decide +kernel

private theorem p1812k8 : fixed f1812 128 8=395203961135 :=
  step (rfl : fixed f1812 128 0=0) (by decide +kernel : part f1812 128 0 8=395203961135)

private theorem p1812k16 : fixed f1812 128 16=5616779665090 :=
  step p1812k8 (by decide +kernel : part f1812 128 8 8=5221575703955)

private theorem p1812k24 : fixed f1812 128 24=23495800699624 :=
  step p1812k16 (by decide +kernel : part f1812 128 16 8=17879021034534)

private theorem p1812k32 : fixed f1812 128 32=57965366802995 :=
  step p1812k24 (by decide +kernel : part f1812 128 24 8=34469566103371)

private theorem p1812k40 : fixed f1812 128 40=106314309867846 :=
  step p1812k32 (by decide +kernel : part f1812 128 32 8=48348943064851)

private theorem p1812k48 : fixed f1812 128 48=162446774517897 :=
  step p1812k40 (by decide +kernel : part f1812 128 40 8=56132464650051)

private theorem p1812k56 : fixed f1812 128 56=221180438975068 :=
  step p1812k48 (by decide +kernel : part f1812 128 48 8=58733664457171)

private theorem p1812k64 : fixed f1812 128 64=280035790240807 :=
  step p1812k56 (by decide +kernel : part f1812 128 56 8=58855351265739)

private theorem p1812k72 : fixed f1812 128 72=338622458183781 :=
  step p1812k64 (by decide +kernel : part f1812 128 64 8=58586667942974)

private theorem p1812k80 : fixed f1812 128 80=372746728505588 :=
  step p1812k72 (by decide +kernel : part f1812 128 72 8=34124270321807)

private theorem p1812k88 : fixed f1812 128 88=382892566229869 :=
  step p1812k80 (by decide +kernel : part f1812 128 80 8=10145837724281)

private theorem p1812k96 : fixed f1812 128 96=392907734945225 :=
  step p1812k88 (by decide +kernel : part f1812 128 88 8=10015168715356)

private theorem p1812k101 : fixed f1812 128 101=402956625052765 :=
  step p1812k96 (by decide +kernel : part f1812 128 96 5=10048890107540)

theorem n1812 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4217/5000)) 128 101=402956625052765 := f1812_eq ▸ p1812k101

private def f1815 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (13448673455616) 152587890625), (Rat.mk' (6349235823) 50000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1361989) 2000000)⟩

private theorem f1815_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8751/10000)=f1815 := by decide +kernel

private theorem p1815k8 : fixed f1815 128 8=397387612357 :=
  step (rfl : fixed f1815 128 0=0) (by decide +kernel : part f1815 128 0 8=397387612357)

private theorem p1815k16 : fixed f1815 128 16=5746315382887 :=
  step p1815k8 (by decide +kernel : part f1815 128 8 8=5348927770530)

private theorem p1815k24 : fixed f1815 128 24=24644640929129 :=
  step p1815k16 (by decide +kernel : part f1815 128 16 8=18898325546242)

private theorem p1815k32 : fixed f1815 128 32=62441686013903 :=
  step p1815k24 (by decide +kernel : part f1815 128 24 8=37797045084774)

private theorem p1815k40 : fixed f1815 128 40=117058198858264 :=
  step p1815k32 (by decide +kernel : part f1815 128 32 8=54616512844361)

private theorem p1815k48 : fixed f1815 128 48=180916559206411 :=
  step p1815k40 (by decide +kernel : part f1815 128 40 8=63858360348147)

private theorem p1815k56 : fixed f1815 128 56=245556238141035 :=
  step p1815k48 (by decide +kernel : part f1815 128 48 8=64639678934624)

private theorem p1815k64 : fixed f1815 128 64=304733434664544 :=
  step p1815k56 (by decide +kernel : part f1815 128 56 8=59177196523509)

private theorem p1815k72 : fixed f1815 128 72=354635840268384 :=
  step p1815k64 (by decide +kernel : part f1815 128 64 8=49902405603840)

private theorem p1815k80 : fixed f1815 128 80=378200231516157 :=
  step p1815k72 (by decide +kernel : part f1815 128 72 8=23564391247773)

private theorem p1815k88 : fixed f1815 128 88=384064924371072 :=
  step p1815k80 (by decide +kernel : part f1815 128 80 8=5864692854915)

private theorem p1815k96 : fixed f1815 128 96=389401884224900 :=
  step p1815k88 (by decide +kernel : part f1815 128 88 8=5336959853828)

private theorem p1815k100 : fixed f1815 128 100=393285188399161 :=
  step p1815k96 (by decide +kernel : part f1815 128 96 4=3883304174261)

theorem n1815 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8751/10000)) 128 100=393285188399161 := f1815_eq ▸ p1815k100

private def f1816 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (19047707469) 200000000), (Rat.mk' (71407) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1816_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8619/10000)=f1816 := by decide +kernel

private theorem p1816k8 : fixed f1816 128 8=396400346033 :=
  step (rfl : fixed f1816 128 0=0) (by decide +kernel : part f1816 128 0 8=396400346033)

private theorem p1816k16 : fixed f1816 128 16=5685843194086 :=
  step p1816k8 (by decide +kernel : part f1816 128 8 8=5289442848053)

private theorem p1816k24 : fixed f1816 128 24=24077642993615 :=
  step p1816k16 (by decide +kernel : part f1816 128 16 8=18391799799529)

private theorem p1816k32 : fixed f1816 128 32=60050218444377 :=
  step p1816k24 (by decide +kernel : part f1816 128 24 8=35972575450762)

private theorem p1816k40 : fixed f1816 128 40=110670015021961 :=
  step p1816k32 (by decide +kernel : part f1816 128 32 8=50619796577584)

private theorem p1816k48 : fixed f1816 128 48=168221939693477 :=
  step p1816k40 (by decide +kernel : part f1816 128 40 8=57551924671516)

private theorem p1816k56 : fixed f1816 128 56=224951260300035 :=
  step p1816k48 (by decide +kernel : part f1816 128 48 8=56729320606558)

private theorem p1816k64 : fixed f1816 128 64=275713571058331 :=
  step p1816k56 (by decide +kernel : part f1816 128 56 8=50762310758296)

private theorem p1816k72 : fixed f1816 128 72=317464573533755 :=
  step p1816k64 (by decide +kernel : part f1816 128 64 8=41751002475424)

private theorem p1816k80 : fixed f1816 128 80=335126574422544 :=
  step p1816k72 (by decide +kernel : part f1816 128 72 8=17662000888789)

private theorem p1816k88 : fixed f1816 128 88=339124111064189 :=
  step p1816k80 (by decide +kernel : part f1816 128 80 8=3997536641645)

private theorem p1816k96 : fixed f1816 128 96=342784643540782 :=
  step p1816k88 (by decide +kernel : part f1816 128 88 8=3660532476593)

private theorem p1816k101 : fixed f1816 128 101=346189521135114 :=
  step p1816k96 (by decide +kernel : part f1816 128 96 5=3404877594332)

theorem n1816 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8619/10000)) 128 101=346189521135114 := f1816_eq ▸ p1816k101

private def f1817 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (33718272) 390625), (Rat.mk' (71407) 512), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1817_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4217/5000)=f1817 := by decide +kernel

private theorem p1817k8 : fixed f1817 128 8=394299784583 :=
  step (rfl : fixed f1817 128 0=0) (by decide +kernel : part f1817 128 0 8=394299784583)

private theorem p1817k16 : fixed f1817 128 16=5562453520678 :=
  step p1817k8 (by decide +kernel : part f1817 128 8 8=5168153736095)

private theorem p1817k24 : fixed f1817 128 24=22998181647316 :=
  step p1817k16 (by decide +kernel : part f1817 128 16 8=17435728126638)

private theorem p1817k32 : fixed f1817 128 32=55911121538488 :=
  step p1817k24 (by decide +kernel : part f1817 128 24 8=32912939891172)

private theorem p1817k40 : fixed f1817 128 40=100894536743074 :=
  step p1817k32 (by decide +kernel : part f1817 128 32 8=44983415204586)

private theorem p1817k48 : fixed f1817 128 48=151634098918551 :=
  step p1817k40 (by decide +kernel : part f1817 128 40 8=50739562175477)

private theorem p1817k56 : fixed f1817 128 56=203176169868214 :=
  step p1817k48 (by decide +kernel : part f1817 128 48 8=51542070949663)

private theorem p1817k64 : fixed f1817 128 64=253379528249206 :=
  step p1817k56 (by decide +kernel : part f1817 128 56 8=50203358380992)

private theorem p1817k72 : fixed f1817 128 72=302070410829809 :=
  step p1817k64 (by decide +kernel : part f1817 128 64 8=48690882580603)

private theorem p1817k80 : fixed f1817 128 80=329023456122295 :=
  step p1817k72 (by decide +kernel : part f1817 128 72 8=26953045292486)

private theorem p1817k88 : fixed f1817 128 88=336293419818056 :=
  step p1817k80 (by decide +kernel : part f1817 128 80 8=7269963695761)

private theorem p1817k96 : fixed f1817 128 96=343282921581933 :=
  step p1817k88 (by decide +kernel : part f1817 128 88 8=6989501763877)

private theorem p1817k101 : fixed f1817 128 101=350381389967767 :=
  step p1817k96 (by decide +kernel : part f1817 128 96 5=7098468385834)

theorem n1817 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4217/5000)) 128 101=350381389967767 := f1817_eq ▸ p1817k101

private def f1819 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (720125952) 9765625), (Rat.mk' (71407) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1819_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2029/2500)=f1819 := by decide +kernel

private theorem p1819k8 : fixed f1819 16 8=55707636410 :=
  step (rfl : fixed f1819 16 0=0) (by decide +kernel : part f1819 16 0 8=55707636410)

private theorem p1819k13 : fixed f1819 16 13=78615353449 :=
  step p1819k8 (by decide +kernel : part f1819 16 8 5=22907717039)

theorem n1819 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2029/2500)) 16 13=78615353449 := f1819_eq ▸ p1819k13

private def f1823 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (720125952) 9765625), (Rat.mk' (44444650761) 400000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (2436918789) 2500000000)⟩

private theorem f1823_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1683/2000)=f1823 := by decide +kernel

private theorem p1823k8 : fixed f1823 64 8=351027140332 :=
  step (rfl : fixed f1823 64 0=0) (by decide +kernel : part f1823 64 0 8=351027140332)

private theorem p1823k16 : fixed f1823 64 16=3551538887063 :=
  step p1823k8 (by decide +kernel : part f1823 64 8 8=3200511746731)

private theorem p1823k24 : fixed f1823 64 24=9867205412735 :=
  step p1823k16 (by decide +kernel : part f1823 64 16 8=6315666525672)

private theorem p1823k32 : fixed f1823 64 32=17512545876290 :=
  step p1823k24 (by decide +kernel : part f1823 64 24 8=7645340463555)

private theorem p1823k40 : fixed f1823 64 40=25237695956520 :=
  step p1823k32 (by decide +kernel : part f1823 64 32 8=7725150080230)

private theorem p1823k48 : fixed f1823 64 48=27630999957985 :=
  step p1823k40 (by decide +kernel : part f1823 64 40 8=2393304001465)

private theorem p1823k50 : fixed f1823 64 50=28548818364012 :=
  step p1823k48 (by decide +kernel : part f1823 64 48 2=917818406027)

theorem n1823 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1683/2000)) 64 50=28548818364012 := f1823_eq ▸ p1823k50

private def f1824 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (813609219033) 10000000000), (Rat.mk' (499849) 4096), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (7938837) 8000000)⟩

private theorem f1824_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8267/10000)=f1824 := by decide +kernel

private theorem p1824k8 : fixed f1824 64 8=345463230543 :=
  step (rfl : fixed f1824 64 0=0) (by decide +kernel : part f1824 64 0 8=345463230543)

private theorem p1824k16 : fixed f1824 64 16=3346753976081 :=
  step p1824k8 (by decide +kernel : part f1824 64 8 8=3001290745538)

private theorem p1824k24 : fixed f1824 64 24=8866017336805 :=
  step p1824k16 (by decide +kernel : part f1824 64 16 8=5519263360724)

private theorem p1824k32 : fixed f1824 64 32=15187709512344 :=
  step p1824k24 (by decide +kernel : part f1824 64 24 8=6321692175539)

private theorem p1824k40 : fixed f1824 64 40=21232376520487 :=
  step p1824k32 (by decide +kernel : part f1824 64 32 8=6044667008143)

private theorem p1824k48 : fixed f1824 64 48=22813050841241 :=
  step p1824k40 (by decide +kernel : part f1824 64 40 8=1580674320754)

private theorem p1824k51 : fixed f1824 64 51=23848543389817 :=
  step p1824k48 (by decide +kernel : part f1824 64 48 3=1035492548576)

theorem n1824 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8267/10000)) 64 51=23848543389817 := f1824_eq ▸ p1824k51

private def f1825 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (720125952) 9765625), (Rat.mk' (499849) 4096), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1825_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2029/2500)=f1825 := by decide +kernel

private theorem p1825k8 : fixed f1825 64 8=341179622615 :=
  step (rfl : fixed f1825 64 0=0) (by decide +kernel : part f1825 64 0 8=341179622615)

private theorem p1825k16 : fixed f1825 64 16=3171575882811 :=
  step p1825k8 (by decide +kernel : part f1825 64 8 8=2830396260196)

private theorem p1825k24 : fixed f1825 64 24=7938092857703 :=
  step p1825k16 (by decide +kernel : part f1825 64 16 8=4766516974892)

private theorem p1825k32 : fixed f1825 64 32=12969686672301 :=
  step p1825k24 (by decide +kernel : part f1825 64 24 8=5031593814598)

private theorem p1825k40 : fixed f1825 64 40=19385047347244 :=
  step p1825k32 (by decide +kernel : part f1825 64 32 8=6415360674943)

private theorem p1825k48 : fixed f1825 64 48=22028286368468 :=
  step p1825k40 (by decide +kernel : part f1825 64 40 8=2643239021224)

private theorem p1825k51 : fixed f1825 64 51=23748208231337 :=
  step p1825k48 (by decide +kernel : part f1825 64 48 3=1719921862869)

theorem n1825 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2029/2500)) 64 51=23748208231337 := f1825_eq ▸ p1825k51

private def f1826 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (33718272) 390625), (Rat.mk' (71407) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1826_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2029/2500)=f1826 := by decide +kernel

private theorem p1826k8 : fixed f1826 64 8=341804152787 :=
  step (rfl : fixed f1826 64 0=0) (by decide +kernel : part f1826 64 0 8=341804152787)

private theorem p1826k16 : fixed f1826 64 16=3218971143232 :=
  step p1826k8 (by decide +kernel : part f1826 64 8 8=2877166990445)

private theorem p1826k24 : fixed f1826 64 24=8374209610113 :=
  step p1826k16 (by decide +kernel : part f1826 64 16 8=5155238466881)

private theorem p1826k32 : fixed f1826 64 32=14929435497312 :=
  step p1826k24 (by decide +kernel : part f1826 64 24 8=6555225887199)

private theorem p1826k40 : fixed f1826 64 40=21001862043551 :=
  step p1826k32 (by decide +kernel : part f1826 64 32 8=6072426546239)

private theorem p1826k48 : fixed f1826 64 48=22133669000656 :=
  step p1826k40 (by decide +kernel : part f1826 64 40 8=1131806957105)

private theorem p1826k51 : fixed f1826 64 51=22878144090156 :=
  step p1826k48 (by decide +kernel : part f1826 64 48 3=744475089500)

theorem n1826 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2029/2500)) 64 51=22878144090156 := f1826_eq ▸ p1826k51

private def f1843 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (5564749034117) 80000000000), (Rat.mk' (28911071631) 320000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (732034733) 1250000000)⟩

private theorem f1843_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4541/5000)=f1843 := by decide +kernel

private theorem p1843k8 : fixed f1843 128 8=399991337886 :=
  step (rfl : fixed f1843 128 0=0) (by decide +kernel : part f1843 128 0 8=399991337886)

private theorem p1843k16 : fixed f1843 128 16=5906900866445 :=
  step p1843k8 (by decide +kernel : part f1843 128 8 8=5506909528559)

private theorem p1843k24 : fixed f1843 128 24=26184445525955 :=
  step p1843k16 (by decide +kernel : part f1843 128 16 8=20277544659510)

private theorem p1843k32 : fixed f1843 128 32=69127424348990 :=
  step p1843k24 (by decide +kernel : part f1843 128 24 8=42942978823035)

private theorem p1843k40 : fixed f1843 128 40=135380910580336 :=
  step p1843k32 (by decide +kernel : part f1843 128 32 8=66253486231346)

private theorem p1843k48 : fixed f1843 128 48=218097349997592 :=
  step p1843k40 (by decide +kernel : part f1843 128 40 8=82716439417256)

private theorem p1843k56 : fixed f1843 128 56=306691578672554 :=
  step p1843k48 (by decide +kernel : part f1843 128 48 8=88594228674962)

private theorem p1843k64 : fixed f1843 128 64=391071428357293 :=
  step p1843k56 (by decide +kernel : part f1843 128 56 8=84379849684739)

private theorem p1843k72 : fixed f1843 128 72=463918400883432 :=
  step p1843k64 (by decide +kernel : part f1843 128 64 8=72846972526139)

private theorem p1843k80 : fixed f1843 128 80=514218529171410 :=
  step p1843k72 (by decide +kernel : part f1843 128 72 8=50300128287978)

private theorem p1843k88 : fixed f1843 128 88=532051518564826 :=
  step p1843k80 (by decide +kernel : part f1843 128 80 8=17832989393416)

private theorem p1843k96 : fixed f1843 128 96=548362014151755 :=
  step p1843k88 (by decide +kernel : part f1843 128 88 8=16310495586929)

private theorem p1843k104 : fixed f1843 128 104=559621921311746 :=
  step p1843k96 (by decide +kernel : part f1843 128 96 8=11259907159991)

private theorem p1843k108 : fixed f1843 128 108=562172090274132 :=
  step p1843k104 (by decide +kernel : part f1843 128 104 4=2550168962386)

theorem n1843 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4541/5000)) 128 108=562172090274132 := f1843_eq ▸ p1843k108

private def f1844 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (5564749034117) 80000000000), (Rat.mk' (28911071631) 320000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1844_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8999/10000)=f1844 := by decide +kernel

private theorem p1844k8 : fixed f1844 64 8=367959129235 :=
  step (rfl : fixed f1844 64 0=0) (by decide +kernel : part f1844 64 0 8=367959129235)

private theorem p1844k16 : fixed f1844 64 16=4194167857998 :=
  step p1844k8 (by decide +kernel : part f1844 64 8 8=3826208728763)

private theorem p1844k24 : fixed f1844 64 24=12985635107643 :=
  step p1844k16 (by decide +kernel : part f1844 64 16 8=8791467249645)

private theorem p1844k32 : fixed f1844 64 32=23406814437780 :=
  step p1844k24 (by decide +kernel : part f1844 64 24 8=10421179330137)

private theorem p1844k40 : fixed f1844 64 40=31631377953691 :=
  step p1844k32 (by decide +kernel : part f1844 64 32 8=8224563515911)

private theorem p1844k48 : fixed f1844 64 48=34254165859472 :=
  step p1844k40 (by decide +kernel : part f1844 64 40 8=2622787905781)

private theorem p1844k53 : fixed f1844 64 53=35717121231250 :=
  step p1844k48 (by decide +kernel : part f1844 64 48 5=1462955371778)

theorem n1844 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8999/10000)) 64 53=35717121231250 := f1844_eq ▸ p1844k53

private def f1845 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (241945610179) 3200000000), (Rat.mk' (15567500109) 160000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1845_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8999/10000)=f1845 := by decide +kernel

private theorem p1845k8 : fixed f1845 128 8=399126060791 :=
  step (rfl : fixed f1845 128 0=0) (by decide +kernel : part f1845 128 0 8=399126060791)

private theorem p1845k16 : fixed f1845 128 16=5854478061263 :=
  step p1845k8 (by decide +kernel : part f1845 128 8 8=5455352000472)

private theorem p1845k24 : fixed f1845 128 24=25681110680914 :=
  step p1845k16 (by decide +kernel : part f1845 128 16 8=19826632619651)

private theorem p1845k32 : fixed f1845 128 32=66935855857597 :=
  step p1845k24 (by decide +kernel : part f1845 128 24 8=41254745176683)

private theorem p1845k40 : fixed f1845 128 40=129439298172650 :=
  step p1845k32 (by decide +kernel : part f1845 128 32 8=62503442315053)

private theorem p1845k48 : fixed f1845 128 48=206301209263732 :=
  step p1845k40 (by decide +kernel : part f1845 128 40 8=76861911091082)

private theorem p1845k56 : fixed f1845 128 56=287976313012234 :=
  step p1845k48 (by decide +kernel : part f1845 128 48 8=81675103748502)

private theorem p1845k64 : fixed f1845 128 64=366009734207477 :=
  step p1845k56 (by decide +kernel : part f1845 128 56 8=78033421195243)

private theorem p1845k72 : fixed f1845 128 72=434500552162902 :=
  step p1845k64 (by decide +kernel : part f1845 128 64 8=68490817955425)

private theorem p1845k80 : fixed f1845 128 80=473889369601345 :=
  step p1845k72 (by decide +kernel : part f1845 128 72 8=39388817438443)

private theorem p1845k88 : fixed f1845 128 88=485582398711421 :=
  step p1845k80 (by decide +kernel : part f1845 128 80 8=11693029110076)

private theorem p1845k96 : fixed f1845 128 96=496041398888874 :=
  step p1845k88 (by decide +kernel : part f1845 128 88 8=10459000177453)

private theorem p1845k104 : fixed f1845 128 104=507784249992649 :=
  step p1845k96 (by decide +kernel : part f1845 128 96 8=11742851103775)

private theorem p1845k106 : fixed f1845 128 106=509405813021748 :=
  step p1845k104 (by decide +kernel : part f1845 128 104 2=1621563029099)

theorem n1845 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8999/10000)) 128 106=509405813021748 := f1845_eq ▸ p1845k106

private def f1847 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (2384892443193) 32000000000), (Rat.mk' (9637023877) 100000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1847_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8999/10000)=f1847 := by decide +kernel

private theorem p1847k8 : fixed f1847 128 8=399282706618 :=
  step (rfl : fixed f1847 128 0=0) (by decide +kernel : part f1847 128 0 8=399282706618)

private theorem p1847k16 : fixed f1847 128 16=5864347458178 :=
  step p1847k8 (by decide +kernel : part f1847 128 8 8=5465064751560)

private theorem p1847k24 : fixed f1847 128 24=25778411340542 :=
  step p1847k16 (by decide +kernel : part f1847 128 16 8=19914063882364)

private theorem p1847k32 : fixed f1847 128 32=67374609016092 :=
  step p1847k24 (by decide +kernel : part f1847 128 24 8=41596197675550)

private theorem p1847k40 : fixed f1847 128 40=130707649676959 :=
  step p1847k32 (by decide +kernel : part f1847 128 32 8=63333040660867)

private theorem p1847k48 : fixed f1847 128 48=209049280308420 :=
  step p1847k40 (by decide +kernel : part f1847 128 40 8=78341630631461)

private theorem p1847k56 : fixed f1847 128 56=292850124305490 :=
  step p1847k48 (by decide +kernel : part f1847 128 48 8=83800843997070)

private theorem p1847k64 : fixed f1847 128 64=373493642255218 :=
  step p1847k56 (by decide +kernel : part f1847 128 56 8=80643517949728)

private theorem p1847k72 : fixed f1847 128 72=444825322975700 :=
  step p1847k64 (by decide +kernel : part f1847 128 64 8=71331680720482)

private theorem p1847k80 : fixed f1847 128 80=486353402528880 :=
  step p1847k72 (by decide +kernel : part f1847 128 72 8=41528079553180)

private theorem p1847k88 : fixed f1847 128 88=498960601072366 :=
  step p1847k80 (by decide +kernel : part f1847 128 80 8=12607198543486)

private theorem p1847k96 : fixed f1847 128 96=510322341489153 :=
  step p1847k88 (by decide +kernel : part f1847 128 88 8=11361740416787)

private theorem p1847k104 : fixed f1847 128 104=523109080007005 :=
  step p1847k96 (by decide +kernel : part f1847 128 96 8=12786738517852)

private theorem p1847k112 : fixed f1847 128 112=527886035517864 :=
  step p1847k104 (by decide +kernel : part f1847 128 104 8=4776955510859)

private theorem p1847k120 : fixed f1847 128 120=528954338088002 :=
  step p1847k112 (by decide +kernel : part f1847 128 112 8=1068302570138)

private theorem p1847k128 : fixed f1847 128 128=529079411412623 :=
  step p1847k120 (by decide +kernel : part f1847 128 120 8=125073324621)

theorem n1847 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8999/10000)) 128 128=529079411412623 := f1847_eq ▸ p1847k128

private def f1848 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (103690975791) 1280000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1848_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8999/10000)=f1848 := by decide +kernel

private theorem p1848k8 : fixed f1848 64 8=367035911678 :=
  step (rfl : fixed f1848 64 0=0) (by decide +kernel : part f1848 64 0 8=367035911678)

private theorem p1848k16 : fixed f1848 64 16=4155422972560 :=
  step p1848k8 (by decide +kernel : part f1848 64 8 8=3788387060882)

private theorem p1848k24 : fixed f1848 64 24=12619253719198 :=
  step p1848k16 (by decide +kernel : part f1848 64 16 8=8463830746638)

private theorem p1848k32 : fixed f1848 64 32=22091758612337 :=
  step p1848k24 (by decide +kernel : part f1848 64 24 8=9472504893139)

private theorem p1848k40 : fixed f1848 64 40=28207420767782 :=
  step p1848k32 (by decide +kernel : part f1848 64 32 8=6115662155445)

private theorem p1848k48 : fixed f1848 64 48=29377298103427 :=
  step p1848k40 (by decide +kernel : part f1848 64 40 8=1169877335645)

private theorem p1848k56 : fixed f1848 64 56=30222508655452 :=
  step p1848k48 (by decide +kernel : part f1848 64 48 8=845210552025)

private theorem p1848k64 : fixed f1848 64 64=30269690533470 :=
  step p1848k56 (by decide +kernel : part f1848 64 56 8=47181878018)

theorem n1848 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8999/10000)) 64 64=30269690533470 := f1848_eq ▸ p1848k64

private def f1851 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (1551560844197) 20000000000), (Rat.mk' (41746432) 390625), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (46608243) 78125000)⟩

private theorem f1851_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8967/10000)=f1851 := by decide +kernel

private theorem p1851k8 : fixed f1851 128 8=398860908859 :=
  step (rfl : fixed f1851 128 0=0) (by decide +kernel : part f1851 128 0 8=398860908859)

private theorem p1851k16 : fixed f1851 128 16=5835536869467 :=
  step p1851k8 (by decide +kernel : part f1851 128 8 8=5436675960608)

private theorem p1851k24 : fixed f1851 128 24=25484623552891 :=
  step p1851k16 (by decide +kernel : part f1851 128 16 8=19649086683424)

private theorem p1851k32 : fixed f1851 128 32=65995218684572 :=
  step p1851k24 (by decide +kernel : part f1851 128 24 8=40510595131681)

private theorem p1851k40 : fixed f1851 128 40=126438702568665 :=
  step p1851k32 (by decide +kernel : part f1851 128 32 8=60443483884093)

private theorem p1851k48 : fixed f1851 128 48=199088152671626 :=
  step p1851k40 (by decide +kernel : part f1851 128 40 8=72649450102961)

private theorem p1851k56 : fixed f1851 128 56=273832052947926 :=
  step p1851k48 (by decide +kernel : part f1851 128 48 8=74743900276300)

private theorem p1851k64 : fixed f1851 128 64=342192132777868 :=
  step p1851k56 (by decide +kernel : part f1851 128 56 8=68360079829942)

private theorem p1851k72 : fixed f1851 128 72=398885966720201 :=
  step p1851k64 (by decide +kernel : part f1851 128 64 8=56693833942333)

private theorem p1851k80 : fixed f1851 128 80=434859306577576 :=
  step p1851k72 (by decide +kernel : part f1851 128 72 8=35973339857375)

private theorem p1851k88 : fixed f1851 128 88=445935082988017 :=
  step p1851k80 (by decide +kernel : part f1851 128 80 8=11075776410441)

private theorem p1851k96 : fixed f1851 128 96=456051975980979 :=
  step p1851k88 (by decide +kernel : part f1851 128 88 8=10116892992962)

private theorem p1851k104 : fixed f1851 128 104=463064532242800 :=
  step p1851k96 (by decide +kernel : part f1851 128 96 8=7012556261821)

private theorem p1851k112 : fixed f1851 128 112=465231576863565 :=
  step p1851k104 (by decide +kernel : part f1851 128 104 8=2167044620765)

private theorem p1851k120 : fixed f1851 128 120=465641997143776 :=
  step p1851k112 (by decide +kernel : part f1851 128 112 8=410420280211)

private theorem p1851k128 : fixed f1851 128 128=465681520283512 :=
  step p1851k120 (by decide +kernel : part f1851 128 120 8=39523139736)

theorem n1851 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8967/10000)) 128 128=465681520283512 := f1851_eq ▸ p1851k128

private def f1852 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (67459167139) 800000000), (Rat.mk' (44957696) 390625), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (46608243) 78125000)⟩

private theorem f1852_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8967/10000)=f1852 := by decide +kernel

private theorem p1852k8 : fixed f1852 64 8=365224571497 :=
  step (rfl : fixed f1852 64 0=0) (by decide +kernel : part f1852 64 0 8=365224571497)

private theorem p1852k16 : fixed f1852 64 16=4052510696368 :=
  step p1852k8 (by decide +kernel : part f1852 64 8 8=3687286124871)

private theorem p1852k24 : fixed f1852 64 24=11960567753087 :=
  step p1852k16 (by decide +kernel : part f1852 64 16 8=7908057056719)

private theorem p1852k32 : fixed f1852 64 32=20134510415820 :=
  step p1852k24 (by decide +kernel : part f1852 64 24 8=8173942662733)

private theorem p1852k40 : fixed f1852 64 40=25111917632731 :=
  step p1852k32 (by decide +kernel : part f1852 64 32 8=4977407216911)

private theorem p1852k48 : fixed f1852 64 48=26145245172386 :=
  step p1852k40 (by decide +kernel : part f1852 64 40 8=1033327539655)

private theorem p1852k56 : fixed f1852 64 56=26566120601483 :=
  step p1852k48 (by decide +kernel : part f1852 64 48 8=420875429097)

private theorem p1852k64 : fixed f1852 64 64=26582678344009 :=
  step p1852k56 (by decide +kernel : part f1852 64 56 8=16557742526)

theorem n1852 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8967/10000)) 64 64=26582678344009 := f1852_eq ▸ p1852k64

private def f1853 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (1551560844197) 20000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1853_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4439/5000)=f1853 := by decide +kernel

private theorem p1853k8 : fixed f1853 128 8=397328372362 :=
  step (rfl : fixed f1853 128 0=0) (by decide +kernel : part f1853 128 0 8=397328372362)

private theorem p1853k16 : fixed f1853 128 16=5742069049269 :=
  step p1853k8 (by decide +kernel : part f1853 128 8 8=5344740676907)

private theorem p1853k24 : fixed f1853 128 24=24613096699052 :=
  step p1853k16 (by decide +kernel : part f1853 128 16 8=18871027649783)

private theorem p1853k32 : fixed f1853 128 32=62357569154670 :=
  step p1853k24 (by decide +kernel : part f1853 128 24 8=37744472455618)

private theorem p1853k40 : fixed f1853 128 40=116920276944447 :=
  step p1853k32 (by decide +kernel : part f1853 128 32 8=54562707789777)

private theorem p1853k48 : fixed f1853 128 48=180840763485169 :=
  step p1853k40 (by decide +kernel : part f1853 128 40 8=63920486540722)

private theorem p1853k56 : fixed f1853 128 56=245859200706919 :=
  step p1853k48 (by decide +kernel : part f1853 128 48 8=65018437221750)

private theorem p1853k64 : fixed f1853 128 64=305988768463871 :=
  step p1853k56 (by decide +kernel : part f1853 128 56 8=60129567756952)

private theorem p1853k72 : fixed f1853 128 72=357920831753707 :=
  step p1853k64 (by decide +kernel : part f1853 128 64 8=51932063289836)

private theorem p1853k80 : fixed f1853 128 80=393320088078194 :=
  step p1853k72 (by decide +kernel : part f1853 128 72 8=35399256324487)

private theorem p1853k88 : fixed f1853 128 88=404395864488635 :=
  step p1853k80 (by decide +kernel : part f1853 128 80 8=11075776410441)

private theorem p1853k96 : fixed f1853 128 96=414645342281302 :=
  step p1853k88 (by decide +kernel : part f1853 128 88 8=10249477792667)

private theorem p1853k104 : fixed f1853 128 104=424998088667657 :=
  step p1853k96 (by decide +kernel : part f1853 128 96 8=10352746386355)

private theorem p1853k112 : fixed f1853 128 112=428879421848745 :=
  step p1853k104 (by decide +kernel : part f1853 128 104 8=3881333181088)

private theorem p1853k120 : fixed f1853 128 120=429769577598894 :=
  step p1853k112 (by decide +kernel : part f1853 128 112 8=890155750149)

private theorem p1853k128 : fixed f1853 128 128=429873323071350 :=
  step p1853k120 (by decide +kernel : part f1853 128 120 8=103745472456)

theorem n1853 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4439/5000)) 128 128=429873323071350 := f1853_eq ▸ p1853k128

end Borcea.HighDrift.Light.Remaining299
