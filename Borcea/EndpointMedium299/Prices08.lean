import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1958 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (185901243425651) 2560000000000), (Rat.mk' (99711667629) 800000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1958_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7807/10000)=f1958 := by decide +kernel

private theorem p1958k8 : fixed f1958 128 8=391173774339 :=
  step (rfl : fixed f1958 128 0=0) (by decide +kernel : part f1958 128 0 8=391173774339)

private theorem p1958k16 : fixed f1958 128 16=5378442767134 :=
  step p1958k8 (by decide +kernel : part f1958 128 8 8=4987268992795)

private theorem p1958k24 : fixed f1958 128 24=21392452400261 :=
  step p1958k16 (by decide +kernel : part f1958 128 16 8=16014009633127)

private theorem p1958k32 : fixed f1958 128 32=49711546289510 :=
  step p1958k24 (by decide +kernel : part f1958 128 24 8=28319093889249)

private theorem p1958k40 : fixed f1958 128 40=85813033858420 :=
  step p1958k32 (by decide +kernel : part f1958 128 32 8=36101487568910)

private theorem p1958k48 : fixed f1958 128 48=124299481444676 :=
  step p1958k40 (by decide +kernel : part f1958 128 40 8=38486447586256)

private theorem p1958k56 : fixed f1958 128 56=162801330842173 :=
  step p1958k48 (by decide +kernel : part f1958 128 48 8=38501849397497)

private theorem p1958k64 : fixed f1958 128 64=203124742535269 :=
  step p1958k56 (by decide +kernel : part f1958 128 56 8=40323411693096)

private theorem p1958k72 : fixed f1958 128 72=252712079632724 :=
  step p1958k64 (by decide +kernel : part f1958 128 64 8=49587337097455)

private theorem p1958k80 : fixed f1958 128 80=305581676456587 :=
  step p1958k72 (by decide +kernel : part f1958 128 72 8=52869596823863)

private theorem p1958k88 : fixed f1958 128 88=327063162172582 :=
  step p1958k80 (by decide +kernel : part f1958 128 80 8=21481485715995)

private theorem p1958k96 : fixed f1958 128 96=350773088589953 :=
  step p1958k88 (by decide +kernel : part f1958 128 88 8=23709926417371)

private theorem p1958k104 : fixed f1958 128 104=395390129426138 :=
  step p1958k96 (by decide +kernel : part f1958 128 96 8=44617040836185)

theorem n1958 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7807/10000)) 128 104=395390129426138 := f1958_eq ▸ p1958k104

private def f1960 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (4532422866223) 51200000000), (Rat.mk' (14244523947) 100000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1960_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (7967/10000)=f1960 := by decide +kernel

private theorem p1960k8 : fixed f1960 64 8=340416164003 :=
  step (rfl : fixed f1960 64 0=0) (by decide +kernel : part f1960 64 0 8=340416164003)

private theorem p1960k16 : fixed f1960 64 16=3169579373797 :=
  step p1960k8 (by decide +kernel : part f1960 64 8 8=2829163209794)

private theorem p1960k24 : fixed f1960 64 24=8128085634195 :=
  step p1960k16 (by decide +kernel : part f1960 64 16 8=4958506260398)

private theorem p1960k32 : fixed f1960 64 32=13775330252054 :=
  step p1960k24 (by decide +kernel : part f1960 64 24 8=5647244617859)

private theorem p1960k40 : fixed f1960 64 40=19043068643700 :=
  step p1960k32 (by decide +kernel : part f1960 64 32 8=5267738391646)

private theorem p1960k48 : fixed f1960 64 48=20261340811097 :=
  step p1960k40 (by decide +kernel : part f1960 64 40 8=1218272167397)

private theorem p1960k52 : fixed f1960 64 52=21537710704714 :=
  step p1960k48 (by decide +kernel : part f1960 64 48 4=1276369893617)

theorem n1960 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (7967/10000)) 64 52=21537710704714 := f1960_eq ▸ p1960k52

private def f1961 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (4352203023343) 51200000000), (Rat.mk' (14244523947) 100000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1961_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (7807/10000)=f1961 := by decide +kernel

private theorem p1961k8 : fixed f1961 32 8=192953485374 :=
  step (rfl : fixed f1961 32 0=0) (by decide +kernel : part f1961 32 0 8=192953485374)

private theorem p1961k16 : fixed f1961 32 16=702900502527 :=
  step p1961k8 (by decide +kernel : part f1961 32 8 8=509947017153)

private theorem p1961k24 : fixed f1961 32 24=1177821089804 :=
  step p1961k16 (by decide +kernel : part f1961 32 16 8=474920587277)

private theorem p1961k26 : fixed f1961 32 26=1340370226035 :=
  step p1961k24 (by decide +kernel : part f1961 32 24 2=162549136231)

theorem n1961 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (7807/10000)) 32 26=1340370226035 := f1961_eq ▸ p1961k26

private def f1976 : Frame := ⟨(Rat.mk' (35899) 50000), (Rat.mk' (3823094519795156931) 40000000000000000), (Rat.mk' (27063502221) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1460283) 2000000)⟩

private theorem f1976_eq : frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1641/2000)=f1976 := by decide +kernel

private theorem p1976k8 : fixed f1976 128 8=396464089572 :=
  step (rfl : fixed f1976 128 0=0) (by decide +kernel : part f1976 128 0 8=396464089572)

private theorem p1976k16 : fixed f1976 128 16=5690458252035 :=
  step p1976k8 (by decide +kernel : part f1976 128 8 8=5293994162463)

private theorem p1976k24 : fixed f1976 128 24=24143842147640 :=
  step p1976k16 (by decide +kernel : part f1976 128 16 8=18453383895605)

private theorem p1976k32 : fixed f1976 128 32=60478136391477 :=
  step p1976k24 (by decide +kernel : part f1976 128 24 8=36334294243837)

private theorem p1976k40 : fixed f1976 128 40=112346491423037 :=
  step p1976k32 (by decide +kernel : part f1976 128 32 8=51868355031560)

private theorem p1976k48 : fixed f1976 128 48=172891833971079 :=
  step p1976k40 (by decide +kernel : part f1976 128 40 8=60545342548042)

private theorem p1976k56 : fixed f1976 128 56=235162640252910 :=
  step p1976k48 (by decide +kernel : part f1976 128 48 8=62270806281831)

private theorem p1976k64 : fixed f1976 128 64=294416539593380 :=
  step p1976k56 (by decide +kernel : part f1976 128 56 8=59253899340470)

private theorem p1976k72 : fixed f1976 128 72=345066531117121 :=
  step p1976k64 (by decide +kernel : part f1976 128 64 8=50649991523741)

private theorem p1976k80 : fixed f1976 128 80=365254934964867 :=
  step p1976k72 (by decide +kernel : part f1976 128 72 8=20188403847746)

private theorem p1976k88 : fixed f1976 128 88=370481612694216 :=
  step p1976k80 (by decide +kernel : part f1976 128 80 8=5226677729349)

private theorem p1976k96 : fixed f1976 128 96=375921335769063 :=
  step p1976k88 (by decide +kernel : part f1976 128 88 8=5439723074847)

private theorem p1976k104 : fixed f1976 128 104=384604559332011 :=
  step p1976k96 (by decide +kernel : part f1976 128 96 8=8683223562948)

private theorem p1976k105 : fixed f1976 128 105=385383208498493 :=
  step p1976k104 (by decide +kernel : part f1976 128 104 1=778649166482)

theorem n1976 : fixed (frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1641/2000)) 128 105=385383208498493 := f1976_eq ▸ p1976k105

private def f1978 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (64458843085442819) 625000000000000), (Rat.mk' (57199338) 390625), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (51745861) 78125000)⟩

private theorem f1978_eq : frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (409/500)=f1978 := by decide +kernel

private theorem p1978k8 : fixed f1978 64 8=356562791890 :=
  step (rfl : fixed f1978 64 0=0) (by decide +kernel : part f1978 64 0 8=356562791890)

private theorem p1978k16 : fixed f1978 64 16=3709243933351 :=
  step p1978k8 (by decide +kernel : part f1978 64 8 8=3352681141461)

private theorem p1978k24 : fixed f1978 64 24=10272585826809 :=
  step p1978k16 (by decide +kernel : part f1978 64 16 8=6563341893458)

private theorem p1978k32 : fixed f1978 64 32=16762872658439 :=
  step p1978k24 (by decide +kernel : part f1978 64 24 8=6490286831630)

private theorem p1978k40 : fixed f1978 64 40=20391228827210 :=
  step p1978k32 (by decide +kernel : part f1978 64 32 8=3628356168771)

private theorem p1978k48 : fixed f1978 64 48=20988345376016 :=
  step p1978k40 (by decide +kernel : part f1978 64 40 8=597116548806)

private theorem p1978k53 : fixed f1978 64 53=21361300011400 :=
  step p1978k48 (by decide +kernel : part f1978 64 48 5=372954635384)

theorem n1978 : fixed (frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (409/500)) 64 53=21361300011400 := f1978_eq ▸ p1978k53

private def f1979 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (6261256373410489139) 62500000000000000), (Rat.mk' (57199338) 390625), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (92803) 125000)⟩

private theorem f1979_eq : frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4031/5000)=f1979 := by decide +kernel

private theorem p1979k8 : fixed f1979 64 8=351376235257 :=
  step (rfl : fixed f1979 64 0=0) (by decide +kernel : part f1979 64 0 8=351376235257)

private theorem p1979k16 : fixed f1979 64 16=3525403694517 :=
  step p1979k8 (by decide +kernel : part f1979 64 8 8=3174027459260)

private theorem p1979k24 : fixed f1979 64 24=9493935889594 :=
  step p1979k16 (by decide +kernel : part f1979 64 16 8=5968532195077)

private theorem p1979k32 : fixed f1979 64 32=15536514929355 :=
  step p1979k24 (by decide +kernel : part f1979 64 24 8=6042579039761)

private theorem p1979k40 : fixed f1979 64 40=19415197481280 :=
  step p1979k32 (by decide +kernel : part f1979 64 32 8=3878682551925)

private theorem p1979k48 : fixed f1979 64 48=20135482560276 :=
  step p1979k40 (by decide +kernel : part f1979 64 40 8=720285078996)

private theorem p1979k53 : fixed f1979 64 53=20820465835399 :=
  step p1979k48 (by decide +kernel : part f1979 64 48 5=684983275123)

theorem n1979 : fixed (frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4031/5000)) 64 53=20820465835399 := f1979_eq ▸ p1979k53

private def f1980 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (540070332849527823) 5000000000000000), (Rat.mk' (65370672) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (92803) 125000)⟩

private theorem f1980_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4031/5000)=f1980 := by decide +kernel

private theorem p1980k8 : fixed f1980 128 8=394719914399 :=
  step (rfl : fixed f1980 128 0=0) (by decide +kernel : part f1980 128 0 8=394719914399)

private theorem p1980k16 : fixed f1980 128 16=5584794668894 :=
  step p1980k8 (by decide +kernel : part f1980 128 8 8=5190074754495)

private theorem p1980k24 : fixed f1980 128 24=23169968331191 :=
  step p1980k16 (by decide +kernel : part f1980 128 16 8=17585173662297)

private theorem p1980k32 : fixed f1980 128 32=56445221906285 :=
  step p1980k24 (by decide +kernel : part f1980 128 24 8=33275253575094)

private theorem p1980k40 : fixed f1980 128 40=101736941840521 :=
  step p1980k32 (by decide +kernel : part f1980 128 32 8=45291719934236)

private theorem p1980k48 : fixed f1980 128 48=151976319914947 :=
  step p1980k40 (by decide +kernel : part f1980 128 40 8=50239378074426)

private theorem p1980k56 : fixed f1980 128 56=201143597632862 :=
  step p1980k48 (by decide +kernel : part f1980 128 48 8=49167277717915)

private theorem p1980k64 : fixed f1980 128 64=245877505237566 :=
  step p1980k56 (by decide +kernel : part f1980 128 56 8=44733907604704)

private theorem p1980k72 : fixed f1980 128 72=281763221280156 :=
  step p1980k64 (by decide +kernel : part f1980 128 64 8=35885716042590)

private theorem p1980k80 : fixed f1980 128 80=293773578411535 :=
  step p1980k72 (by decide +kernel : part f1980 128 72 8=12010357131379)

private theorem p1980k88 : fixed f1980 128 88=296367272179400 :=
  step p1980k80 (by decide +kernel : part f1980 128 80 8=2593693767865)

private theorem p1980k96 : fixed f1980 128 96=299046546680361 :=
  step p1980k88 (by decide +kernel : part f1980 128 88 8=2679274500961)

private theorem p1980k104 : fixed f1980 128 104=303663125460549 :=
  step p1980k96 (by decide +kernel : part f1980 128 96 8=4616578780188)

private theorem p1980k106 : fixed f1980 128 106=304440791373980 :=
  step p1980k104 (by decide +kernel : part f1980 128 104 2=777665913431)

theorem n1980 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4031/5000)) 128 106=304440791373980 := f1980_eq ▸ p1980k106

private def f1983 : Frame := ⟨(Rat.mk' (35899) 50000), (Rat.mk' (22703911306759812051) 250000000000000000), (Rat.mk' (27063502221) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (2219028867) 2500000000)⟩

private theorem f1983_eq : frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3999/5000)=f1983 := by decide +kernel

private theorem p1983k8 : fixed f1983 128 8=393594886574 :=
  step (rfl : fixed f1983 128 0=0) (by decide +kernel : part f1983 128 0 8=393594886574)

private theorem p1983k16 : fixed f1983 128 16=5521396499314 :=
  step p1983k8 (by decide +kernel : part f1983 128 8 8=5127801612740)

private theorem p1983k24 : fixed f1983 128 24=22651865469210 :=
  step p1983k16 (by decide +kernel : part f1983 128 16 8=17130468969896)

private theorem p1983k32 : fixed f1983 128 32=54655538789243 :=
  step p1983k24 (by decide +kernel : part f1983 128 24 8=32003673320033)

private theorem p1983k40 : fixed f1983 128 40=98150862242122 :=
  step p1983k32 (by decide +kernel : part f1983 128 32 8=43495323452879)

private theorem p1983k48 : fixed f1983 128 48=147483718731513 :=
  step p1983k40 (by decide +kernel : part f1983 128 40 8=49332856489391)

private theorem p1983k56 : fixed f1983 128 56=198755474257875 :=
  step p1983k48 (by decide +kernel : part f1983 128 48 8=51271755526362)

private theorem p1983k64 : fixed f1983 128 64=250948942356710 :=
  step p1983k56 (by decide +kernel : part f1983 128 56 8=52193468098835)

private theorem p1983k72 : fixed f1983 128 72=303449125630429 :=
  step p1983k64 (by decide +kernel : part f1983 128 64 8=52500183273719)

private theorem p1983k80 : fixed f1983 128 80=328613470691717 :=
  step p1983k72 (by decide +kernel : part f1983 128 72 8=25164345061288)

private theorem p1983k88 : fixed f1983 128 88=335730633795846 :=
  step p1983k80 (by decide +kernel : part f1983 128 80 8=7117163104129)

private theorem p1983k96 : fixed f1983 128 96=343281263380125 :=
  step p1983k88 (by decide +kernel : part f1983 128 88 8=7550629584279)

private theorem p1983k104 : fixed f1983 128 104=358569115301889 :=
  step p1983k96 (by decide +kernel : part f1983 128 96 8=15287851921764)

private theorem p1983k105 : fixed f1983 128 105=361888492069926 :=
  step p1983k104 (by decide +kernel : part f1983 128 104 1=3319376768037)

theorem n1983 : fixed (frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3999/5000)) 128 105=361888492069926 := f1983_eq ▸ p1983k105

private def f1984 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (23751215776615303899) 250000000000000000), (Rat.mk' (57199338) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f1984_eq : frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7851/10000)=f1984 := by decide +kernel

private theorem p1984k8 : fixed f1984 128 8=392872484105 :=
  step (rfl : fixed f1984 128 0=0) (by decide +kernel : part f1984 128 0 8=392872484105)

private theorem p1984k16 : fixed f1984 128 16=5479037108706 :=
  step p1984k8 (by decide +kernel : part f1984 128 8 8=5086164624601)

private theorem p1984k24 : fixed f1984 128 24=22281680314795 :=
  step p1984k16 (by decide +kernel : part f1984 128 16 8=16802643206089)

private theorem p1984k32 : fixed f1984 128 32=53221346108796 :=
  step p1984k24 (by decide +kernel : part f1984 128 24 8=30939665794001)

private theorem p1984k40 : fixed f1984 128 40=94642216151482 :=
  step p1984k32 (by decide +kernel : part f1984 128 32 8=41420870042686)

private theorem p1984k48 : fixed f1984 128 48=141051667586233 :=
  step p1984k40 (by decide +kernel : part f1984 128 40 8=46409451434751)

private theorem p1984k56 : fixed f1984 128 56=188996919291890 :=
  step p1984k48 (by decide +kernel : part f1984 128 48 8=47945251705657)

private theorem p1984k64 : fixed f1984 128 64=237930045120979 :=
  step p1984k56 (by decide +kernel : part f1984 128 56 8=48933125829089)

private theorem p1984k72 : fixed f1984 128 72=286898664572256 :=
  step p1984k64 (by decide +kernel : part f1984 128 64 8=48968619451277)

private theorem p1984k80 : fixed f1984 128 80=308668486476222 :=
  step p1984k72 (by decide +kernel : part f1984 128 72 8=21769821903966)

private theorem p1984k88 : fixed f1984 128 88=314630794499595 :=
  step p1984k80 (by decide +kernel : part f1984 128 80 8=5962308023373)

private theorem p1984k96 : fixed f1984 128 96=321094206867267 :=
  step p1984k88 (by decide +kernel : part f1984 128 88 8=6463412367672)

private theorem p1984k104 : fixed f1984 128 104=334427880183704 :=
  step p1984k96 (by decide +kernel : part f1984 128 96 8=13333673316437)

private theorem p1984k106 : fixed f1984 128 106=340795528451725 :=
  step p1984k104 (by decide +kernel : part f1984 128 104 2=6367648268021)

theorem n1984 : fixed (frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7851/10000)) 128 106=340795528451725 := f1984_eq ▸ p1984k106

private def f1985 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (2048682603787165143) 20000000000000000), (Rat.mk' (65370672) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f1985_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7851/10000)=f1985 := by decide +kernel

private theorem p1985k8 : fixed f1985 128 8=391530444489 :=
  step (rfl : fixed f1985 128 0=0) (by decide +kernel : part f1985 128 0 8=391530444489)

private theorem p1985k16 : fixed f1985 128 16=5400394942512 :=
  step p1985k8 (by decide +kernel : part f1985 128 8 8=5008864498023)

private theorem p1985k24 : fixed f1985 128 24=21589076089489 :=
  step p1985k16 (by decide +kernel : part f1985 128 16 8=16188681146977)

private theorem p1985k32 : fixed f1985 128 32=50492874919791 :=
  step p1985k24 (by decide +kernel : part f1985 128 24 8=28903798830302)

private theorem p1985k40 : fixed f1985 128 40=87774035269226 :=
  step p1985k32 (by decide +kernel : part f1985 128 32 8=37281160349435)

private theorem p1985k48 : fixed f1985 128 48=127896774876697 :=
  step p1985k40 (by decide +kernel : part f1985 128 40 8=40122739607471)

private theorem p1985k56 : fixed f1985 128 56=167737924115587 :=
  step p1985k48 (by decide +kernel : part f1985 128 48 8=39841149238890)

private theorem p1985k64 : fixed f1985 128 64=206971691038776 :=
  step p1985k56 (by decide +kernel : part f1985 128 56 8=39233766923189)

private theorem p1985k72 : fixed f1985 128 72=244958319674974 :=
  step p1985k64 (by decide +kernel : part f1985 128 64 8=37986628636198)

private theorem p1985k80 : fixed f1985 128 80=260450693763487 :=
  step p1985k72 (by decide +kernel : part f1985 128 72 8=15492374088513)

private theorem p1985k88 : fixed f1985 128 88=264155963168739 :=
  step p1985k80 (by decide +kernel : part f1985 128 80 8=3705269405252)

private theorem p1985k96 : fixed f1985 128 96=268064478193397 :=
  step p1985k88 (by decide +kernel : part f1985 128 88 8=3908515024658)

private theorem p1985k104 : fixed f1985 128 104=276359917250793 :=
  step p1985k96 (by decide +kernel : part f1985 128 96 8=8295439057396)

private theorem p1985k106 : fixed f1985 128 106=280447164895662 :=
  step p1985k104 (by decide +kernel : part f1985 128 104 2=4087247644869)

theorem n1985 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7851/10000)) 128 106=280447164895662 := f1985_eq ▸ p1985k106

private def f1991 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (79879659360873735051) 1000000000000000000), (Rat.mk' (9533223) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1991_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (7501/10000)=f1991 := by decide +kernel

private theorem p1991k8 : fixed f1991 32 8=213388983887 :=
  step (rfl : fixed f1991 32 0=0) (by decide +kernel : part f1991 32 0 8=213388983887)

private theorem p1991k16 : fixed f1991 32 16=652417804336 :=
  step p1991k8 (by decide +kernel : part f1991 32 8 8=439028820449)

private theorem p1991k24 : fixed f1991 32 24=790403658278 :=
  step p1991k16 (by decide +kernel : part f1991 32 16 8=137985853942)

private theorem p1991k26 : fixed f1991 32 26=1043196906937 :=
  step p1991k24 (by decide +kernel : part f1991 32 24 2=252793248659)

theorem n1991 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (7501/10000)) 32 26=1043196906937 := f1991_eq ▸ p1991k26

private def f1993 : Frame := ⟨(Rat.mk' (35899) 50000), (Rat.mk' (83149817418972968859) 1000000000000000000), (Rat.mk' (9021167407) 80000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1993_eq : frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7653/10000)=f1993 := by decide +kernel

private theorem p1993k8 : fixed f1993 64 8=344497503047 :=
  step (rfl : fixed f1993 64 0=0) (by decide +kernel : part f1993 64 0 8=344497503047)

private theorem p1993k16 : fixed f1993 64 16=3315085792770 :=
  step p1993k8 (by decide +kernel : part f1993 64 8 8=2970588289723)

private theorem p1993k24 : fixed f1993 64 24=8851624750296 :=
  step p1993k16 (by decide +kernel : part f1993 64 16 8=5536538957526)

private theorem p1993k32 : fixed f1993 64 32=16221356423340 :=
  step p1993k24 (by decide +kernel : part f1993 64 24 8=7369731673044)

private theorem p1993k40 : fixed f1993 64 40=23914343525739 :=
  step p1993k32 (by decide +kernel : part f1993 64 32 8=7692987102399)

private theorem p1993k48 : fixed f1993 64 48=25835121982725 :=
  step p1993k40 (by decide +kernel : part f1993 64 40 8=1920778456986)

private theorem p1993k52 : fixed f1993 64 52=27858687525806 :=
  step p1993k48 (by decide +kernel : part f1993 64 48 4=2023565543081)

theorem n1993 : fixed (frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7653/10000)) 64 52=27858687525806 := f1993_eq ▸ p1993k52

private def f1994 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (21680745994232957099) 250000000000000000), (Rat.mk' (9533223) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1994_eq : frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7501/10000)=f1994 := by decide +kernel

private theorem p1994k8 : fixed f1994 64 8=341970241619 :=
  step (rfl : fixed f1994 64 0=0) (by decide +kernel : part f1994 64 0 8=341970241619)

private theorem p1994k16 : fixed f1994 64 16=3224001047245 :=
  step p1994k8 (by decide +kernel : part f1994 64 8 8=2882030805626)

private theorem p1994k24 : fixed f1994 64 24=8407000810551 :=
  step p1994k16 (by decide +kernel : part f1994 64 16 8=5182999763306)

private theorem p1994k32 : fixed f1994 64 32=15094683246476 :=
  step p1994k24 (by decide +kernel : part f1994 64 24 8=6687682435925)

private theorem p1994k40 : fixed f1994 64 40=22039701269755 :=
  step p1994k32 (by decide +kernel : part f1994 64 32 8=6945018023279)

private theorem p1994k48 : fixed f1994 64 48=23733997652396 :=
  step p1994k40 (by decide +kernel : part f1994 64 40 8=1694296382641)

private theorem p1994k53 : fixed f1994 64 53=26412133430197 :=
  step p1994k48 (by decide +kernel : part f1994 64 48 5=2678135777801)

theorem n1994 : fixed (frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7501/10000)) 64 53=26412133430197 := f1994_eq ▸ p1994k53

private def f1995 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (1870092359619117543) 20000000000000000), (Rat.mk' (10895112) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1995_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7501/10000)=f1995 := by decide +kernel

private theorem p1995k8 : fixed f1995 64 8=337016091628 :=
  step (rfl : fixed f1995 64 0=0) (by decide +kernel : part f1995 64 0 8=337016091628)

private theorem p1995k16 : fixed f1995 64 16=3052056762516 :=
  step p1995k8 (by decide +kernel : part f1995 64 8 8=2715040670888)

private theorem p1995k24 : fixed f1995 64 24=7598028485363 :=
  step p1995k16 (by decide +kernel : part f1995 64 16 8=4545971722847)

private theorem p1995k32 : fixed f1995 64 32=13088041404557 :=
  step p1995k24 (by decide +kernel : part f1995 64 24 8=5490012919194)

private theorem p1995k40 : fixed f1995 64 40=18513663825193 :=
  step p1995k32 (by decide +kernel : part f1995 64 32 8=5425622420636)

private theorem p1995k48 : fixed f1995 64 48=19614412409767 :=
  step p1995k40 (by decide +kernel : part f1995 64 40 8=1100748584574)

private theorem p1995k53 : fixed f1995 64 53=21400409839688 :=
  step p1995k48 (by decide +kernel : part f1995 64 48 5=1785997429921)

theorem n1995 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7501/10000)) 64 53=21400409839688 := f1995_eq ▸ p1995k53

private def f1997 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (1419704220051) 16000000000), (Rat.mk' (57199338) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1997_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7501/10000)=f1997 := by decide +kernel

private theorem p1997k8 : fixed f1997 128 8=390553586331 :=
  step (rfl : fixed f1997 128 0=0) (by decide +kernel : part f1997 128 0 8=390553586331)

private theorem p1997k16 : fixed f1997 128 16=5345019965015 :=
  step p1997k8 (by decide +kernel : part f1997 128 8 8=4954466378684)

private theorem p1997k24 : fixed f1997 128 24=21146512409339 :=
  step p1997k16 (by decide +kernel : part f1997 128 16 8=15801492444324)

private theorem p1997k32 : fixed f1997 128 32=49000877836230 :=
  step p1997k24 (by decide +kernel : part f1997 128 24 8=27854365426891)

private theorem p1997k40 : fixed f1997 128 40=84831018091088 :=
  step p1997k32 (by decide +kernel : part f1997 128 32 8=35830140254858)

private theorem p1997k48 : fixed f1997 128 48=124312080035622 :=
  step p1997k40 (by decide +kernel : part f1997 128 40 8=39481061944534)

private theorem p1997k56 : fixed f1997 128 56=166778730189045 :=
  step p1997k48 (by decide +kernel : part f1997 128 48 8=42466650153423)

private theorem p1997k64 : fixed f1997 128 64=217491084251505 :=
  step p1997k56 (by decide +kernel : part f1997 128 56 8=50712354062460)

private theorem p1997k72 : fixed f1997 128 72=281456926425756 :=
  step p1997k64 (by decide +kernel : part f1997 128 64 8=63965842174251)

private theorem p1997k80 : fixed f1997 128 80=310502683520776 :=
  step p1997k72 (by decide +kernel : part f1997 128 72 8=29045757095020)

private theorem p1997k88 : fixed f1997 128 88=319418836798694 :=
  step p1997k80 (by decide +kernel : part f1997 128 80 8=8916153277918)

private theorem p1997k96 : fixed f1997 128 96=329304543313843 :=
  step p1997k88 (by decide +kernel : part f1997 128 88 8=9885706515149)

private theorem p1997k104 : fixed f1997 128 104=349217064998096 :=
  step p1997k96 (by decide +kernel : part f1997 128 96 8=19912521684253)

private theorem p1997k106 : fixed f1997 128 106=358530880138351 :=
  step p1997k104 (by decide +kernel : part f1997 128 104 2=9313815140255)

theorem n1997 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7501/10000)) 128 106=358530880138351 := f1997_eq ▸ p1997k106

private def f1998 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (33237222543) 320000000), (Rat.mk' (65370672) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1998_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7501/10000)=f1998 := by decide +kernel

private theorem p1998k8 : fixed f1998 64 8=329603994465 :=
  step (rfl : fixed f1998 64 0=0) (by decide +kernel : part f1998 64 0 8=329603994465)

private theorem p1998k16 : fixed f1998 64 16=2809627887507 :=
  step p1998k8 (by decide +kernel : part f1998 64 8 8=2480023893042)

private theorem p1998k24 : fixed f1998 64 24=6534052712905 :=
  step p1998k16 (by decide +kernel : part f1998 64 16 8=3724424825398)

private theorem p1998k32 : fixed f1998 64 32=10596559034489 :=
  step p1998k24 (by decide +kernel : part f1998 64 24 8=4062506321584)

private theorem p1998k40 : fixed f1998 64 40=14330961006313 :=
  step p1998k32 (by decide +kernel : part f1998 64 32 8=3734401971824)

private theorem p1998k48 : fixed f1998 64 48=14900966645184 :=
  step p1998k40 (by decide +kernel : part f1998 64 40 8=570005638871)

private theorem p1998k53 : fixed f1998 64 53=15863470415753 :=
  step p1998k48 (by decide +kernel : part f1998 64 48 5=962503770569)

theorem n1998 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7501/10000)) 64 53=15863470415753 := f1998_eq ▸ p1998k53

private def f2012 : Frame := ⟨(Rat.mk' (2063) 3125), (Rat.mk' (9150297) 102400), (Rat.mk' (208542481) 1562500), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (12294263) 19531250)⟩

private theorem f2012_eq : frame ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8591/10000)=f2012 := by decide +kernel

private theorem p2012k8 : fixed f2012 128 8=397264977179 :=
  step (rfl : fixed f2012 128 0=0) (by decide +kernel : part f2012 128 0 8=397264977179)

private theorem p2012k16 : fixed f2012 128 16=5736538976686 :=
  step p2012k8 (by decide +kernel : part f2012 128 8 8=5339273999507)

private theorem p2012k24 : fixed f2012 128 24=24547426486789 :=
  step p2012k16 (by decide +kernel : part f2012 128 16 8=18810887510103)

private theorem p2012k32 : fixed f2012 128 32=61988046008137 :=
  step p2012k24 (by decide +kernel : part f2012 128 24 8=37440619521348)

private theorem p2012k40 : fixed f2012 128 40=115634719184884 :=
  step p2012k32 (by decide +kernel : part f2012 128 32 8=53646673176747)

private theorem p2012k48 : fixed f2012 128 48=177565409727830 :=
  step p2012k40 (by decide +kernel : part f2012 128 40 8=61930690542946)

private theorem p2012k56 : fixed f2012 128 56=239127980447146 :=
  step p2012k48 (by decide +kernel : part f2012 128 48 8=61562570719316)

private theorem p2012k64 : fixed f2012 128 64=294110129279705 :=
  step p2012k56 (by decide +kernel : part f2012 128 56 8=54982148832559)

private theorem p2012k72 : fixed f2012 128 72=339187659504381 :=
  step p2012k64 (by decide +kernel : part f2012 128 64 8=45077530224676)

private theorem p2012k80 : fixed f2012 128 80=363607234720136 :=
  step p2012k72 (by decide +kernel : part f2012 128 72 8=24419575215755)

private theorem p2012k88 : fixed f2012 128 88=370115754238217 :=
  step p2012k80 (by decide +kernel : part f2012 128 80 8=6508519518081)

private theorem p2012k96 : fixed f2012 128 96=376538623331391 :=
  step p2012k88 (by decide +kernel : part f2012 128 88 8=6422869093174)

private theorem p2012k103 : fixed f2012 128 103=381482670606012 :=
  step p2012k96 (by decide +kernel : part f2012 128 96 7=4944047274621)

theorem n2012 : fixed (frame ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8591/10000)) 128 103=381482670606012 := f2012_eq ▸ p2012k103

private def f2013 : Frame := ⟨(Rat.mk' (2063) 3125), (Rat.mk' (9150297) 102400), (Rat.mk' (208542481) 1562500), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (22049) 31250)⟩

private theorem f2013_eq : frame ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2121/2500)=f2013 := by decide +kernel

private theorem p2013k8 : fixed f2013 64 8=357023549273 :=
  step (rfl : fixed f2013 64 0=0) (by decide +kernel : part f2013 64 0 8=357023549273)

private theorem p2013k16 : fixed f2013 64 16=3736391216744 :=
  step p2013k8 (by decide +kernel : part f2013 64 8 8=3379367667471)

private theorem p2013k24 : fixed f2013 64 24=10484914963256 :=
  step p2013k16 (by decide +kernel : part f2013 64 16 8=6748523746512)

private theorem p2013k32 : fixed f2013 64 32=17511535616814 :=
  step p2013k24 (by decide +kernel : part f2013 64 24 8=7026620653558)

private theorem p2013k40 : fixed f2013 64 40=22259694305986 :=
  step p2013k32 (by decide +kernel : part f2013 64 32 8=4748158689172)

private theorem p2013k48 : fixed f2013 64 48=23292120745171 :=
  step p2013k40 (by decide +kernel : part f2013 64 40 8=1032426439185)

private theorem p2013k52 : fixed f2013 64 52=23951017773533 :=
  step p2013k48 (by decide +kernel : part f2013 64 48 4=658897028362)

theorem n2013 : fixed (frame ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2121/2500)) 64 52=23951017773533 := f2013_eq ▸ p2013k52

private def f2014 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (3817604193) 39062500), (Rat.mk' (232660557801) 1600000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f2014_eq : frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1669/2000)=f2014 := by decide +kernel

private theorem p2014k8 : fixed f2014 128 8=396117105049 :=
  step (rfl : fixed f2014 128 0=0) (by decide +kernel : part f2014 128 0 8=396117105049)

private theorem p2014k16 : fixed f2014 128 16=5668998110630 :=
  step p2014k8 (by decide +kernel : part f2014 128 8 8=5272881005581)

private theorem p2014k24 : fixed f2014 128 24=23934617005089 :=
  step p2014k16 (by decide +kernel : part f2014 128 16 8=18265618894459)

private theorem p2014k32 : fixed f2014 128 32=59539973530860 :=
  step p2014k24 (by decide +kernel : part f2014 128 24 8=35605356525771)

private theorem p2014k40 : fixed f2014 128 40=109629241997254 :=
  step p2014k32 (by decide +kernel : part f2014 128 32 8=50089268466394)

private theorem p2014k48 : fixed f2014 128 48=166932311001828 :=
  step p2014k40 (by decide +kernel : part f2014 128 40 8=57303069004574)

private theorem p2014k56 : fixed f2014 128 56=224331352040014 :=
  step p2014k48 (by decide +kernel : part f2014 128 48 8=57399041038186)

private theorem p2014k64 : fixed f2014 128 64=277169865027324 :=
  step p2014k56 (by decide +kernel : part f2014 128 56 8=52838512987310)

private theorem p2014k72 : fixed f2014 128 72=321346011495645 :=
  step p2014k64 (by decide +kernel : part f2014 128 64 8=44176146468321)

private theorem p2014k80 : fixed f2014 128 80=338727593679004 :=
  step p2014k72 (by decide +kernel : part f2014 128 72 8=17381582183359)

private theorem p2014k88 : fixed f2014 128 88=342851488537694 :=
  step p2014k80 (by decide +kernel : part f2014 128 80 8=4123894858690)

private theorem p2014k96 : fixed f2014 128 96=346931688343586 :=
  step p2014k88 (by decide +kernel : part f2014 128 88 8=4080199805892)

private theorem p2014k104 : fixed f2014 128 104=353087231381868 :=
  step p2014k96 (by decide +kernel : part f2014 128 96 8=6155543038282)

theorem n2014 : fixed (frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1669/2000)) 128 104=353087231381868 := f2014_eq ▸ p2014k104

private def f2015 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (9150297) 102400), (Rat.mk' (232660557801) 1600000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f2015_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1629/2000)=f2015 := by decide +kernel

private theorem p2015k8 : fixed f2015 128 8=393822476836 :=
  step (rfl : fixed f2015 128 0=0) (by decide +kernel : part f2015 128 0 8=393822476836)

private theorem p2015k16 : fixed f2015 128 16=5534572370078 :=
  step p2015k8 (by decide +kernel : part f2015 128 8 8=5140749893242)

private theorem p2015k24 : fixed f2015 128 24=22761977527780 :=
  step p2015k16 (by decide +kernel : part f2015 128 16 8=17227405157702)

private theorem p2015k32 : fixed f2015 128 32=55050211257194 :=
  step p2015k24 (by decide +kernel : part f2015 128 24 8=32288233729414)

private theorem p2015k40 : fixed f2015 128 40=98998377412602 :=
  step p2015k32 (by decide +kernel : part f2015 128 32 8=43948166155408)

private theorem p2015k48 : fixed f2015 128 48=148728394879295 :=
  step p2015k40 (by decide +kernel : part f2015 128 40 8=49730017466693)

private theorem p2015k56 : fixed f2015 128 56=199989544326160 :=
  step p2015k48 (by decide +kernel : part f2015 128 48 8=51261149446865)

private theorem p2015k64 : fixed f2015 128 64=251377065182349 :=
  step p2015k56 (by decide +kernel : part f2015 128 56 8=51387520856189)

private theorem p2015k72 : fixed f2015 128 72=302666330379419 :=
  step p2015k64 (by decide +kernel : part f2015 128 64 8=51289265197070)

private theorem p2015k80 : fixed f2015 128 80=328343401463408 :=
  step p2015k72 (by decide +kernel : part f2015 128 72 8=25677071083989)

private theorem p2015k88 : fixed f2015 128 88=335482371389097 :=
  step p2015k80 (by decide +kernel : part f2015 128 80 8=7138969925689)

private theorem p2015k96 : fixed f2015 128 96=342816033966309 :=
  step p2015k88 (by decide +kernel : part f2015 128 88 8=7333662577212)

private theorem p2015k104 : fixed f2015 128 104=357549156476791 :=
  step p2015k96 (by decide +kernel : part f2015 128 96 8=14733122510482)

theorem n2015 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1629/2000)) 128 104=357549156476791 := f2015_eq ▸ p2015k104

end Borcea.HighDrift.Light.Remaining299
