import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2017 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (214221) 2048), (Rat.mk' (33237222543) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f2017_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1669/2000)=f2017 := by decide +kernel

private theorem p2017k8 : fixed f2017 128 8=395132522316 :=
  step (rfl : fixed f2017 128 0=0) (by decide +kernel : part f2017 128 0 8=395132522316)

private theorem p2017k16 : fixed f2017 128 16=5609155556844 :=
  step p2017k8 (by decide +kernel : part f2017 128 8 8=5214023034528)

private theorem p2017k24 : fixed f2017 128 24=23377641518951 :=
  step p2017k16 (by decide +kernel : part f2017 128 16 8=17768485962107)

private theorem p2017k32 : fixed f2017 128 32=57203954661113 :=
  step p2017k24 (by decide +kernel : part f2017 128 24 8=33826313142162)

private theorem p2017k40 : fixed f2017 128 40=103392170004532 :=
  step p2017k32 (by decide +kernel : part f2017 128 32 8=46188215343419)

private theorem p2017k48 : fixed f2017 128 48=154444209926006 :=
  step p2017k40 (by decide +kernel : part f2017 128 40 8=51052039921474)

private theorem p2017k56 : fixed f2017 128 56=203708040023192 :=
  step p2017k48 (by decide +kernel : part f2017 128 48 8=49263830097186)

private theorem p2017k64 : fixed f2017 128 64=247329887374454 :=
  step p2017k56 (by decide +kernel : part f2017 128 56 8=43621847351262)

private theorem p2017k72 : fixed f2017 128 72=282315393182991 :=
  step p2017k64 (by decide +kernel : part f2017 128 64 8=34985505808537)

private theorem p2017k80 : fixed f2017 128 80=294952625795671 :=
  step p2017k72 (by decide +kernel : part f2017 128 72 8=12637232612680)

private theorem p2017k88 : fixed f2017 128 88=297584316312708 :=
  step p2017k80 (by decide +kernel : part f2017 128 80 8=2631690517037)

private theorem p2017k96 : fixed f2017 128 96=300106997461821 :=
  step p2017k88 (by decide +kernel : part f2017 128 88 8=2522681149113)

private theorem p2017k104 : fixed f2017 128 104=303932633295804 :=
  step p2017k96 (by decide +kernel : part f2017 128 96 8=3825635833983)

theorem n2017 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1669/2000)) 128 104=303932633295804 := f2017_eq ▸ p2017k104

private def f2018 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (214221) 2048), (Rat.mk' (33237222543) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f2018_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1629/2000)=f2018 := by decide +kernel

private theorem p2018k8 : fixed f2018 64 8=342096740526 :=
  step (rfl : fixed f2018 64 0=0) (by decide +kernel : part f2018 64 0 8=342096740526)

private theorem p2018k16 : fixed f2018 64 16=3210154754763 :=
  step p2018k8 (by decide +kernel : part f2018 64 8 8=2868058014237)

private theorem p2018k24 : fixed f2018 64 24=8077073063875 :=
  step p2018k16 (by decide +kernel : part f2018 64 16 8=4866918309112)

private theorem p2018k32 : fixed f2018 64 32=12844320403872 :=
  step p2018k24 (by decide +kernel : part f2018 64 24 8=4767247339997)

private theorem p2018k40 : fixed f2018 64 40=15955607209746 :=
  step p2018k32 (by decide +kernel : part f2018 64 32 8=3111286805874)

private theorem p2018k48 : fixed f2018 64 48=16381839828379 :=
  step p2018k40 (by decide +kernel : part f2018 64 40 8=426232618633)

private theorem p2018k52 : fixed f2018 64 52=16844516370136 :=
  step p2018k48 (by decide +kernel : part f2018 64 48 4=462676541757)

theorem n2018 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1629/2000)) 64 52=16844516370136 := f2018_eq ▸ p2018k52

private def f2020 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (9150297) 102400), (Rat.mk' (33237222543) 200000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2020_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (7807/10000)=f2020 := by decide +kernel

private theorem p2020k8 : fixed f2020 16 8=40824773155 :=
  step (rfl : fixed f2020 16 0=0) (by decide +kernel : part f2020 16 0 8=40824773155)

private theorem p2020k13 : fixed f2020 16 13=58407867957 :=
  step p2020k8 (by decide +kernel : part f2020 16 8 5=17583094802)

theorem n2020 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (7807/10000)) 16 13=58407867957 := f2020_eq ▸ p2020k13

private def f2022 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (9150297) 102400), (Rat.mk' (232660557801) 1600000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2022_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7807/10000)=f2022 := by decide +kernel

private theorem p2022k8 : fixed f2022 64 8=339804404148 :=
  step (rfl : fixed f2022 64 0=0) (by decide +kernel : part f2022 64 0 8=339804404148)

private theorem p2022k16 : fixed f2022 64 16=3148259650980 :=
  step p2022k8 (by decide +kernel : part f2022 64 8 8=2808455246832)

private theorem p2022k24 : fixed f2022 64 24=8040969988164 :=
  step p2022k16 (by decide +kernel : part f2022 64 16 8=4892710337184)

private theorem p2022k32 : fixed f2022 64 32=14149868694537 :=
  step p2022k24 (by decide +kernel : part f2022 64 24 8=6108898706373)

private theorem p2022k40 : fixed f2022 64 40=20099691748280 :=
  step p2022k32 (by decide +kernel : part f2022 64 32 8=5949823053743)

private theorem p2022k48 : fixed f2022 64 48=21253238595733 :=
  step p2022k40 (by decide +kernel : part f2022 64 40 8=1153546847453)

private theorem p2022k52 : fixed f2022 64 52=22464063353569 :=
  step p2022k48 (by decide +kernel : part f2022 64 48 4=1210824757836)

theorem n2022 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7807/10000)) 64 52=22464063353569 := f2022_eq ▸ p2022k52

private def f2023 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (214221) 2048), (Rat.mk' (33237222543) 200000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2023_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (7807/10000)=f2023 := by decide +kernel

private theorem p2023k8 : fixed f2023 32 8=188962037432 :=
  step (rfl : fixed f2023 32 0=0) (by decide +kernel : part f2023 32 0 8=188962037432)

private theorem p2023k16 : fixed f2023 32 16=742951580156 :=
  step p2023k8 (by decide +kernel : part f2023 32 8 8=553989542724)

private theorem p2023k24 : fixed f2023 32 24=1058065081924 :=
  step p2023k16 (by decide +kernel : part f2023 32 16 8=315113501768)

private theorem p2023k26 : fixed f2023 32 26=1110613181571 :=
  step p2023k24 (by decide +kernel : part f2023 32 24 2=52548099647)

theorem n2023 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (7807/10000)) 32 26=1110613181571 := f2023_eq ▸ p2023k26

private def f2028 : Frame := ⟨(Rat.mk' (35899) 50000), (Rat.mk' (4259112660153) 40000000000), (Rat.mk' (63148171849) 400000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1460283) 2000000)⟩

private theorem f2028_eq : frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1641/2000)=f2028 := by decide +kernel

private theorem p2028k8 : fixed f2028 128 8=394901022744 :=
  step (rfl : fixed f2028 128 0=0) (by decide +kernel : part f2028 128 0 8=394901022744)

private theorem p2028k16 : fixed f2028 128 16=5595469410216 :=
  step p2028k8 (by decide +kernel : part f2028 128 8 8=5200568387472)

private theorem p2028k24 : fixed f2028 128 24=23259740018686 :=
  step p2028k16 (by decide +kernel : part f2028 128 16 8=17664270608470)

private theorem p2028k32 : fixed f2028 128 32=56765225223802 :=
  step p2028k24 (by decide +kernel : part f2028 128 24 8=33505485205116)

private theorem p2028k40 : fixed f2028 128 40=102406060682644 :=
  step p2028k32 (by decide +kernel : part f2028 128 32 8=45640835458842)

private theorem p2028k48 : fixed f2028 128 48=152894357492618 :=
  step p2028k40 (by decide +kernel : part f2028 128 40 8=50488296809974)

private theorem p2028k56 : fixed f2028 128 56=201905581561349 :=
  step p2028k48 (by decide +kernel : part f2028 128 48 8=49011224068731)

private theorem p2028k64 : fixed f2028 128 64=245847009070536 :=
  step p2028k56 (by decide +kernel : part f2028 128 56 8=43941427509187)

private theorem p2028k72 : fixed f2028 128 72=281053727016713 :=
  step p2028k64 (by decide +kernel : part f2028 128 64 8=35206717946177)

private theorem p2028k80 : fixed f2028 128 80=293272430519660 :=
  step p2028k72 (by decide +kernel : part f2028 128 72 8=12218703502947)

private theorem p2028k88 : fixed f2028 128 88=295854580806781 :=
  step p2028k80 (by decide +kernel : part f2028 128 80 8=2582150287121)

private theorem p2028k96 : fixed f2028 128 96=298423531787656 :=
  step p2028k88 (by decide +kernel : part f2028 128 88 8=2568950980875)

private theorem p2028k104 : fixed f2028 128 104=302578866944420 :=
  step p2028k96 (by decide +kernel : part f2028 128 96 8=4155335156764)

private theorem p2028k105 : fixed f2028 128 105=302929044068717 :=
  step p2028k104 (by decide +kernel : part f2028 128 104 1=350177124297)

theorem n2028 : fixed (frame ⟨⟨(68907/100000),(35899/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1641/2000)) 128 105=302929044068717 := f2028_eq ▸ p2028k105

private def f2029 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (1155998166297) 10000000000), (Rat.mk' (66732561) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (92803) 125000)⟩

private theorem f2029_eq : frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4031/5000)=f2029 := by decide +kernel

private theorem p2029k8 : fixed f2029 64 8=350700012611 :=
  step (rfl : fixed f2029 64 0=0) (by decide +kernel : part f2029 64 0 8=350700012611)

private theorem p2029k16 : fixed f2029 64 16=3501741143513 :=
  step p2029k8 (by decide +kernel : part f2029 64 8 8=3151041130902)

private theorem p2029k24 : fixed f2029 64 24=9276988867294 :=
  step p2029k16 (by decide +kernel : part f2029 64 16 8=5775247723781)

private theorem p2029k32 : fixed f2029 64 32=14836052436930 :=
  step p2029k24 (by decide +kernel : part f2029 64 24 8=5559063569636)

private theorem p2029k40 : fixed f2029 64 40=17498688824507 :=
  step p2029k32 (by decide +kernel : part f2029 64 32 8=2662636387577)

private theorem p2029k48 : fixed f2029 64 48=17769570002577 :=
  step p2029k40 (by decide +kernel : part f2029 64 40 8=270881178070)

private theorem p2029k53 : fixed f2029 64 53=18057847305206 :=
  step p2029k48 (by decide +kernel : part f2029 64 48 5=288277302629)

theorem n2029 : fixed (frame ⟨⟨(35899/50000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4031/5000)) 64 53=18057847305206 := f2029_eq ▸ p2029k53

private def f2030 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (99711667629) 800000000), (Rat.mk' (76265784) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (92803) 125000)⟩

private theorem f2030_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4031/5000)=f2030 := by decide +kernel

private theorem p2030k8 : fixed f2030 64 8=346282051498 :=
  step (rfl : fixed f2030 64 0=0) (by decide +kernel : part f2030 64 0 8=346282051498)

private theorem p2030k16 : fixed f2030 64 16=3334299777236 :=
  step p2030k8 (by decide +kernel : part f2030 64 8 8=2988017725738)

private theorem p2030k24 : fixed f2030 64 24=8444977253748 :=
  step p2030k16 (by decide +kernel : part f2030 64 16 8=5110677476512)

private theorem p2030k32 : fixed f2030 64 32=12958991053207 :=
  step p2030k24 (by decide +kernel : part f2030 64 24 8=4514013799459)

private theorem p2030k40 : fixed f2030 64 40=14914005032245 :=
  step p2030k32 (by decide +kernel : part f2030 64 32 8=1955013979038)

private theorem p2030k48 : fixed f2030 64 48=15066855463824 :=
  step p2030k40 (by decide +kernel : part f2030 64 40 8=152850431579)

private theorem p2030k53 : fixed f2030 64 53=15228796775330 :=
  step p2030k48 (by decide +kernel : part f2030 64 48 5=161941311506)

theorem n2030 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4031/5000)) 64 53=15228796775330 := f2030_eq ▸ p2030k53

private def f2031 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (4259112660153) 40000000000), (Rat.mk' (76265784) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f2031_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7851/10000)=f2031 := by decide +kernel

private theorem p2031k8 : fixed f2031 128 8=390801529598 :=
  step (rfl : fixed f2031 128 0=0) (by decide +kernel : part f2031 128 0 8=390801529598)

private theorem p2031k16 : fixed f2031 128 16=5358116873961 :=
  step p2031k8 (by decide +kernel : part f2031 128 8 8=4967315344363)

private theorem p2031k24 : fixed f2031 128 24=21222507428044 :=
  step p2031k16 (by decide +kernel : part f2031 128 16 8=15864390554083)

private theorem p2031k32 : fixed f2031 128 32=49076381084517 :=
  step p2031k24 (by decide +kernel : part f2031 128 24 8=27853873656473)

private theorem p2031k40 : fixed f2031 128 40=84282930844835 :=
  step p2031k32 (by decide +kernel : part f2031 128 32 8=35206549760318)

private theorem p2031k48 : fixed f2031 128 48=121351984192766 :=
  step p2031k40 (by decide +kernel : part f2031 128 40 8=37069053347931)

private theorem p2031k56 : fixed f2031 128 56=157376058053177 :=
  step p2031k48 (by decide +kernel : part f2031 128 48 8=36024073860411)

private theorem p2031k64 : fixed f2031 128 64=192166761023741 :=
  step p2031k56 (by decide +kernel : part f2031 128 56 8=34790702970564)

private theorem p2031k72 : fixed f2031 128 72=225252777233404 :=
  step p2031k64 (by decide +kernel : part f2031 128 64 8=33086016209663)

private theorem p2031k80 : fixed f2031 128 80=238134149289378 :=
  step p2031k72 (by decide +kernel : part f2031 128 72 8=12881372055974)

private theorem p2031k88 : fixed f2031 128 88=240995313345783 :=
  step p2031k80 (by decide +kernel : part f2031 128 80 8=2861164056405)

private theorem p2031k96 : fixed f2031 128 96=243968083502764 :=
  step p2031k88 (by decide +kernel : part f2031 128 88 8=2972770156981)

private theorem p2031k104 : fixed f2031 128 104=250376122228477 :=
  step p2031k96 (by decide +kernel : part f2031 128 96 8=6408038725713)

private theorem p2031k106 : fixed f2031 128 106=253587333235562 :=
  step p2031k104 (by decide +kernel : part f2031 128 104 2=3211211007085)

theorem n2031 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7851/10000)) 128 106=253587333235562 := f2031_eq ▸ p2031k106

private def f2032 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (4259112660153) 40000000000), (Rat.mk' (76265784) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2032_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7501/10000)=f2032 := by decide +kernel

private theorem p2032k8 : fixed f2032 64 8=327766838474 :=
  step (rfl : fixed f2032 64 0=0) (by decide +kernel : part f2032 64 0 8=327766838474)

private theorem p2032k16 : fixed f2032 64 16=2752145626931 :=
  step p2032k8 (by decide +kernel : part f2032 64 8 8=2424378788457)

private theorem p2032k24 : fixed f2032 64 24=6294771525509 :=
  step p2032k16 (by decide +kernel : part f2032 64 16 8=3542625898578)

private theorem p2032k32 : fixed f2032 64 32=10060654215091 :=
  step p2032k24 (by decide +kernel : part f2032 64 24 8=3765882689582)

private theorem p2032k40 : fixed f2032 64 40=13461783079767 :=
  step p2032k32 (by decide +kernel : part f2032 64 32 8=3401128864676)

private theorem p2032k48 : fixed f2032 64 48=13944748264564 :=
  step p2032k40 (by decide +kernel : part f2032 64 40 8=482965184797)

private theorem p2032k53 : fixed f2032 64 53=14768517674319 :=
  step p2032k48 (by decide +kernel : part f2032 64 48 5=823769409755)

theorem n2032 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7501/10000)) 64 53=14768517674319 := f2032_eq ▸ p2032k53

private def f2045 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (21350693) 204800), (Rat.mk' (33237222543) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f2045_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1669/2000)=f2045 := by decide +kernel

private theorem p2045k8 : fixed f2045 128 8=395182704291 :=
  step (rfl : fixed f2045 128 0=0) (by decide +kernel : part f2045 128 0 8=395182704291)

private theorem p2045k16 : fixed f2045 128 16=5612145363666 :=
  step p2045k8 (by decide +kernel : part f2045 128 8 8=5216962659375)

private theorem p2045k24 : fixed f2045 128 24=23405523042900 :=
  step p2045k16 (by decide +kernel : part f2045 128 16 8=17793377679234)

private theorem p2045k32 : fixed f2045 128 32=57319830006702 :=
  step p2045k24 (by decide +kernel : part f2045 128 24 8=33914306963802)

private theorem p2045k40 : fixed f2045 128 40=103698393050458 :=
  step p2045k32 (by decide +kernel : part f2045 128 32 8=46378563043756)

private theorem p2045k48 : fixed f2045 128 48=155050540421412 :=
  step p2045k40 (by decide +kernel : part f2045 128 40 8=51352147370954)

private theorem p2045k56 : fixed f2045 128 56=204697832730548 :=
  step p2045k48 (by decide +kernel : part f2045 128 48 8=49647292309136)

private theorem p2045k64 : fixed f2045 128 64=248745978655324 :=
  step p2045k56 (by decide +kernel : part f2045 128 56 8=44048145924776)

private theorem p2045k72 : fixed f2045 128 72=284147906005025 :=
  step p2045k64 (by decide +kernel : part f2045 128 64 8=35401927349701)

private theorem p2045k80 : fixed f2045 128 80=296990884560206 :=
  step p2045k72 (by decide +kernel : part f2045 128 72 8=12842978555181)

private theorem p2045k88 : fixed f2045 128 88=299683206420235 :=
  step p2045k80 (by decide +kernel : part f2045 128 80 8=2692321860029)

private theorem p2045k96 : fixed f2045 128 96=302268195850427 :=
  step p2045k88 (by decide +kernel : part f2045 128 88 8=2584989430192)

private theorem p2045k104 : fixed f2045 128 104=306187270215108 :=
  step p2045k96 (by decide +kernel : part f2045 128 96 8=3919074364681)

private theorem p2045k112 : fixed f2045 128 112=307569931238065 :=
  step p2045k104 (by decide +kernel : part f2045 128 104 8=1382661022957)

private theorem p2045k120 : fixed f2045 128 120=307769855463797 :=
  step p2045k112 (by decide +kernel : part f2045 128 112 8=199924225732)

private theorem p2045k128 : fixed f2045 128 128=307781042160625 :=
  step p2045k120 (by decide +kernel : part f2045 128 120 8=11186696828)

theorem n2045 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1669/2000)) 128 128=307781042160625 := f2045_eq ▸ p2045k128

private def f2046 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (499849) 4096), (Rat.mk' (4748174649) 25000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f2046_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1669/2000)=f2046 := by decide +kernel

private theorem p2046k8 : fixed f2046 64 8=347193603715 :=
  step (rfl : fixed f2046 64 0=0) (by decide +kernel : part f2046 64 0 8=347193603715)

private theorem p2046k16 : fixed f2046 64 16=3358075967609 :=
  step p2046k8 (by decide +kernel : part f2046 64 8 8=3010882363894)

private theorem p2046k24 : fixed f2046 64 24=8473214004770 :=
  step p2046k16 (by decide +kernel : part f2046 64 16 8=5115138037161)

private theorem p2046k32 : fixed f2046 64 32=12788713387668 :=
  step p2046k24 (by decide +kernel : part f2046 64 24 8=4315499382898)

private theorem p2046k40 : fixed f2046 64 40=14655346222367 :=
  step p2046k32 (by decide +kernel : part f2046 64 32 8=1866632834699)

private theorem p2046k48 : fixed f2046 64 48=14792329921794 :=
  step p2046k40 (by decide +kernel : part f2046 64 40 8=136983699427)

private theorem p2046k56 : fixed f2046 64 56=14926593044144 :=
  step p2046k48 (by decide +kernel : part f2046 64 48 8=134263122350)

private theorem p2046k64 : fixed f2046 64 64=14929841563877 :=
  step p2046k56 (by decide +kernel : part f2046 64 56 8=3248519733)

theorem n2046 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1669/2000)) 64 64=14929841563877 := f2046_eq ▸ p2046k64

private def f2047 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (21350693) 204800), (Rat.mk' (4748174649) 25000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f2047_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1629/2000)=f2047 := by decide +kernel

private theorem p2047k8 : fixed f2047 128 8=391125682099 :=
  step (rfl : fixed f2047 128 0=0) (by decide +kernel : part f2047 128 0 8=391125682099)

private theorem p2047k16 : fixed f2047 128 16=5376133253214 :=
  step p2047k8 (by decide +kernel : part f2047 128 8 8=4985007571115)

private theorem p2047k24 : fixed f2047 128 24=21359909132224 :=
  step p2047k16 (by decide +kernel : part f2047 128 16 8=15983775879010)

private theorem p2047k32 : fixed f2047 128 32=49501132039973 :=
  step p2047k24 (by decide +kernel : part f2047 128 24 8=28141222907749)

private theorem p2047k40 : fixed f2047 128 40=84994286576804 :=
  step p2047k32 (by decide +kernel : part f2047 128 32 8=35493154536831)

private theorem p2047k48 : fixed f2047 128 48=121934438298849 :=
  step p2047k40 (by decide +kernel : part f2047 128 40 8=36940151722045)

private theorem p2047k56 : fixed f2047 128 56=156940259286312 :=
  step p2047k48 (by decide +kernel : part f2047 128 48 8=35005820987463)

private theorem p2047k64 : fixed f2047 128 64=189386573594939 :=
  step p2047k56 (by decide +kernel : part f2047 128 56 8=32446314308627)

private theorem p2047k72 : fixed f2047 128 72=219548892626451 :=
  step p2047k64 (by decide +kernel : part f2047 128 64 8=30162319031512)

private theorem p2047k80 : fixed f2047 128 80=232391871181632 :=
  step p2047k72 (by decide +kernel : part f2047 128 72 8=12842978555181)

private theorem p2047k88 : fixed f2047 128 88=235084193041661 :=
  step p2047k80 (by decide +kernel : part f2047 128 80 8=2692321860029)

private theorem p2047k96 : fixed f2047 128 96=237669182471853 :=
  step p2047k88 (by decide +kernel : part f2047 128 88 8=2584989430192)

private theorem p2047k104 : fixed f2047 128 104=243176957407264 :=
  step p2047k96 (by decide +kernel : part f2047 128 96 8=5507774935411)

private theorem p2047k112 : fixed f2047 128 112=249660895984595 :=
  step p2047k104 (by decide +kernel : part f2047 128 104 8=6483938577331)

private theorem p2047k120 : fixed f2047 128 120=251127579857196 :=
  step p2047k112 (by decide +kernel : part f2047 128 112 8=1466683872601)

private theorem p2047k128 : fixed f2047 128 128=251254199398455 :=
  step p2047k120 (by decide +kernel : part f2047 128 120 8=126619541259)

theorem n2047 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1629/2000)) 128 128=251254199398455 := f2047_eq ▸ p2047k128

private def f2049 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (9937929540357) 80000000000), (Rat.mk' (87160896) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (92803) 125000)⟩

private theorem f2049_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (4031/5000)=f2049 := by decide +kernel

private theorem p2049k8 : fixed f2049 128 8=392406359952 :=
  step (rfl : fixed f2049 128 0=0) (by decide +kernel : part f2049 128 0 8=392406359952)

private theorem p2049k16 : fixed f2049 128 16=5447255235278 :=
  step p2049k8 (by decide +kernel : part f2049 128 8 8=5054848875326)

private theorem p2049k24 : fixed f2049 128 24=21930844839753 :=
  step p2049k16 (by decide +kernel : part f2049 128 16 8=16483589604475)

private theorem p2049k32 : fixed f2049 128 32=51449841727200 :=
  step p2049k24 (by decide +kernel : part f2049 128 24 8=29518996887447)

private theorem p2049k40 : fixed f2049 128 40=88956037761988 :=
  step p2049k32 (by decide +kernel : part f2049 128 32 8=37506196034788)

private theorem p2049k48 : fixed f2049 128 48=127418925950737 :=
  step p2049k40 (by decide +kernel : part f2049 128 40 8=38462888188749)

private theorem p2049k56 : fixed f2049 128 56=162037772177725 :=
  step p2049k48 (by decide +kernel : part f2049 128 48 8=34618846226988)

private theorem p2049k64 : fixed f2049 128 64=190957260179221 :=
  step p2049k56 (by decide +kernel : part f2049 128 56 8=28919488001496)

private theorem p2049k72 : fixed f2049 128 72=212088297949262 :=
  step p2049k64 (by decide +kernel : part f2049 128 64 8=21131037770041)

private theorem p2049k80 : fixed f2049 128 80=217845870942891 :=
  step p2049k72 (by decide +kernel : part f2049 128 72 8=5757572993629)

private theorem p2049k88 : fixed f2049 128 88=218768932387861 :=
  step p2049k80 (by decide +kernel : part f2049 128 80 8=923061444970)

private theorem p2049k96 : fixed f2049 128 96=219664196378877 :=
  step p2049k88 (by decide +kernel : part f2049 128 88 8=895263991016)

private theorem p2049k104 : fixed f2049 128 104=221249492789344 :=
  step p2049k96 (by decide +kernel : part f2049 128 96 8=1585296410467)

private theorem p2049k112 : fixed f2049 128 112=221809658288932 :=
  step p2049k104 (by decide +kernel : part f2049 128 104 8=560165499588)

private theorem p2049k120 : fixed f2049 128 120=221870980360634 :=
  step p2049k112 (by decide +kernel : part f2049 128 112 8=61322071702)

private theorem p2049k128 : fixed f2049 128 128=221872959468902 :=
  step p2049k120 (by decide +kernel : part f2049 128 120 8=1979108268)

theorem n2049 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (4031/5000)) 128 128=221872959468902 := f2049_eq ▸ p2049k128

private def f2050 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (9937929540357) 80000000000), (Rat.mk' (87160896) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (141022347) 156250000)⟩

private theorem f2050_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7851/10000)=f2050 := by decide +kernel

private theorem p2050k8 : fixed f2050 64 8=330768046591 :=
  step (rfl : fixed f2050 64 0=0) (by decide +kernel : part f2050 64 0 8=330768046591)

private theorem p2050k16 : fixed f2050 64 16=2838852750384 :=
  step p2050k8 (by decide +kernel : part f2050 64 8 8=2508084703793)

private theorem p2050k24 : fixed f2050 64 24=6510939864621 :=
  step p2050k16 (by decide +kernel : part f2050 64 16 8=3672087114237)

private theorem p2050k32 : fixed f2050 64 32=9701836294709 :=
  step p2050k24 (by decide +kernel : part f2050 64 24 8=3190896430088)

private theorem p2050k40 : fixed f2050 64 40=11498671477313 :=
  step p2050k32 (by decide +kernel : part f2050 64 32 8=1796835182604)

private theorem p2050k48 : fixed f2050 64 48=11655591276711 :=
  step p2050k40 (by decide +kernel : part f2050 64 40 8=156919799398)

private theorem p2050k56 : fixed f2050 64 56=12140516593575 :=
  step p2050k48 (by decide +kernel : part f2050 64 48 8=484925316864)

private theorem p2050k64 : fixed f2050 64 64=12202062489455 :=
  step p2050k56 (by decide +kernel : part f2050 64 56 8=61545895880)

theorem n2050 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7851/10000)) 64 64=12202062489455 := f2050_eq ▸ p2050k64

private def f2057 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (21350693) 204800), (Rat.mk' (14244523947) 80000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2057_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7807/10000)=f2057 := by decide +kernel

private theorem p2057k8 : fixed f2057 64 8=329111369113 :=
  step (rfl : fixed f2057 64 0=0) (by decide +kernel : part f2057 64 0 8=329111369113)

private theorem p2057k16 : fixed f2057 64 16=2794436575439 :=
  step p2057k8 (by decide +kernel : part f2057 64 8 8=2465325206326)

private theorem p2057k24 : fixed f2057 64 24=6467380916753 :=
  step p2057k16 (by decide +kernel : part f2057 64 16 8=3672944341314)

private theorem p2057k32 : fixed f2057 64 32=10429888182659 :=
  step p2057k24 (by decide +kernel : part f2057 64 24 8=3962507265906)

private theorem p2057k40 : fixed f2057 64 40=13893924238428 :=
  step p2057k32 (by decide +kernel : part f2057 64 32 8=3464036055769)

private theorem p2057k48 : fixed f2057 64 48=14329962622725 :=
  step p2057k40 (by decide +kernel : part f2057 64 40 8=436038384297)

private theorem p2057k54 : fixed f2057 64 54=15382630091397 :=
  step p2057k48 (by decide +kernel : part f2057 64 48 6=1052667468672)

theorem n2057 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7807/10000)) 64 54=15382630091397 := f2057_eq ▸ p2057k54

private def f2058 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (9150297) 81920), (Rat.mk' (4748174649) 25000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2058_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7807/10000)=f2058 := by decide +kernel

private theorem p2058k8 : fixed f2058 128 8=385501283688 :=
  step (rfl : fixed f2058 128 0=0) (by decide +kernel : part f2058 128 0 8=385501283688)

private theorem p2058k16 : fixed f2058 128 16=5061211221041 :=
  step p2058k8 (by decide +kernel : part f2058 128 8 8=4675709937353)

private theorem p2058k24 : fixed f2058 128 24=18797560146037 :=
  step p2058k16 (by decide +kernel : part f2058 128 16 8=13736348924996)

private theorem p2058k32 : fixed f2058 128 32=40392906689200 :=
  step p2058k24 (by decide +kernel : part f2058 128 24 8=21595346543163)

private theorem p2058k40 : fixed f2058 128 40=64651978591917 :=
  step p2058k32 (by decide +kernel : part f2058 128 32 8=24259071902717)

private theorem p2058k48 : fixed f2058 128 48=87875833118452 :=
  step p2058k40 (by decide +kernel : part f2058 128 40 8=23223854526535)

private theorem p2058k56 : fixed f2058 128 56=109919661138008 :=
  step p2058k48 (by decide +kernel : part f2058 128 48 8=22043828019556)

private theorem p2058k64 : fixed f2058 128 64=134141370284795 :=
  step p2058k56 (by decide +kernel : part f2058 128 56 8=24221709146787)

private theorem p2058k72 : fixed f2058 128 72=162272683651378 :=
  step p2058k64 (by decide +kernel : part f2058 128 64 8=28131313366583)

private theorem p2058k80 : fixed f2058 128 80=171375380417239 :=
  step p2058k72 (by decide +kernel : part f2058 128 72 8=9102696765861)

private theorem p2058k88 : fixed f2058 128 88=173031638429677 :=
  step p2058k80 (by decide +kernel : part f2058 128 80 8=1656258012438)

private theorem p2058k96 : fixed f2058 128 96=174566987542892 :=
  step p2058k88 (by decide +kernel : part f2058 128 88 8=1535349113215)

private theorem p2058k104 : fixed f2058 128 104=177936698915395 :=
  step p2058k96 (by decide +kernel : part f2058 128 96 8=3369711372503)

private theorem p2058k112 : fixed f2058 128 112=193300799345979 :=
  step p2058k104 (by decide +kernel : part f2058 128 104 8=15364100430584)

private theorem p2058k120 : fixed f2058 128 120=251328246883247 :=
  step p2058k112 (by decide +kernel : part f2058 128 112 8=58027447537268)

private theorem p2058k126 : fixed f2058 128 126=262631877332704 :=
  step p2058k120 (by decide +kernel : part f2058 128 120 6=11303630449457)

theorem n2058 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7807/10000)) 128 126=262631877332704 := f2058_eq ▸ p2058k126

private def f2059 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (9937929540357) 80000000000), (Rat.mk' (87160896) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2059_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7501/10000)=f2059 := by decide +kernel

private theorem p2059k8 : fixed f2059 128 8=382879855984 :=
  step (rfl : fixed f2059 128 0=0) (by decide +kernel : part f2059 128 0 8=382879855984)

private theorem p2059k16 : fixed f2059 128 16=4918498009964 :=
  step p2059k8 (by decide +kernel : part f2059 128 8 8=4535618153980)

private theorem p2059k24 : fixed f2059 128 24=17680685168192 :=
  step p2059k16 (by decide +kernel : part f2059 128 16 8=12762187158228)

private theorem p2059k32 : fixed f2059 128 32=36576581302103 :=
  step p2059k24 (by decide +kernel : part f2059 128 24 8=18895896133911)

private theorem p2059k40 : fixed f2059 128 40=56354910866397 :=
  step p2059k32 (by decide +kernel : part f2059 128 32 8=19778329564294)

private theorem p2059k48 : fixed f2059 128 48=73962720865957 :=
  step p2059k40 (by decide +kernel : part f2059 128 40 8=17607809999560)

private theorem p2059k56 : fixed f2059 128 56=89654206744144 :=
  step p2059k48 (by decide +kernel : part f2059 128 48 8=15691485878187)

private theorem p2059k64 : fixed f2059 128 64=106239356465139 :=
  step p2059k56 (by decide +kernel : part f2059 128 56 8=16585149720995)

private theorem p2059k72 : fixed f2059 128 72=125722490308996 :=
  step p2059k64 (by decide +kernel : part f2059 128 64 8=19483133843857)

private theorem p2059k80 : fixed f2059 128 80=131480063302625 :=
  step p2059k72 (by decide +kernel : part f2059 128 72 8=5757572993629)

private theorem p2059k88 : fixed f2059 128 88=132403124747595 :=
  step p2059k80 (by decide +kernel : part f2059 128 80 8=923061444970)

private theorem p2059k96 : fixed f2059 128 96=133298388738611 :=
  step p2059k88 (by decide +kernel : part f2059 128 88 8=895263991016)

private theorem p2059k104 : fixed f2059 128 104=135365183552603 :=
  step p2059k96 (by decide +kernel : part f2059 128 96 8=2066794813992)

private theorem p2059k112 : fixed f2059 128 112=145947165388015 :=
  step p2059k104 (by decide +kernel : part f2059 128 104 8=10581981835412)

private theorem p2059k120 : fixed f2059 128 120=201642683489311 :=
  step p2059k112 (by decide +kernel : part f2059 128 112 8=55695518101296)

private theorem p2059k127 : fixed f2059 128 127=212517375961835 :=
  step p2059k120 (by decide +kernel : part f2059 128 120 7=10874692472524)

theorem n2059 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (7501/10000)) 128 127=212517375961835 := f2059_eq ▸ p2059k127

private def f2079 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (106260557454162891) 976562500000000), (Rat.mk' (6475259961) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3067973) 4000000)⟩

private theorem f2079_eq : frame ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (486/625)=f2079 := by decide +kernel

private theorem p2079k8 : fixed f2079 128 8=394679691336 :=
  step (rfl : fixed f2079 128 0=0) (by decide +kernel : part f2079 128 0 8=394679691336)

private theorem p2079k16 : fixed f2079 128 16=5583081614074 :=
  step p2079k8 (by decide +kernel : part f2079 128 8 8=5188401922738)

private theorem p2079k24 : fixed f2079 128 24=23171033159924 :=
  step p2079k16 (by decide +kernel : part f2079 128 16 8=17587951545850)

private theorem p2079k32 : fixed f2079 128 32=56552275085559 :=
  step p2079k24 (by decide +kernel : part f2079 128 24 8=33381241925635)

private theorem p2079k40 : fixed f2079 128 40=102366194903155 :=
  step p2079k32 (by decide +kernel : part f2079 128 32 8=45813919817596)

private theorem p2079k48 : fixed f2079 128 48=154045788411454 :=
  step p2079k40 (by decide +kernel : part f2079 128 40 8=51679593508299)

private theorem p2079k56 : fixed f2079 128 56=206073971537610 :=
  step p2079k48 (by decide +kernel : part f2079 128 48 8=52028183126156)

private theorem p2079k64 : fixed f2079 128 64=255417730949337 :=
  step p2079k56 (by decide +kernel : part f2079 128 56 8=49343759411727)

private theorem p2079k72 : fixed f2079 128 72=295087108160725 :=
  step p2079k64 (by decide +kernel : part f2079 128 64 8=39669377211388)

private theorem p2079k80 : fixed f2079 128 80=307964748886972 :=
  step p2079k72 (by decide +kernel : part f2079 128 72 8=12877640726247)

private theorem p2079k88 : fixed f2079 128 88=311021481693625 :=
  step p2079k80 (by decide +kernel : part f2079 128 80 8=3056732806653)

private theorem p2079k96 : fixed f2079 128 96=314405383128820 :=
  step p2079k88 (by decide +kernel : part f2079 128 88 8=3383901435195)

private theorem p2079k104 : fixed f2079 128 104=320934002217151 :=
  step p2079k96 (by decide +kernel : part f2079 128 96 8=6528619088331)

private theorem p2079k108 : fixed f2079 128 108=323256064111111 :=
  step p2079k104 (by decide +kernel : part f2079 128 104 4=2322061893960)

theorem n2079 : fixed (frame ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (486/625)) 128 108=323256064111111 := f2079_eq ▸ p2079k108

private def f2082 : Frame := ⟨(Rat.mk' (77579) 100000), (Rat.mk' (966981527790291) 9765625000000), (Rat.mk' (42129508687) 320000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4587398307) 5000000000)⟩

private theorem f2082_eq : frame ⟨⟨(2334/3125),(77579/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1541/2000)=f2082 := by decide +kernel

private theorem p2082k8 : fixed f2082 64 8=346034564188 :=
  step (rfl : fixed f2082 64 0=0) (by decide +kernel : part f2082 64 0 8=346034564188)

private theorem p2082k16 : fixed f2082 64 16=3368666999517 :=
  step p2082k8 (by decide +kernel : part f2082 64 8 8=3022632435329)

private theorem p2082k24 : fixed f2082 64 24=8988799103944 :=
  step p2082k16 (by decide +kernel : part f2082 64 16 8=5620132104427)

private theorem p2082k32 : fixed f2082 64 32=15470111811626 :=
  step p2082k24 (by decide +kernel : part f2082 64 24 8=6481312707682)

private theorem p2082k40 : fixed f2082 64 40=20159937532834 :=
  step p2082k32 (by decide +kernel : part f2082 64 32 8=4689825721208)

private theorem p2082k48 : fixed f2082 64 48=21033084360795 :=
  step p2082k40 (by decide +kernel : part f2082 64 40 8=873146827961)

private theorem p2082k53 : fixed f2082 64 53=22501626223825 :=
  step p2082k48 (by decide +kernel : part f2082 64 48 5=1468541863030)

theorem n2082 : fixed (frame ⟨⟨(2334/3125),(77579/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1541/2000)) 64 53=22501626223825 := f2082_eq ▸ p2082k53

end Borcea.HighDrift.Light.Remaining299
