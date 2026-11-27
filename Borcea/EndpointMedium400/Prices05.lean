import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2168 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (76265784) 390625), (Rat.mk' (23805) 64), (Rat.mk' (1) 6), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2168_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)=f2168 := by decide +kernel

private theorem p2168k8 : fixed f2168 64 8=315493622646 :=
  step (rfl : fixed f2168 64 0=0) (by decide +kernel : part f2168 64 0 8=315493622646)

private theorem p2168k16 : fixed f2168 64 16=2405773077341 :=
  step p2168k8 (by decide +kernel : part f2168 64 8 8=2090279454695)

private theorem p2168k24 : fixed f2168 64 24=4975223932448 :=
  step p2168k16 (by decide +kernel : part f2168 64 16 8=2569450855107)

private theorem p2168k32 : fixed f2168 64 32=6974484791487 :=
  step p2168k24 (by decide +kernel : part f2168 64 24 8=1999260859039)

private theorem p2168k40 : fixed f2168 64 40=7278954630916 :=
  step p2168k32 (by decide +kernel : part f2168 64 32 8=304469839429)

private theorem p2168k48 : fixed f2168 64 48=7282918441671 :=
  step p2168k40 (by decide +kernel : part f2168 64 40 8=3963810755)

private theorem p2168k56 : fixed f2168 64 56=7319976421093 :=
  step p2168k48 (by decide +kernel : part f2168 64 48 8=37057979422)

private theorem p2168k64 : fixed f2168 64 64=7324712780001 :=
  step p2168k56 (by decide +kernel : part f2168 64 56 8=4736358908)

theorem n2168 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (909/1250)) 64 64=7324712780001 := f2168_eq ▸ p2168k64

private def f2171 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (76265784) 390625), (Rat.mk' (23805) 64), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2171_eq : frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1383/2000)=f2171 := by decide +kernel

private theorem p2171k8 : fixed f2171 32 8=102857957993 :=
  step (rfl : fixed f2171 32 0=0) (by decide +kernel : part f2171 32 0 8=102857957993)

private theorem p2171k16 : fixed f2171 32 16=182922138349 :=
  step p2171k8 (by decide +kernel : part f2171 32 8 8=80064180356)

private theorem p2171k24 : fixed f2171 32 24=200770268324 :=
  step p2171k16 (by decide +kernel : part f2171 32 16 8=17848129975)

private theorem p2171k32 : fixed f2171 32 32=430888395229 :=
  step p2171k24 (by decide +kernel : part f2171 32 24 8=230118126905)

theorem n2171 : fixed (frame ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1383/2000)) 32 32=430888395229 := f2171_eq ▸ p2171k32

private def f2195 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (229505190489) 1600000000), (Rat.mk' (9567382969) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2195_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6943/10000)=f2195 := by decide +kernel

private theorem p2195k8 : fixed f2195 128 8=389995987218 :=
  step (rfl : fixed f2195 128 0=0) (by decide +kernel : part f2195 128 0 8=389995987218)

private theorem p2195k16 : fixed f2195 128 16=5310461631819 :=
  step p2195k8 (by decide +kernel : part f2195 128 8 8=4920465644601)

private theorem p2195k24 : fixed f2195 128 24=20818405413018 :=
  step p2195k16 (by decide +kernel : part f2195 128 16 8=15507943781199)

private theorem p2195k32 : fixed f2195 128 32=47580372431427 :=
  step p2195k24 (by decide +kernel : part f2195 128 24 8=26761967018409)

private theorem p2195k40 : fixed f2195 128 40=80803087488894 :=
  step p2195k32 (by decide +kernel : part f2195 128 32 8=33222715057467)

private theorem p2195k48 : fixed f2195 128 48=115238191554052 :=
  step p2195k40 (by decide +kernel : part f2195 128 40 8=34435104065158)

private theorem p2195k56 : fixed f2195 128 56=148242735782911 :=
  step p2195k48 (by decide +kernel : part f2195 128 48 8=33004544228859)

private theorem p2195k64 : fixed f2195 128 64=179493978621290 :=
  step p2195k56 (by decide +kernel : part f2195 128 56 8=31251242838379)

private theorem p2195k72 : fixed f2195 128 72=198827665619361 :=
  step p2195k64 (by decide +kernel : part f2195 128 64 8=19333686998071)

private theorem p2195k80 : fixed f2195 128 80=202831965182835 :=
  step p2195k72 (by decide +kernel : part f2195 128 72 8=4004299563474)

private theorem p2195k88 : fixed f2195 128 88=203601449956847 :=
  step p2195k80 (by decide +kernel : part f2195 128 80 8=769484774012)

private theorem p2195k96 : fixed f2195 128 96=204551447596692 :=
  step p2195k88 (by decide +kernel : part f2195 128 88 8=949997639845)

private theorem p2195k100 : fixed f2195 128 100=205394659476512 :=
  step p2195k96 (by decide +kernel : part f2195 128 96 4=843211879820)

theorem n2195 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6943/10000)) 128 100=205394659476512 := f2195_eq ▸ p2195k100

private def f2196 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (215447290569) 1600000000), (Rat.mk' (9567382969) 40000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2196_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)=f2196 := by decide +kernel

private theorem p2196k8 : fixed f2196 64 8=326084383284 :=
  step (rfl : fixed f2196 64 0=0) (by decide +kernel : part f2196 64 0 8=326084383284)

private theorem p2196k16 : fixed f2196 64 16=2736649921549 :=
  step p2196k8 (by decide +kernel : part f2196 64 8 8=2410565538265)

private theorem p2196k24 : fixed f2196 64 24=6421992732361 :=
  step p2196k16 (by decide +kernel : part f2196 64 16 8=3685342810812)

private theorem p2196k32 : fixed f2196 64 32=10547180588876 :=
  step p2196k24 (by decide +kernel : part f2196 64 24 8=4125187856515)

private theorem p2196k40 : fixed f2196 64 40=12727655069171 :=
  step p2196k32 (by decide +kernel : part f2196 64 32 8=2180474480295)

private theorem p2196k48 : fixed f2196 64 48=12981339558227 :=
  step p2196k40 (by decide +kernel : part f2196 64 40 8=253684489056)

private theorem p2196k50 : fixed f2196 64 50=13107040332464 :=
  step p2196k48 (by decide +kernel : part f2196 64 48 2=125700774237)

theorem n2196 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6727/10000)) 64 50=13107040332464 := f2196_eq ▸ p2196k50

private def f2201 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (48418041681) 400000000), (Rat.mk' (9567382969) 40000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2201_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3189/5000)=f2201 := by decide +kernel

private theorem p2201k8 : fixed f2201 64 8=318581657230 :=
  step (rfl : fixed f2201 64 0=0) (by decide +kernel : part f2201 64 0 8=318581657230)

private theorem p2201k16 : fixed f2201 64 16=2478855734440 :=
  step p2201k8 (by decide +kernel : part f2201 64 8 8=2160274077210)

private theorem p2201k24 : fixed f2201 64 24=5233977545620 :=
  step p2201k16 (by decide +kernel : part f2201 64 16 8=2755121811180)

private theorem p2201k32 : fixed f2201 64 32=7846597556507 :=
  step p2201k24 (by decide +kernel : part f2201 64 24 8=2612620010887)

private theorem p2201k40 : fixed f2201 64 40=10488327595607 :=
  step p2201k32 (by decide +kernel : part f2201 64 32 8=2641730039100)

private theorem p2201k48 : fixed f2201 64 48=11036323898820 :=
  step p2201k40 (by decide +kernel : part f2201 64 40 8=547996303213)

private theorem p2201k50 : fixed f2201 64 50=11303862182034 :=
  step p2201k48 (by decide +kernel : part f2201 64 48 2=267538283214)

theorem n2201 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3189/5000)) 64 50=11303862182034 := f2201_eq ▸ p2201k50

private def f2233 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (17102357206512361) 100000000000000), (Rat.mk' (2682929209) 10000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1730549) 2000000)⟩

private theorem f2233_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1337/2000)=f2233 := by decide +kernel

private theorem p2233k8 : fixed f2233 64 8=326464400178 :=
  step (rfl : fixed f2233 64 0=0) (by decide +kernel : part f2233 64 0 8=326464400178)

private theorem p2233k16 : fixed f2233 64 16=2720098087682 :=
  step p2233k8 (by decide +kernel : part f2233 64 8 8=2393633687504)

private theorem p2233k24 : fixed f2233 64 24=6141623765349 :=
  step p2233k16 (by decide +kernel : part f2233 64 16 8=3421525677667)

private theorem p2233k32 : fixed f2233 64 32=9210577696302 :=
  step p2233k24 (by decide +kernel : part f2233 64 24 8=3068953930953)

private theorem p2233k40 : fixed f2233 64 40=10029334729894 :=
  step p2233k32 (by decide +kernel : part f2233 64 32 8=818757033592)

private theorem p2233k48 : fixed f2233 64 48=10074052537575 :=
  step p2233k40 (by decide +kernel : part f2233 64 40 8=44717807681)

private theorem p2233k51 : fixed f2233 64 51=10117435859647 :=
  step p2233k48 (by decide +kernel : part f2233 64 48 3=43383322072)

theorem n2233 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1337/2000)) 64 51=10117435859647 := f2233_eq ▸ p2233k51

private def f2234 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (27800407829418849) 156250000000000), (Rat.mk' (153125) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2234_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3219/5000)=f2234 := by decide +kernel

private theorem p2234k8 : fixed f2234 64 8=323761758128 :=
  step (rfl : fixed f2234 64 0=0) (by decide +kernel : part f2234 64 0 8=323761758128)

private theorem p2234k16 : fixed f2234 64 16=2649670471404 :=
  step p2234k8 (by decide +kernel : part f2234 64 8 8=2325908713276)

private theorem p2234k24 : fixed f2234 64 24=5937218684262 :=
  step p2234k16 (by decide +kernel : part f2234 64 16 8=3287548212858)

private theorem p2234k32 : fixed f2234 64 32=8998528621129 :=
  step p2234k24 (by decide +kernel : part f2234 64 24 8=3061309936867)

private theorem p2234k40 : fixed f2234 64 40=9732658368426 :=
  step p2234k32 (by decide +kernel : part f2234 64 32 8=734129747297)

private theorem p2234k48 : fixed f2234 64 48=9775062343460 :=
  step p2234k40 (by decide +kernel : part f2234 64 40 8=42403975034)

private theorem p2234k52 : fixed f2234 64 52=9841860480133 :=
  step p2234k48 (by decide +kernel : part f2234 64 48 4=66798136673)

theorem n2234 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3219/5000)) 64 52=9841860480133 := f2234_eq ▸ p2234k52

private def f2235 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (371457097596676809) 2500000000000000), (Rat.mk' (153125) 512), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2235_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)=f2235 := by decide +kernel

private theorem p2235k8 : fixed f2235 128 8=383738684057 :=
  step (rfl : fixed f2235 128 0=0) (by decide +kernel : part f2235 128 0 8=383738684057)

private theorem p2235k16 : fixed f2235 128 16=4967629839953 :=
  step p2235k8 (by decide +kernel : part f2235 128 8 8=4583891155896)

private theorem p2235k24 : fixed f2235 128 24=18129002164903 :=
  step p2235k16 (by decide +kernel : part f2235 128 16 8=13161372324950)

private theorem p2235k32 : fixed f2235 128 32=38437198170939 :=
  step p2235k24 (by decide +kernel : part f2235 128 24 8=20308196006036)

private theorem p2235k40 : fixed f2235 128 40=61375923007117 :=
  step p2235k32 (by decide +kernel : part f2235 128 32 8=22938724836178)

private theorem p2235k48 : fixed f2235 128 48=84640085843342 :=
  step p2235k40 (by decide +kernel : part f2235 128 40 8=23264162836225)

private theorem p2235k56 : fixed f2235 128 56=109180817200214 :=
  step p2235k48 (by decide +kernel : part f2235 128 48 8=24540731356872)

private theorem p2235k64 : fixed f2235 128 64=137861629521346 :=
  step p2235k56 (by decide +kernel : part f2235 128 56 8=28680812321132)

private theorem p2235k72 : fixed f2235 128 72=157491948021455 :=
  step p2235k64 (by decide +kernel : part f2235 128 64 8=19630318500109)

private theorem p2235k80 : fixed f2235 128 80=161611758820796 :=
  step p2235k72 (by decide +kernel : part f2235 128 72 8=4119810799341)

private theorem p2235k88 : fixed f2235 128 88=162571863485975 :=
  step p2235k80 (by decide +kernel : part f2235 128 80 8=960104665179)

private theorem p2235k96 : fixed f2235 128 96=163877458520589 :=
  step p2235k88 (by decide +kernel : part f2235 128 88 8=1305595034614)

private theorem p2235k103 : fixed f2235 128 103=166526748983020 :=
  step p2235k96 (by decide +kernel : part f2235 128 96 7=2649290462431)

theorem n2235 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6231/10000)) 128 103=166526748983020 := f2235_eq ▸ p2235k103

private def f2246 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (332702001900234121) 2500000000000000), (Rat.mk' (153125) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2246_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5897/10000)=f2246 := by decide +kernel

private theorem p2246k8 : fixed f2246 64 8=310947355200 :=
  step (rfl : fixed f2246 64 0=0) (by decide +kernel : part f2246 64 0 8=310947355200)

private theorem p2246k16 : fixed f2246 64 16=2270383556809 :=
  step p2246k8 (by decide +kernel : part f2246 64 8 8=1959436201609)

private theorem p2246k24 : fixed f2246 64 24=4493607915910 :=
  step p2246k16 (by decide +kernel : part f2246 64 16 8=2223224359101)

private theorem p2246k32 : fixed f2246 64 32=6392836154142 :=
  step p2246k24 (by decide +kernel : part f2246 64 24 8=1899228238232)

private theorem p2246k40 : fixed f2246 64 40=8365595593227 :=
  step p2246k32 (by decide +kernel : part f2246 64 32 8=1972759439085)

private theorem p2246k48 : fixed f2246 64 48=8833311756729 :=
  step p2246k40 (by decide +kernel : part f2246 64 40 8=467716163502)

private theorem p2246k51 : fixed f2246 64 51=9256045418205 :=
  step p2246k48 (by decide +kernel : part f2246 64 48 3=422733661476)

theorem n2246 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5897/10000)) 64 51=9256045418205 := f2246_eq ▸ p2246k51

private def f2269 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1752845689) 10240000), (Rat.mk' (10969499883) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1877973) 2000000)⟩

private theorem f2269_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5981/10000)=f2269 := by decide +kernel

private theorem p2269k8 : fixed f2269 128 8=386424213840 :=
  step (rfl : fixed f2269 128 0=0) (by decide +kernel : part f2269 128 0 8=386424213840)

private theorem p2269k16 : fixed f2269 128 16=5113708327551 :=
  step p2269k8 (by decide +kernel : part f2269 128 8 8=4727284113711)

private theorem p2269k24 : fixed f2269 128 24=19270042389730 :=
  step p2269k16 (by decide +kernel : part f2269 128 16 8=14156334062179)

private theorem p2269k32 : fixed f2269 128 32=42334607112674 :=
  step p2269k24 (by decide +kernel : part f2269 128 24 8=23064564722944)

private theorem p2269k40 : fixed f2269 128 40=69807927904455 :=
  step p2269k32 (by decide +kernel : part f2269 128 32 8=27473320791781)

private theorem p2269k48 : fixed f2269 128 48=98299740536169 :=
  step p2269k40 (by decide +kernel : part f2269 128 40 8=28491812631714)

private theorem p2269k56 : fixed f2269 128 56=127402721051082 :=
  step p2269k48 (by decide +kernel : part f2269 128 48 8=29102980514913)

private theorem p2269k64 : fixed f2269 128 64=157448688682805 :=
  step p2269k56 (by decide +kernel : part f2269 128 56 8=30045967631723)

private theorem p2269k72 : fixed f2269 128 72=169718701245482 :=
  step p2269k64 (by decide +kernel : part f2269 128 64 8=12270012562677)

private theorem p2269k80 : fixed f2269 128 80=171845863848431 :=
  step p2269k72 (by decide +kernel : part f2269 128 72 8=2127162602949)

private theorem p2269k88 : fixed f2269 128 88=172333710063584 :=
  step p2269k80 (by decide +kernel : part f2269 128 80 8=487846215153)

private theorem p2269k91 : fixed f2269 128 91=172546880437419 :=
  step p2269k88 (by decide +kernel : part f2269 128 88 3=213170373835)

theorem n2269 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5981/10000)) 128 91=172546880437419 := f2269_eq ▸ p2269k91

private def f2270 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (410103001) 2560000), (Rat.mk' (10969499883) 40000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2270_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2893/5000)=f2270 := by decide +kernel

private theorem p2270k8 : fixed f2270 64 8=312720320993 :=
  step (rfl : fixed f2270 64 0=0) (by decide +kernel : part f2270 64 0 8=312720320993)

private theorem p2270k16 : fixed f2270 64 16=2353413457249 :=
  step p2270k8 (by decide +kernel : part f2270 64 8 8=2040693136256)

private theorem p2270k24 : fixed f2270 64 24=5018859865586 :=
  step p2270k16 (by decide +kernel : part f2270 64 16 8=2665446408337)

private theorem p2270k32 : fixed f2270 64 32=8534169544795 :=
  step p2270k24 (by decide +kernel : part f2270 64 24 8=3515309679209)

private theorem p2270k40 : fixed f2270 64 40=9990177835850 :=
  step p2270k32 (by decide +kernel : part f2270 64 32 8=1456008291055)

private theorem p2270k46 : fixed f2270 64 46=10118235817928 :=
  step p2270k40 (by decide +kernel : part f2270 64 40 6=128057982078)

theorem n2270 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2893/5000)) 64 46=10118235817928 := f2270_eq ▸ p2270k46

private def f2275 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (1466660209) 10240000), (Rat.mk' (10969499883) 40000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2275_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5471/10000)=f2275 := by decide +kernel

private theorem p2275k8 : fixed f2275 32 8=147169943212 :=
  step (rfl : fixed f2275 32 0=0) (by decide +kernel : part f2275 32 0 8=147169943212)

private theorem p2275k16 : fixed f2275 32 16=403461767210 :=
  step p2275k8 (by decide +kernel : part f2275 32 8 8=256291823998)

private theorem p2275k23 : fixed f2275 32 23=580808570898 :=
  step p2275k16 (by decide +kernel : part f2275 32 16 7=177346803688)

theorem n2275 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5471/10000)) 32 23=580808570898 := f2275_eq ▸ p2275k23

private def f2309 : Frame := ⟨(Rat.mk' (126719) 100000), (Rat.mk' (1217354875515769) 6250000000000), (Rat.mk' (48173114883) 160000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3854223) 4000000)⟩

private theorem f2309_eq : frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (577/1000)=f2309 := by decide +kernel

private theorem p2309k8 : fixed f2309 64 8=317533818804 :=
  step (rfl : fixed f2309 64 0=0) (by decide +kernel : part f2309 64 0 8=317533818804)

private theorem p2309k16 : fixed f2309 64 16=2503393070655 :=
  step p2309k8 (by decide +kernel : part f2309 64 8 8=2185859251851)

private theorem p2309k24 : fixed f2309 64 24=5600518408910 :=
  step p2309k16 (by decide +kernel : part f2309 64 16 8=3097125338255)

private theorem p2309k32 : fixed f2309 64 32=8845521286296 :=
  step p2309k24 (by decide +kernel : part f2309 64 24 8=3245002877386)

private theorem p2309k40 : fixed f2309 64 40=9448533100513 :=
  step p2309k32 (by decide +kernel : part f2309 64 32 8=603011814217)

private theorem p2309k47 : fixed f2309 64 47=9486133193324 :=
  step p2309k40 (by decide +kernel : part f2309 64 40 7=37600092811)

theorem n2309 : fixed (frame ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (577/1000)) 64 47=9486133193324 := f2309_eq ▸ p2309k47

private def f2310 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (31159157533867489) 156250000000000), (Rat.mk' (42135) 128), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1581) 1600)⟩

private theorem f2310_eq : frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1393/2500)=f2310 := by decide +kernel

private theorem p2310k8 : fixed f2310 64 8=315924004854 :=
  step (rfl : fixed f2310 64 0=0) (by decide +kernel : part f2310 64 0 8=315924004854)

private theorem p2310k16 : fixed f2310 64 16=2470008715892 :=
  step p2310k8 (by decide +kernel : part f2310 64 8 8=2154084711038)

private theorem p2310k24 : fixed f2310 64 24=5552873634774 :=
  step p2310k16 (by decide +kernel : part f2310 64 16 8=3082864918882)

private theorem p2310k32 : fixed f2310 64 32=8908956778286 :=
  step p2310k24 (by decide +kernel : part f2310 64 24 8=3356083143512)

private theorem p2310k40 : fixed f2310 64 40=9492336992999 :=
  step p2310k32 (by decide +kernel : part f2310 64 32 8=583380214713)

private theorem p2310k48 : fixed f2310 64 48=9540646100719 :=
  step p2310k40 (by decide +kernel : part f2310 64 40 8=48309107720)

theorem n2310 : fixed (frame ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1393/2500)) 64 48=9540646100719 := f2310_eq ▸ p2310k48

private def f2311 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (1062290025169681) 6250000000000), (Rat.mk' (42135) 128), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2311_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (539/1000)=f2311 := by decide +kernel

private theorem p2311k8 : fixed f2311 64 8=307874068710 :=
  step (rfl : fixed f2311 64 0=0) (by decide +kernel : part f2311 64 0 8=307874068710)

private theorem p2311k16 : fixed f2311 64 16=2226318389072 :=
  step p2311k8 (by decide +kernel : part f2311 64 8 8=1918444320362)

private theorem p2311k24 : fixed f2311 64 24=4565511818389 :=
  step p2311k16 (by decide +kernel : part f2311 64 16 8=2339193429317)

private theorem p2311k32 : fixed f2311 64 32=7578093973914 :=
  step p2311k24 (by decide +kernel : part f2311 64 24 8=3012582155525)

private theorem p2311k40 : fixed f2311 64 40=8890577290816 :=
  step p2311k32 (by decide +kernel : part f2311 64 32 8=1312483316902)

private theorem p2311k47 : fixed f2311 64 47=9056205937011 :=
  step p2311k40 (by decide +kernel : part f2311 64 40 7=165628646195)

theorem n2311 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (539/1000)) 64 47=9056205937011 := f2311_eq ▸ p2311k47

private def f2316 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (23720479455498849) 156250000000000), (Rat.mk' (42135) 128), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2316_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)=f2316 := by decide +kernel

private theorem p2316k8 : fixed f2316 32 8=139468300838 :=
  step (rfl : fixed f2316 32 0=0) (by decide +kernel : part f2316 32 0 8=139468300838)

private theorem p2316k16 : fixed f2316 32 16=356620591950 :=
  step p2316k8 (by decide +kernel : part f2316 32 8 8=217152291112)

private theorem p2316k24 : fixed f2316 32 24=538622069748 :=
  step p2316k16 (by decide +kernel : part f2316 32 16 8=182001477798)

theorem n2316 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2547/5000)) 32 24=538622069748 := f2316_eq ▸ p2316k24

private def f2367 : Frame := ⟨(Rat.mk' (115157) 100000), (Rat.mk' (1885383241) 10240000), (Rat.mk' (13261134649) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3657669) 4000000)⟩

private theorem f2367_eq : frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6203/10000)=f2367 := by decide +kernel

private theorem p2367k8 : fixed f2367 64 8=321405952390 :=
  step (rfl : fixed f2367 64 0=0) (by decide +kernel : part f2367 64 0 8=321405952390)

private theorem p2367k16 : fixed f2367 64 16=2591487260720 :=
  step p2367k8 (by decide +kernel : part f2367 64 8 8=2270081308330)

private theorem p2367k24 : fixed f2367 64 24=5785382273368 :=
  step p2367k16 (by decide +kernel : part f2367 64 16 8=3193895012648)

private theorem p2367k32 : fixed f2367 64 32=8866426863518 :=
  step p2367k24 (by decide +kernel : part f2367 64 24 8=3081044590150)

private theorem p2367k40 : fixed f2367 64 40=9540740114100 :=
  step p2367k32 (by decide +kernel : part f2367 64 32 8=674313250582)

private theorem p2367k48 : fixed f2367 64 48=9583121867696 :=
  step p2367k40 (by decide +kernel : part f2367 64 40 8=42381753596)

private theorem p2367k52 : fixed f2367 64 52=9646543692275 :=
  step p2367k48 (by decide +kernel : part f2367 64 48 4=63421824579)

theorem n2367 : fixed (frame ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (6203/10000)) 64 52=9646543692275 := f2367_eq ▸ p2367k52

private def f2368 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (39783403947) 200000000), (Rat.mk' (3656499961) 10000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1877973) 2000000)⟩

private theorem f2368_eq : frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5981/10000)=f2368 := by decide +kernel

private theorem p2368k8 : fixed f2368 64 8=315367738796 :=
  step (rfl : fixed f2368 64 0=0) (by decide +kernel : part f2368 64 0 8=315367738796)

private theorem p2368k16 : fixed f2368 64 16=2431678073761 :=
  step p2368k8 (by decide +kernel : part f2368 64 8 8=2116310334965)

private theorem p2368k24 : fixed f2368 64 24=5245201900905 :=
  step p2368k16 (by decide +kernel : part f2368 64 16 8=2813523827144)

private theorem p2368k32 : fixed f2368 64 32=7926122628987 :=
  step p2368k24 (by decide +kernel : part f2368 64 24 8=2680920728082)

private theorem p2368k40 : fixed f2368 64 40=8415794555786 :=
  step p2368k32 (by decide +kernel : part f2368 64 32 8=489671926799)

private theorem p2368k48 : fixed f2368 64 48=8443216865226 :=
  step p2368k40 (by decide +kernel : part f2368 64 40 8=27422309440)

private theorem p2368k53 : fixed f2368 64 53=8505278392026 :=
  step p2368k48 (by decide +kernel : part f2368 64 48 5=62061526800)

theorem n2368 : fixed (frame ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (5981/10000)) 64 53=8505278392026 := f2368_eq ▸ p2368k53

private def f2369 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (91875) 512), (Rat.mk' (3656499961) 10000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2369_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2893/5000)=f2369 := by decide +kernel

private theorem p2369k8 : fixed f2369 64 8=302453901613 :=
  step (rfl : fixed f2369 64 0=0) (by decide +kernel : part f2369 64 0 8=302453901613)

private theorem p2369k16 : fixed f2369 64 16=2091657567879 :=
  step p2369k8 (by decide +kernel : part f2369 64 8 8=1789203666266)

private theorem p2369k24 : fixed f2369 64 24=4098184968484 :=
  step p2369k16 (by decide +kernel : part f2369 64 16 8=2006527400605)

private theorem p2369k32 : fixed f2369 64 32=6464278887863 :=
  step p2369k24 (by decide +kernel : part f2369 64 24 8=2366093919379)

private theorem p2369k40 : fixed f2369 64 40=7306902573634 :=
  step p2369k32 (by decide +kernel : part f2369 64 32 8=842623685771)

private theorem p2369k48 : fixed f2369 64 48=7380460412513 :=
  step p2369k40 (by decide +kernel : part f2369 64 40 8=73557838879)

private theorem p2369k53 : fixed f2369 64 53=7535137196231 :=
  step p2369k48 (by decide +kernel : part f2369 64 48 5=154676783718)

theorem n2369 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2893/5000)) 64 53=7535137196231 := f2369_eq ▸ p2369k53

private def f2371 : Frame := ⟨(Rat.mk' (53) 40), (Rat.mk' (10969499883) 50000000), (Rat.mk' (14045) 32), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1581) 1600)⟩

private theorem f2371_eq : frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1393/2500)=f2371 := by decide +kernel

private theorem p2371k8 : fixed f2371 128 8=379946729152 :=
  step (rfl : fixed f2371 128 0=0) (by decide +kernel : part f2371 128 0 8=379946729152)

private theorem p2371k16 : fixed f2371 128 16=4769616512856 :=
  step p2371k8 (by decide +kernel : part f2371 128 8 8=4389669783704)

private theorem p2371k24 : fixed f2371 128 24=16661258722991 :=
  step p2371k16 (by decide +kernel : part f2371 128 16 8=11891642210135)

private theorem p2371k32 : fixed f2371 128 32=33698297686591 :=
  step p2371k24 (by decide +kernel : part f2371 128 24 8=17037038963600)

private theorem p2371k40 : fixed f2371 128 40=51502090453302 :=
  step p2371k32 (by decide +kernel : part f2371 128 32 8=17803792766711)

private theorem p2371k48 : fixed f2371 128 48=68163400330757 :=
  step p2371k40 (by decide +kernel : part f2371 128 40 8=16661309877455)

private theorem p2371k56 : fixed f2371 128 56=84375425897799 :=
  step p2371k48 (by decide +kernel : part f2371 128 48 8=16212025567042)

private theorem p2371k64 : fixed f2371 128 64=99671226504521 :=
  step p2371k56 (by decide +kernel : part f2371 128 56 8=15295800606722)

private theorem p2371k72 : fixed f2371 128 72=103687732603406 :=
  step p2371k64 (by decide +kernel : part f2371 128 64 8=4016506098885)

private theorem p2371k80 : fixed f2371 128 80=104120183725516 :=
  step p2371k72 (by decide +kernel : part f2371 128 72 8=432451122110)

private theorem p2371k88 : fixed f2371 128 88=104197037640521 :=
  step p2371k80 (by decide +kernel : part f2371 128 80 8=76853915005)

private theorem p2371k96 : fixed f2371 128 96=104300972736563 :=
  step p2371k88 (by decide +kernel : part f2371 128 88 8=103935096042)

private theorem p2371k104 : fixed f2371 128 104=104550207007796 :=
  step p2371k96 (by decide +kernel : part f2371 128 96 8=249234271233)

private theorem p2371k108 : fixed f2371 128 108=104943955238279 :=
  step p2371k104 (by decide +kernel : part f2371 128 104 4=393748230483)

theorem n2371 : fixed (frame ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1393/2500)) 128 108=104943955238279 := f2371_eq ▸ p2371k108

end Borcea.HighDrift.Light.Medium400
