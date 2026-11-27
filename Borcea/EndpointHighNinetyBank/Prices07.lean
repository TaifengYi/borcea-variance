import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f214 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f214_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f214 := by decide +kernel

private theorem p214k8 : fixed f214 128 8=395090848236 :=
  step (rfl : fixed f214 128 0=0) (by decide +kernel : part f214 128 0 8=395090848236)

private theorem p214k16 : fixed f214 128 16=5610919739453 :=
  step p214k8 (by decide +kernel : part f214 128 8 8=5215828891217)

private theorem p214k24 : fixed f214 128 24=23444643801835 :=
  step p214k16 (by decide +kernel : part f214 128 16 8=17833724062382)

private theorem p214k32 : fixed f214 128 32=57762052322507 :=
  step p214k24 (by decide +kernel : part f214 128 24 8=34317408520672)

private theorem p214k40 : fixed f214 128 40=105811147064519 :=
  step p214k32 (by decide +kernel : part f214 128 32 8=48049094742012)

private theorem p214k48 : fixed f214 128 48=161628076987130 :=
  step p214k40 (by decide +kernel : part f214 128 40 8=55816929922611)

private theorem p214k56 : fixed f214 128 56=220677959545132 :=
  step p214k48 (by decide +kernel : part f214 128 48 8=59049882558002)

private theorem p214k64 : fixed f214 128 64=282428951468375 :=
  step p214k56 (by decide +kernel : part f214 128 56 8=61750991923243)

private theorem p214k72 : fixed f214 128 72=351675227376636 :=
  step p214k64 (by decide +kernel : part f214 128 64 8=69246275908261)

private theorem p214k80 : fixed f214 128 80=439664574009994 :=
  step p214k72 (by decide +kernel : part f214 128 72 8=87989346633358)

private theorem p214k88 : fixed f214 128 88=495510526964960 :=
  step p214k80 (by decide +kernel : part f214 128 80 8=55845952954966)

private theorem p214k96 : fixed f214 128 96=544732920460844 :=
  step p214k88 (by decide +kernel : part f214 128 88 8=49222393495884)

private theorem p214k104 : fixed f214 128 104=627422927508980 :=
  step p214k96 (by decide +kernel : part f214 128 96 8=82690007048136)

private theorem p214k107 : fixed f214 128 107=679320314765183 :=
  step p214k104 (by decide +kernel : part f214 128 104 3=51897387256203)

theorem n214 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 128 107=679320314765183 := f214_eq ▸ p214k107

private def f215 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f215_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f215 := by decide +kernel

private theorem p215k8 : fixed f215 64 8=351652848324 :=
  step (rfl : fixed f215 64 0=0) (by decide +kernel : part f215 64 0 8=351652848324)

private theorem p215k16 : fixed f215 64 16=3545324746914 :=
  step p215k8 (by decide +kernel : part f215 64 8 8=3193671898590)

private theorem p215k24 : fixed f215 64 24=9620179150039 :=
  step p215k16 (by decide +kernel : part f215 64 16 8=6074854403125)

private theorem p215k32 : fixed f215 64 32=16324916868209 :=
  step p215k24 (by decide +kernel : part f215 64 24 8=6704737718170)

private theorem p215k40 : fixed f215 64 40=24859548406550 :=
  step p215k32 (by decide +kernel : part f215 64 32 8=8534631538341)

private theorem p215k48 : fixed f215 64 48=30724382231186 :=
  step p215k40 (by decide +kernel : part f215 64 40 8=5864833824636)

private theorem p215k54 : fixed f215 64 54=39973936014093 :=
  step p215k48 (by decide +kernel : part f215 64 48 6=9249553782907)

theorem n215 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 54=39973936014093 := f215_eq ▸ p215k54

private def f219 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f219_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f219 := by decide +kernel

private theorem p219k8 : fixed f219 128 8=395164136123 :=
  step (rfl : fixed f219 128 0=0) (by decide +kernel : part f219 128 0 8=395164136123)

private theorem p219k16 : fixed f219 128 16=5615124670986 :=
  step p219k8 (by decide +kernel : part f219 128 8 8=5219960534863)

private theorem p219k24 : fixed f219 128 24=23483049083565 :=
  step p219k16 (by decide +kernel : part f219 128 16 8=17867924412579)

private theorem p219k32 : fixed f219 128 32=57922707808148 :=
  step p219k24 (by decide +kernel : part f219 128 24 8=34439658724583)

private theorem p219k40 : fixed f219 128 40=106244611659951 :=
  step p219k32 (by decide +kernel : part f219 128 32 8=48321903851803)

private theorem p219k48 : fixed f219 128 48=162519582168696 :=
  step p219k40 (by decide +kernel : part f219 128 40 8=56274970508745)

private theorem p219k56 : fixed f219 128 56=222222738160996 :=
  step p219k48 (by decide +kernel : part f219 128 48 8=59703155992300)

private theorem p219k64 : fixed f219 128 64=284847407336073 :=
  step p219k56 (by decide +kernel : part f219 128 56 8=62624669175077)

private theorem p219k72 : fixed f219 128 72=355295315258485 :=
  step p219k64 (by decide +kernel : part f219 128 64 8=70447907922412)

private theorem p219k80 : fixed f219 128 80=445813887894020 :=
  step p219k72 (by decide +kernel : part f219 128 72 8=90518572635535)

private theorem p219k88 : fixed f219 128 88=505864094257791 :=
  step p219k80 (by decide +kernel : part f219 128 80 8=60050206363771)

private theorem p219k96 : fixed f219 128 96=561265139095193 :=
  step p219k88 (by decide +kernel : part f219 128 88 8=55401044837402)

private theorem p219k104 : fixed f219 128 104=654301886702192 :=
  step p219k96 (by decide +kernel : part f219 128 96 8=93036747606999)

private theorem p219k109 : fixed f219 128 109=764849270270902 :=
  step p219k104 (by decide +kernel : part f219 128 104 5=110547383568710)

theorem n219 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 128 109=764849270270902 := f219_eq ▸ p219k109

private def f220 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (4220991) 80000), (Rat.mk' (100861) 1600), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f220_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f220 := by decide +kernel

private theorem p220k8 : fixed f220 64 8=351704362571 :=
  step (rfl : fixed f220 64 0=0) (by decide +kernel : part f220 64 0 8=351704362571)

private theorem p220k16 : fixed f220 64 16=3547092896288 :=
  step p220k8 (by decide +kernel : part f220 64 8 8=3195388533717)

private theorem p220k24 : fixed f220 64 24=9630101266369 :=
  step p220k16 (by decide +kernel : part f220 64 16 8=6083008370081)

private theorem p220k32 : fixed f220 64 32=16353380090356 :=
  step p220k24 (by decide +kernel : part f220 64 24 8=6723278823987)

private theorem p220k40 : fixed f220 64 40=24952542318456 :=
  step p220k32 (by decide +kernel : part f220 64 32 8=8599162228100)

private theorem p220k48 : fixed f220 64 48=31073744885794 :=
  step p220k40 (by decide +kernel : part f220 64 40 8=6121202567338)

private theorem p220k55 : fixed f220 64 55=44252490700816 :=
  step p220k48 (by decide +kernel : part f220 64 48 7=13178745815022)

theorem n220 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 55=44252490700816 := f220_eq ▸ p220k55

private def f221 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (2678741) 51200), (Rat.mk' (42229) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f221_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f221 := by decide +kernel

private theorem p221k8 : fixed f221 128 8=394092127433 :=
  step (rfl : fixed f221 128 0=0) (by decide +kernel : part f221 128 0 8=394092127433)

private theorem p221k16 : fixed f221 128 16=5550546058545 :=
  step p221k8 (by decide +kernel : part f221 128 8 8=5156453931112)

private theorem p221k24 : fixed f221 128 24=22892167577623 :=
  step p221k16 (by decide +kernel : part f221 128 16 8=17341621519078)

private theorem p221k32 : fixed f221 128 32=55489531321386 :=
  step p221k24 (by decide +kernel : part f221 128 24 8=32597363743763)

private theorem p221k40 : fixed f221 128 40=99844543517160 :=
  step p221k32 (by decide +kernel : part f221 128 32 8=44355012195774)

private theorem p221k48 : fixed f221 128 48=149785184155006 :=
  step p221k40 (by decide +kernel : part f221 128 40 8=49940640637846)

private theorem p221k56 : fixed f221 128 56=201018970899394 :=
  step p221k48 (by decide +kernel : part f221 128 48 8=51233786744388)

private theorem p221k64 : fixed f221 128 64=253203484499231 :=
  step p221k56 (by decide +kernel : part f221 128 56 8=52184513599837)

private theorem p221k72 : fixed f221 128 72=310722339245954 :=
  step p221k64 (by decide +kernel : part f221 128 64 8=57518854746723)

private theorem p221k80 : fixed f221 128 80=384295788160521 :=
  step p221k72 (by decide +kernel : part f221 128 72 8=73573448914567)

private theorem p221k88 : fixed f221 128 88=431749095968451 :=
  step p221k80 (by decide +kernel : part f221 128 80 8=47453307807930)

private theorem p221k96 : fixed f221 128 96=475053966771710 :=
  step p221k88 (by decide +kernel : part f221 128 88 8=43304870803259)

private theorem p221k104 : fixed f221 128 104=548989982973127 :=
  step p221k96 (by decide +kernel : part f221 128 96 8=73936016201417)

private theorem p221k110 : fixed f221 128 110=665924901679056 :=
  step p221k104 (by decide +kernel : part f221 128 104 6=116934918705929)

theorem n221 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 128 110=665924901679056 := f221_eq ▸ p221k110

private def f222 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (18186739) 320000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f222_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f222 := by decide +kernel

private theorem p222k8 : fixed f222 64 8=347567963888 :=
  step (rfl : fixed f222 64 0=0) (by decide +kernel : part f222 64 0 8=347567963888)

private theorem p222k16 : fixed f222 64 16=3388226792540 :=
  step p222k8 (by decide +kernel : part f222 64 8 8=3040658828652)

private theorem p222k24 : fixed f222 64 24=8823101749962 :=
  step p222k16 (by decide +kernel : part f222 64 16 8=5434874957422)

private theorem p222k32 : fixed f222 64 32=14418090151691 :=
  step p222k24 (by decide +kernel : part f222 64 24 8=5594988401729)

private theorem p222k40 : fixed f222 64 40=21291152824359 :=
  step p222k32 (by decide +kernel : part f222 64 32 8=6873062672668)

private theorem p222k48 : fixed f222 64 48=26001375059748 :=
  step p222k40 (by decide +kernel : part f222 64 40 8=4710222235389)

private theorem p222k55 : fixed f222 64 55=36507436042170 :=
  step p222k48 (by decide +kernel : part f222 64 48 7=10506060982422)

theorem n222 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 55=36507436042170 := f222_eq ▸ p222k55

private def f228 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f228_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ : Slab).box) 0=f228 := by decide +kernel

private theorem p228k8 : fixed f228 128 8=397170550126 :=
  step (rfl : fixed f228 128 0=0) (by decide +kernel : part f228 128 0 8=397170550126)

private theorem p228k16 : fixed f228 128 16=5732577281619 :=
  step p228k8 (by decide +kernel : part f228 128 8 8=5335406731493)

private theorem p228k24 : fixed f228 128 24=24502702763603 :=
  step p228k16 (by decide +kernel : part f228 128 16 8=18770125481984)

private theorem p228k32 : fixed f228 128 32=61767642396453 :=
  step p228k24 (by decide +kernel : part f228 128 24 8=37264939632850)

private theorem p228k40 : fixed f228 128 40=115020325564950 :=
  step p228k32 (by decide +kernel : part f228 128 32 8=53252683168497)

private theorem p228k48 : fixed f228 128 48=176418348517907 :=
  step p228k40 (by decide +kernel : part f228 128 40 8=61398022952957)

private theorem p228k56 : fixed f228 128 56=237878291548627 :=
  step p228k48 (by decide +kernel : part f228 128 48 8=61459943030720)

private theorem p228k64 : fixed f228 128 64=294649031238198 :=
  step p228k56 (by decide +kernel : part f228 128 56 8=56770739689571)

private theorem p228k72 : fixed f228 128 72=346089169894842 :=
  step p228k64 (by decide +kernel : part f228 128 64 8=51440138656644)

private theorem p228k80 : fixed f228 128 80=395097967237633 :=
  step p228k72 (by decide +kernel : part f228 128 72 8=49008797342791)

private theorem p228k88 : fixed f228 128 88=448551844214062 :=
  step p228k80 (by decide +kernel : part f228 128 80 8=53453876976429)

private theorem p228k96 : fixed f228 128 96=523025192739712 :=
  step p228k88 (by decide +kernel : part f228 128 88 8=74473348525650)

private theorem p228k104 : fixed f228 128 104=665503899271185 :=
  step p228k96 (by decide +kernel : part f228 128 96 8=142478706531473)

private theorem p228k107 : fixed f228 128 107=752558408182734 :=
  step p228k104 (by decide +kernel : part f228 128 104 3=87054508911549)

theorem n228 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ : Slab).box) 0) 128 107=752558408182734 := f228_eq ▸ p228k107

private def f233 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f233_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f233 := by decide +kernel

private theorem p233k8 : fixed f233 128 8=397191790791 :=
  step (rfl : fixed f233 128 0=0) (by decide +kernel : part f233 128 0 8=397191790791)

private theorem p233k16 : fixed f233 128 16=5739110997714 :=
  step p233k8 (by decide +kernel : part f233 128 8 8=5341919206923)

private theorem p233k24 : fixed f233 128 24=24644208103775 :=
  step p233k16 (by decide +kernel : part f233 128 16 8=18905097106061)

private theorem p233k32 : fixed f233 128 32=62848726027591 :=
  step p233k24 (by decide +kernel : part f233 128 24 8=38204517923816)

private theorem p233k40 : fixed f233 128 40=119644665906357 :=
  step p233k32 (by decide +kernel : part f233 128 32 8=56795939878766)

private theorem p233k48 : fixed f233 128 48=190126305295063 :=
  step p233k40 (by decide +kernel : part f233 128 40 8=70481639388706)

private theorem p233k56 : fixed f233 128 56=269767393175531 :=
  step p233k48 (by decide +kernel : part f233 128 48 8=79641087880468)

private theorem p233k64 : fixed f233 128 64=358026963672698 :=
  step p233k56 (by decide +kernel : part f233 128 56 8=88259570497167)

private theorem p233k72 : fixed f233 128 72=461138351956426 :=
  step p233k64 (by decide +kernel : part f233 128 64 8=103111388283728)

private theorem p233k80 : fixed f233 128 80=594213793904564 :=
  step p233k72 (by decide +kernel : part f233 128 72 8=133075441948138)

private theorem p233k88 : fixed f233 128 88=687255533466380 :=
  step p233k80 (by decide +kernel : part f233 128 80 8=93041739561816)

private theorem p233k96 : fixed f233 128 96=774341076498606 :=
  step p233k88 (by decide +kernel : part f233 128 88 8=87085543032226)

private theorem p233k104 : fixed f233 128 104=915975983933305 :=
  step p233k96 (by decide +kernel : part f233 128 96 8=141634907434699)

private theorem p233k107 : fixed f233 128 107=1000985686258718 :=
  step p233k104 (by decide +kernel : part f233 128 104 3=85009702325413)

theorem n233 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 128 107=1000985686258718 := f233_eq ▸ p233k107

private def f234 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (436449) 10000), (Rat.mk' (77841) 1600), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f234_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f234 := by decide +kernel

private theorem p234k8 : fixed f234 128 8=396641759841 :=
  step (rfl : fixed f234 128 0=0) (by decide +kernel : part f234 128 0 8=396641759841)

private theorem p234k16 : fixed f234 128 16=5705336341035 :=
  step p234k8 (by decide +kernel : part f234 128 8 8=5308694581194)

private theorem p234k24 : fixed f234 128 24=24324580878415 :=
  step p234k16 (by decide +kernel : part f234 128 16 8=18619244537380)

private theorem p234k32 : fixed f234 128 32=61473195494322 :=
  step p234k24 (by decide +kernel : part f234 128 24 8=37148614615907)

private theorem p234k40 : fixed f234 128 40=115841381692048 :=
  step p234k32 (by decide +kernel : part f234 128 32 8=54368186197726)

private theorem p234k48 : fixed f234 128 48=182156201517010 :=
  step p234k40 (by decide +kernel : part f234 128 40 8=66314819824962)

private theorem p234k56 : fixed f234 128 56=255808938473462 :=
  step p234k48 (by decide +kernel : part f234 128 48 8=73652736956452)

private theorem p234k64 : fixed f234 128 64=336200334567344 :=
  step p234k56 (by decide +kernel : part f234 128 56 8=80391396093882)

private theorem p234k72 : fixed f234 128 72=429111067593658 :=
  step p234k64 (by decide +kernel : part f234 128 64 8=92910733026314)

private theorem p234k80 : fixed f234 128 80=548453871338581 :=
  step p234k72 (by decide +kernel : part f234 128 72 8=119342803744923)

private theorem p234k88 : fixed f234 128 88=629575722117870 :=
  step p234k80 (by decide +kernel : part f234 128 80 8=81121850779289)

private theorem p234k96 : fixed f234 128 96=704120192945526 :=
  step p234k88 (by decide +kernel : part f234 128 88 8=74544470827656)

private theorem p234k104 : fixed f234 128 104=826381189305698 :=
  step p234k96 (by decide +kernel : part f234 128 96 8=122260996360172)

private theorem p234k107 : fixed f234 128 107=900636940749516 :=
  step p234k104 (by decide +kernel : part f234 128 104 3=74255751443818)

theorem n234 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 128 107=900636940749516 := f234_eq ▸ p234k107

private def f235 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f235_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f235 := by decide +kernel

private theorem p235k8 : fixed f235 128 8=396695404305 :=
  step (rfl : fixed f235 128 0=0) (by decide +kernel : part f235 128 0 8=396695404305)

private theorem p235k16 : fixed f235 128 16=5708615202082 :=
  step p235k8 (by decide +kernel : part f235 128 8 8=5311919797777)

private theorem p235k24 : fixed f235 128 24=24355324105243 :=
  step p235k16 (by decide +kernel : part f235 128 16 8=18646708903161)

private theorem p235k32 : fixed f235 128 32=61605128755223 :=
  step p235k24 (by decide +kernel : part f235 128 24 8=37249804649980)

private theorem p235k40 : fixed f235 128 40=116206075646195 :=
  step p235k32 (by decide +kernel : part f235 128 32 8=54600946890972)

private theorem p235k48 : fixed f235 128 48=182921415113357 :=
  step p235k40 (by decide +kernel : part f235 128 40 8=66715339467162)

private theorem p235k56 : fixed f235 128 56=257155008066661 :=
  step p235k48 (by decide +kernel : part f235 128 48 8=74233592953304)

private theorem p235k64 : fixed f235 128 64=338322270216932 :=
  step p235k56 (by decide +kernel : part f235 128 56 8=81167262150271)

private theorem p235k72 : fixed f235 128 72=432269782260939 :=
  step p235k64 (by decide +kernel : part f235 128 64 8=93947512044007)

private theorem p235k80 : fixed f235 128 80=553292069043841 :=
  step p235k72 (by decide +kernel : part f235 128 72 8=121022286782902)

private theorem p235k88 : fixed f235 128 88=636558833310061 :=
  step p235k80 (by decide +kernel : part f235 128 80 8=83266764266220)

private theorem p235k96 : fixed f235 128 96=713981113808767 :=
  step p235k88 (by decide +kernel : part f235 128 88 8=77422280498706)

private theorem p235k104 : fixed f235 128 104=840889995893634 :=
  step p235k96 (by decide +kernel : part f235 128 96 8=126908882084867)

private theorem p235k107 : fixed f235 128 107=917843251769212 :=
  step p235k104 (by decide +kernel : part f235 128 104 3=76953255875578)

theorem n235 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 128 107=917843251769212 := f235_eq ▸ p235k107

private def f236 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f236_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f236 := by decide +kernel

private theorem p236k8 : fixed f236 128 8=396144540233 :=
  step (rfl : fixed f236 128 0=0) (by decide +kernel : part f236 128 0 8=396144540233)

private theorem p236k16 : fixed f236 128 16=5674831243885 :=
  step p236k8 (by decide +kernel : part f236 128 8 8=5278686703652)

private theorem p236k24 : fixed f236 128 24=24038010829194 :=
  step p236k16 (by decide +kernel : part f236 128 16 8=18363179585309)

private theorem p236k32 : fixed f236 128 32=60252715957780 :=
  step p236k24 (by decide +kernel : part f236 128 24 8=36214705128586)

private theorem p236k40 : fixed f236 128 40=112506685017027 :=
  step p236k32 (by decide +kernel : part f236 128 32 8=52253969059247)

private theorem p236k48 : fixed f236 128 48=175255530111285 :=
  step p236k40 (by decide +kernel : part f236 128 40 8=62748845094258)

private theorem p236k56 : fixed f236 128 56=243875589778910 :=
  step p236k48 (by decide +kernel : part f236 128 48 8=68620059667625)

private theorem p236k64 : fixed f236 128 64=317765450880340 :=
  step p236k56 (by decide +kernel : part f236 128 56 8=73889861101430)

private theorem p236k72 : fixed f236 128 72=402365028589095 :=
  step p236k64 (by decide +kernel : part f236 128 64 8=84599577708755)

private theorem p236k80 : fixed f236 128 80=510834326492102 :=
  step p236k72 (by decide +kernel : part f236 128 72 8=108469297903007)

private theorem p236k88 : fixed f236 128 88=583412562885630 :=
  step p236k80 (by decide +kernel : part f236 128 80 8=72578236393528)

private theorem p236k96 : fixed f236 128 96=649678271103689 :=
  step p236k88 (by decide +kernel : part f236 128 88 8=66265708218059)

private theorem p236k104 : fixed f236 128 104=759217509575161 :=
  step p236k96 (by decide +kernel : part f236 128 96 8=109539238471472)

private theorem p236k107 : fixed f236 128 107=826429921793479 :=
  step p236k104 (by decide +kernel : part f236 128 104 3=67212412218318)

theorem n236 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 128 107=826429921793479 := f236_eq ▸ p236k107

private def f237 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (2178109) 40000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f237_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f237 := by decide +kernel

private theorem p237k8 : fixed f237 128 8=395388145541 :=
  step (rfl : fixed f237 128 0=0) (by decide +kernel : part f237 128 0 8=395388145541)

private theorem p237k16 : fixed f237 128 16=5627481046778 :=
  step p237k8 (by decide +kernel : part f237 128 8 8=5232092901237)

private theorem p237k24 : fixed f237 128 24=23575492711975 :=
  step p237k16 (by decide +kernel : part f237 128 16 8=17948011665197)

private theorem p237k32 : fixed f237 128 32=58177564952348 :=
  step p237k24 (by decide +kernel : part f237 128 24 8=34602072240373)

private theorem p237k40 : fixed f237 128 40=106467922436282 :=
  step p237k32 (by decide +kernel : part f237 128 32 8=48290357483934)

private theorem p237k48 : fixed f237 128 48=161817016067668 :=
  step p237k40 (by decide +kernel : part f237 128 40 8=55349093631386)

private theorem p237k56 : fixed f237 128 56=218639081484070 :=
  step p237k48 (by decide +kernel : part f237 128 48 8=56822065416402)

private theorem p237k64 : fixed f237 128 64=274903814221547 :=
  step p237k56 (by decide +kernel : part f237 128 56 8=56264732737477)

private theorem p237k72 : fixed f237 128 72=332646337674026 :=
  step p237k64 (by decide +kernel : part f237 128 64 8=57742523452479)

private theorem p237k80 : fixed f237 128 80=398830846779493 :=
  step p237k72 (by decide +kernel : part f237 128 72 8=66184509105467)

private theorem p237k88 : fixed f237 128 88=478607479551913 :=
  step p237k80 (by decide +kernel : part f237 128 80 8=79776632772420)

private theorem p237k96 : fixed f237 128 96=567825513962668 :=
  step p237k88 (by decide +kernel : part f237 128 88 8=89218034410755)

private theorem p237k104 : fixed f237 128 104=712952709374041 :=
  step p237k96 (by decide +kernel : part f237 128 96 8=145127195411373)

private theorem p237k107 : fixed f237 128 107=800007218285590 :=
  step p237k104 (by decide +kernel : part f237 128 104 3=87054508911549)

theorem n237 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 128 107=800007218285590 := f237_eq ▸ p237k107

private def f240 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f240_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f240 := by decide +kernel

private theorem p240k8 : fixed f240 128 8=396201265470 :=
  step (rfl : fixed f240 128 0=0) (by decide +kernel : part f240 128 0 8=396201265470)

private theorem p240k16 : fixed f240 128 16=5678169437411 :=
  step p240k8 (by decide +kernel : part f240 128 8 8=5281968171941)

private theorem p240k24 : fixed f240 128 24=24068971009296 :=
  step p240k16 (by decide +kernel : part f240 128 16 8=18390801571885)

private theorem p240k32 : fixed f240 128 32=60384600786061 :=
  step p240k24 (by decide +kernel : part f240 128 24 8=36315629776765)

private theorem p240k40 : fixed f240 128 40=112868904321507 :=
  step p240k32 (by decide +kernel : part f240 128 32 8=52484303535446)

private theorem p240k48 : fixed f240 128 48=176012549509547 :=
  step p240k40 (by decide +kernel : part f240 128 40 8=63143645188040)

private theorem p240k56 : fixed f240 128 56=245204493691246 :=
  step p240k48 (by decide +kernel : part f240 128 48 8=69191944181699)

private theorem p240k64 : fixed f240 128 64=319864248580084 :=
  step p240k56 (by decide +kernel : part f240 128 56 8=74659754888838)

private theorem p240k72 : fixed f240 128 72=405512877967319 :=
  step p240k64 (by decide +kernel : part f240 128 64 8=85648629387235)

private theorem p240k80 : fixed f240 128 80=515927646505934 :=
  step p240k72 (by decide +kernel : part f240 128 72 8=110414768538615)

private theorem p240k88 : fixed f240 128 88=591450642906928 :=
  step p240k80 (by decide +kernel : part f240 128 80 8=75522996400994)

private theorem p240k96 : fixed f240 128 96=661949822411613 :=
  step p240k88 (by decide +kernel : part f240 128 88 8=70499179504685)

private theorem p240k104 : fixed f240 128 104=778446072215100 :=
  step p240k96 (by decide +kernel : part f240 128 96 8=116496249803487)

private theorem p240k108 : fixed f240 128 108=879489061487092 :=
  step p240k104 (by decide +kernel : part f240 128 104 4=101042989271992)

theorem n240 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 128 108=879489061487092 := f240_eq ▸ p240k108

private def f241 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f241_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f241 := by decide +kernel

private theorem p241k8 : fixed f241 64 8=355599152142 :=
  step (rfl : fixed f241 64 0=0) (by decide +kernel : part f241 64 0 8=355599152142)

private theorem p241k16 : fixed f241 64 16=3702676048203 :=
  step p241k8 (by decide +kernel : part f241 64 8 8=3347076896061)

private theorem p241k24 : fixed f241 64 24=10460434439489 :=
  step p241k16 (by decide +kernel : part f241 64 16 8=6757758391286)

private theorem p241k32 : fixed f241 64 32=18438656993638 :=
  step p241k24 (by decide +kernel : part f241 64 24 8=7978222554149)

private theorem p241k40 : fixed f241 64 40=29030690168898 :=
  step p241k32 (by decide +kernel : part f241 64 32 8=10592033175260)

private theorem p241k48 : fixed f241 64 48=36855531682392 :=
  step p241k40 (by decide +kernel : part f241 64 40 8=7824841513494)

private theorem p241k54 : fixed f241 64 54=49021227679211 :=
  step p241k48 (by decide +kernel : part f241 64 48 6=12165695996819)

theorem n241 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 54=49021227679211 := f241_eq ▸ p241k54

private def f242 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (586669) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f242_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f242 := by decide +kernel

private theorem p242k8 : fixed f242 64 8=352669418103 :=
  step (rfl : fixed f242 64 0=0) (by decide +kernel : part f242 64 0 8=352669418103)

private theorem p242k16 : fixed f242 64 16=3570892567019 :=
  step p242k8 (by decide +kernel : part f242 64 8 8=3218223148916)

private theorem p242k24 : fixed f242 64 24=9627082680137 :=
  step p242k16 (by decide +kernel : part f242 64 16 8=6056190113118)

private theorem p242k32 : fixed f242 64 32=15866227286141 :=
  step p242k24 (by decide +kernel : part f242 64 24 8=6239144606004)

private theorem p242k40 : fixed f242 64 40=22442006983926 :=
  step p242k32 (by decide +kernel : part f242 64 32 8=6575779697785)

private theorem p242k48 : fixed f242 64 48=32004846825824 :=
  step p242k40 (by decide +kernel : part f242 64 40 8=9562839841898)

private theorem p242k54 : fixed f242 64 54=48011051465089 :=
  step p242k48 (by decide +kernel : part f242 64 48 6=16006204639265)

theorem n242 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 54=48011051465089 := f242_eq ▸ p242k54

private def f244 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f244_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f244 := by decide +kernel

private theorem p244k8 : fixed f244 128 8=395090848236 :=
  step (rfl : fixed f244 128 0=0) (by decide +kernel : part f244 128 0 8=395090848236)

private theorem p244k16 : fixed f244 128 16=5610919739453 :=
  step p244k8 (by decide +kernel : part f244 128 8 8=5215828891217)

private theorem p244k24 : fixed f244 128 24=23444643801835 :=
  step p244k16 (by decide +kernel : part f244 128 16 8=17833724062382)

private theorem p244k32 : fixed f244 128 32=57762052322507 :=
  step p244k24 (by decide +kernel : part f244 128 24 8=34317408520672)

private theorem p244k40 : fixed f244 128 40=105811147064519 :=
  step p244k32 (by decide +kernel : part f244 128 32 8=48049094742012)

private theorem p244k48 : fixed f244 128 48=161628076987130 :=
  step p244k40 (by decide +kernel : part f244 128 40 8=55816929922611)

private theorem p244k56 : fixed f244 128 56=220677959545132 :=
  step p244k48 (by decide +kernel : part f244 128 48 8=59049882558002)

private theorem p244k64 : fixed f244 128 64=282428951468375 :=
  step p244k56 (by decide +kernel : part f244 128 56 8=61750991923243)

private theorem p244k72 : fixed f244 128 72=351675227376636 :=
  step p244k64 (by decide +kernel : part f244 128 64 8=69246275908261)

private theorem p244k80 : fixed f244 128 80=439664574009994 :=
  step p244k72 (by decide +kernel : part f244 128 72 8=87989346633358)

private theorem p244k88 : fixed f244 128 88=495510526964960 :=
  step p244k80 (by decide +kernel : part f244 128 80 8=55845952954966)

private theorem p244k96 : fixed f244 128 96=544732920460844 :=
  step p244k88 (by decide +kernel : part f244 128 88 8=49222393495884)

private theorem p244k104 : fixed f244 128 104=627422927508980 :=
  step p244k96 (by decide +kernel : part f244 128 96 8=82690007048136)

private theorem p244k107 : fixed f244 128 107=679320314765183 :=
  step p244k104 (by decide +kernel : part f244 128 104 3=51897387256203)

theorem n244 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 128 107=679320314765183 := f244_eq ▸ p244k107

end Borcea.HighDrift.Light.Ninety299
