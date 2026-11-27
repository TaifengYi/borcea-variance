import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f153 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (77841) 1600), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f153_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f153 := by decide +kernel

private theorem p153k8 : fixed f153 128 8=395379358514 :=
  step (rfl : fixed f153 128 0=0) (by decide +kernel : part f153 128 0 8=395379358514)

private theorem p153k16 : fixed f153 128 16=5627016193985 :=
  step p153k8 (by decide +kernel : part f153 128 8 8=5231636835471)

private theorem p153k24 : fixed f153 128 24=23571293595039 :=
  step p153k16 (by decide +kernel : part f153 128 16 8=17944277401054)

private theorem p153k32 : fixed f153 128 32=58159864613022 :=
  step p153k24 (by decide +kernel : part f153 128 24 8=34588571017983)

private theorem p153k40 : fixed f153 128 40=106419427515538 :=
  step p153k32 (by decide +kernel : part f153 128 32 8=48259562902516)

private theorem p153k48 : fixed f153 128 48=161715598350142 :=
  step p153k40 (by decide +kernel : part f153 128 40 8=55296170834604)

private theorem p153k56 : fixed f153 128 56=218460780051064 :=
  step p153k48 (by decide +kernel : part f153 128 48 8=56745181700922)

private theorem p153k64 : fixed f153 128 64=274622093601504 :=
  step p153k56 (by decide +kernel : part f153 128 56 8=56161313550440)

private theorem p153k72 : fixed f153 128 72=332224639961312 :=
  step p153k64 (by decide +kernel : part f153 128 64 8=57602546359808)

private theorem p153k80 : fixed f153 128 80=398202130077589 :=
  step p153k72 (by decide +kernel : part f153 128 72 8=65977490116277)

private theorem p153k88 : fixed f153 128 88=477121368479246 :=
  step p153k80 (by decide +kernel : part f153 128 80 8=78919238401657)

private theorem p153k96 : fixed f153 128 96=564206911511472 :=
  step p153k88 (by decide +kernel : part f153 128 88 8=87085543032226)

private theorem p153k104 : fixed f153 128 104=705841818946171 :=
  step p153k96 (by decide +kernel : part f153 128 96 8=141634907434699)

private theorem p153k108 : fixed f153 128 108=825916690522849 :=
  step p153k104 (by decide +kernel : part f153 128 104 4=120074871576678)

theorem n153 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 108=825916690522849 := f153_eq ▸ p153k108

private def f154 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (505521) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f154_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f154 := by decide +kernel

private theorem p154k8 : fixed f154 128 8=394815870655 :=
  step (rfl : fixed f154 128 0=0) (by decide +kernel : part f154 128 0 8=394815870655)

private theorem p154k16 : fixed f154 128 16=5592827370888 :=
  step p154k8 (by decide +kernel : part f154 128 8 8=5198011500233)

private theorem p154k24 : fixed f154 128 24=23255714625371 :=
  step p154k16 (by decide +kernel : part f154 128 16 8=17662887254483)

private theorem p154k32 : fixed f154 128 32=56849016828456 :=
  step p154k24 (by decide +kernel : part f154 128 24 8=33593302203085)

private theorem p154k40 : fixed f154 128 40=102948305539790 :=
  step p154k32 (by decide +kernel : part f154 128 32 8=46099288711334)

private theorem p154k48 : fixed f154 128 48=154793558418838 :=
  step p154k40 (by decide +kernel : part f154 128 40 8=51845252879048)

private theorem p154k56 : fixed f154 128 56=206985072681752 :=
  step p154k48 (by decide +kernel : part f154 128 48 8=52191514262914)

private theorem p154k64 : fixed f154 128 64=257720672467876 :=
  step p154k56 (by decide +kernel : part f154 128 56 8=50735599786124)

private theorem p154k72 : fixed f154 128 72=309008489787987 :=
  step p154k64 (by decide +kernel : part f154 128 64 8=51287817320111)

private theorem p154k80 : fixed f154 128 80=367254817679743 :=
  step p154k72 (by decide +kernel : part f154 128 72 8=58246327891756)

private theorem p154k88 : fixed f154 128 88=437068158457040 :=
  step p154k80 (by decide +kernel : part f154 128 80 8=69813340777297)

private theorem p154k96 : fixed f154 128 96=514490438955746 :=
  step p154k88 (by decide +kernel : part f154 128 88 8=77422280498706)

private theorem p154k104 : fixed f154 128 104=641399321040613 :=
  step p154k96 (by decide +kernel : part f154 128 96 8=126908882084867)

private theorem p154k107 : fixed f154 128 107=718352576916191 :=
  step p154k104 (by decide +kernel : part f154 128 104 3=76953255875578)

theorem n154 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=718352576916191 := f154_eq ▸ p154k107

private def f155 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f155_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f155 := by decide +kernel

private theorem p155k8 : fixed f155 64 8=352452490465 :=
  step (rfl : fixed f155 64 0=0) (by decide +kernel : part f155 64 0 8=352452490465)

private theorem p155k16 : fixed f155 64 16=3562534587018 :=
  step p155k8 (by decide +kernel : part f155 64 8 8=3210082096553)

private theorem p155k24 : fixed f155 64 24=9582962597886 :=
  step p155k16 (by decide +kernel : part f155 64 16 8=6020428010868)

private theorem p155k32 : fixed f155 64 32=15757533745192 :=
  step p155k24 (by decide +kernel : part f155 64 24 8=6174571147306)

private theorem p155k40 : fixed f155 64 40=22234682024110 :=
  step p155k32 (by decide +kernel : part f155 64 32 8=6477148278918)

private theorem p155k48 : fixed f155 64 48=31354379365344 :=
  step p155k40 (by decide +kernel : part f155 64 40 8=9119697341234)

private theorem p155k54 : fixed f155 64 54=46452782821802 :=
  step p155k48 (by decide +kernel : part f155 64 48 6=15098403456458)

theorem n155 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=46452782821802 := f155_eq ▸ p155k54

private def f159 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f159_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0=f159 := by decide +kernel

private theorem p159k8 : fixed f159 64 8=359139301299 :=
  step (rfl : fixed f159 64 0=0) (by decide +kernel : part f159 64 0 8=359139301299)

private theorem p159k16 : fixed f159 64 16=3796177494984 :=
  step p159k8 (by decide +kernel : part f159 64 8 8=3437038193685)

private theorem p159k24 : fixed f159 64 24=10517503606817 :=
  step p159k16 (by decide +kernel : part f159 64 16 8=6721326111833)

private theorem p159k32 : fixed f159 64 32=17039957806780 :=
  step p159k24 (by decide +kernel : part f159 64 24 8=6522454199963)

private theorem p159k40 : fixed f159 64 40=22305516330669 :=
  step p159k32 (by decide +kernel : part f159 64 32 8=5265558523889)

private theorem p159k48 : fixed f159 64 48=29143867933228 :=
  step p159k40 (by decide +kernel : part f159 64 40 8=6838351602559)

private theorem p159k54 : fixed f159 64 54=44913972078217 :=
  step p159k48 (by decide +kernel : part f159 64 48 6=15770104144989)

theorem n159 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0) 64 54=44913972078217 := f159_eq ▸ p159k54

private def f162 : Frame := ⟨(Rat.mk' (161) 400), (Rat.mk' (57847829) 1280000), (Rat.mk' (2099601) 40000), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f162_eq : frame ((⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f162 := by decide +kernel

private theorem p162k8 : fixed f162 128 8=396192458751 :=
  step (rfl : fixed f162 128 0=0) (by decide +kernel : part f162 128 0 8=396192458751)

private theorem p162k16 : fixed f162 128 16=5677699742527 :=
  step p162k8 (by decide +kernel : part f162 128 8 8=5281507283776)

private theorem p162k24 : fixed f162 128 24=24064668928945 :=
  step p162k16 (by decide +kernel : part f162 128 16 8=18386969186418)

private theorem p162k32 : fixed f162 128 32=60366098907455 :=
  step p162k24 (by decide +kernel : part f162 128 24 8=36301429978510)

private theorem p162k40 : fixed f162 128 40=112816839088561 :=
  step p162k32 (by decide +kernel : part f162 128 32 8=52450740181106)

private theorem p162k48 : fixed f162 128 48=175899885585863 :=
  step p162k40 (by decide +kernel : part f162 128 40 8=63083046497302)

private theorem p162k56 : fixed f162 128 56=244997767078992 :=
  step p162k48 (by decide +kernel : part f162 128 48 8=69097881493129)

private theorem p162k64 : fixed f162 128 64=319519462279952 :=
  step p162k56 (by decide +kernel : part f162 128 56 8=74521695200960)

private theorem p162k72 : fixed f162 128 72=404958888601033 :=
  step p162k64 (by decide +kernel : part f162 128 64 8=85439426321081)

private theorem p162k80 : fixed f162 128 80=512348107361985 :=
  step p162k72 (by decide +kernel : part f162 128 72 8=107389218760952)

private theorem p162k88 : fixed f162 128 88=586747652708723 :=
  step p162k80 (by decide +kernel : part f162 128 80 8=74399545346738)

private theorem p162k96 : fixed f162 128 96=655482512010567 :=
  step p162k88 (by decide +kernel : part f162 128 88 8=68734859301844)

private theorem p162k104 : fixed f162 128 104=769048014786776 :=
  step p162k96 (by decide +kernel : part f162 128 96 8=113565502776209)

private theorem p162k108 : fixed f162 128 108=867625740294520 :=
  step p162k104 (by decide +kernel : part f162 128 104 4=98577725507744)

theorem n162 : fixed (frame ((⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 108=867625740294520 := f162_eq ▸ p162k108

private def f163 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (240261749) 5120000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f163_eq : frame ((⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f163 := by decide +kernel

private theorem p163k8 : fixed f163 128 8=395678901782 :=
  step (rfl : fixed f163 128 0=0) (by decide +kernel : part f163 128 0 8=395678901782)

private theorem p163k16 : fixed f163 128 16=5646369963332 :=
  step p163k8 (by decide +kernel : part f163 128 8 8=5250691061550)

private theorem p163k24 : fixed f163 128 24=23772469459239 :=
  step p163k16 (by decide +kernel : part f163 128 16 8=18126099495907)

private theorem p163k32 : fixed f163 128 32=59132416689081 :=
  step p163k24 (by decide +kernel : part f163 128 24 8=35359947229842)

private theorem p163k40 : fixed f163 128 40=109479403621935 :=
  step p163k32 (by decide +kernel : part f163 128 32 8=50346986932854)

private theorem p163k48 : fixed f163 128 48=169064238330461 :=
  step p163k40 (by decide +kernel : part f163 128 40 8=59584834708526)

private theorem p163k56 : fixed f163 128 56=233293376998007 :=
  step p163k48 (by decide +kernel : part f163 128 48 8=64229138667546)

private theorem p163k64 : fixed f163 128 64=301600986101909 :=
  step p163k56 (by decide +kernel : part f163 128 56 8=68307609103902)

private theorem p163k72 : fixed f163 128 72=379159821589250 :=
  step p163k64 (by decide +kernel : part f163 128 64 8=77558835487341)

private theorem p163k80 : fixed f163 128 80=477630091743047 :=
  step p163k72 (by decide +kernel : part f163 128 72 8=98470270153797)

private theorem p163k88 : fixed f163 128 88=544001602709562 :=
  step p163k80 (by decide +kernel : part f163 128 80 8=66371510966515)

private theorem p163k96 : fixed f163 128 96=604939506362828 :=
  step p163k88 (by decide +kernel : part f163 128 88 8=60937903653266)

private theorem p163k104 : fixed f163 128 104=706435134582770 :=
  step p163k96 (by decide +kernel : part f163 128 96 8=101495628219942)

private theorem p163k108 : fixed f163 128 108=795599437090272 :=
  step p163k104 (by decide +kernel : part f163 128 104 4=89164302507502)

theorem n163 : fixed (frame ((⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 108=795599437090272 := f163_eq ▸ p163k108

private def f164 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (3) 8), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f164_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f164 := by decide +kernel

private theorem p164k8 : fixed f164 128 8=395225192879 :=
  step (rfl : fixed f164 128 0=0) (by decide +kernel : part f164 128 0 8=395225192879)

private theorem p164k16 : fixed f164 128 16=5618025427892 :=
  step p164k8 (by decide +kernel : part f164 128 8 8=5222800235013)

private theorem p164k24 : fixed f164 128 24=23498192472700 :=
  step p164k16 (by decide +kernel : part f164 128 16 8=17880167044808)

private theorem p164k32 : fixed f164 128 32=57915773357494 :=
  step p164k24 (by decide +kernel : part f164 128 24 8=34417580884794)

private theorem p164k40 : fixed f164 128 40=105981658195310 :=
  step p164k32 (by decide +kernel : part f164 128 32 8=48065884837816)

private theorem p164k48 : fixed f164 128 48=161370135026576 :=
  step p164k40 (by decide +kernel : part f164 128 40 8=55388476831266)

private theorem p164k56 : fixed f164 128 56=218985982198036 :=
  step p164k48 (by decide +kernel : part f164 128 48 8=57615847171460)

private theorem p164k64 : fixed f164 128 64=277467485399455 :=
  step p164k56 (by decide +kernel : part f164 128 56 8=58481503201419)

private theorem p164k72 : fixed f164 128 72=339994429074173 :=
  step p164k64 (by decide +kernel : part f164 128 64 8=62526943674718)

private theorem p164k80 : fixed f164 128 80=416289557778583 :=
  step p164k72 (by decide +kernel : part f164 128 72 8=76295128704410)

private theorem p164k88 : fixed f164 128 88=490307700723380 :=
  step p164k80 (by decide +kernel : part f164 128 80 8=74018142944797)

private theorem p164k96 : fixed f164 128 96=560806880228065 :=
  step p164k88 (by decide +kernel : part f164 128 88 8=70499179504685)

private theorem p164k104 : fixed f164 128 104=677303130031552 :=
  step p164k96 (by decide +kernel : part f164 128 96 8=116496249803487)

private theorem p164k108 : fixed f164 128 108=778346119303544 :=
  step p164k104 (by decide +kernel : part f164 128 104 4=101042989271992)

theorem n164 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 108=778346119303544 := f164_eq ▸ p164k108

private def f165 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f165_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f165 := by decide +kernel

private theorem p165k8 : fixed f165 64 8=355599152142 :=
  step (rfl : fixed f165 64 0=0) (by decide +kernel : part f165 64 0 8=355599152142)

private theorem p165k16 : fixed f165 64 16=3702676048203 :=
  step p165k8 (by decide +kernel : part f165 64 8 8=3347076896061)

private theorem p165k24 : fixed f165 64 24=10460434439489 :=
  step p165k16 (by decide +kernel : part f165 64 16 8=6757758391286)

private theorem p165k32 : fixed f165 64 32=18438656993638 :=
  step p165k24 (by decide +kernel : part f165 64 24 8=7978222554149)

private theorem p165k40 : fixed f165 64 40=29030690168898 :=
  step p165k32 (by decide +kernel : part f165 64 32 8=10592033175260)

private theorem p165k48 : fixed f165 64 48=36855531682392 :=
  step p165k40 (by decide +kernel : part f165 64 40 8=7824841513494)

private theorem p165k54 : fixed f165 64 54=49021227679211 :=
  step p165k48 (by decide +kernel : part f165 64 48 6=12165695996819)

theorem n165 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=49021227679211 := f165_eq ▸ p165k54

private def f167 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f167_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f167 := by decide +kernel

private theorem p167k8 : fixed f167 128 8=394249900817 :=
  step (rfl : fixed f167 128 0=0) (by decide +kernel : part f167 128 0 8=394249900817)

private theorem p167k16 : fixed f167 128 16=5558633273929 :=
  step p167k8 (by decide +kernel : part f167 128 8 8=5164383373112)

private theorem p167k24 : fixed f167 128 24=22942927445223 :=
  step p167k16 (by decide +kernel : part f167 128 16 8=17384294171294)

private theorem p167k32 : fixed f167 128 32=55564113563637 :=
  step p167k24 (by decide +kernel : part f167 128 24 8=32621186118414)

private theorem p167k40 : fixed f167 128 40=99589333803946 :=
  step p167k32 (by decide +kernel : part f167 128 32 8=44025220240309)

private theorem p167k48 : fixed f167 128 48=148184989219494 :=
  step p167k40 (by decide +kernel : part f167 128 40 8=48595655415548)

private theorem p167k56 : fixed f167 128 56=196175530207268 :=
  step p167k48 (by decide +kernel : part f167 128 48 8=47990540987774)

private theorem p167k64 : fixed f167 128 64=242003111504863 :=
  step p167k56 (by decide +kernel : part f167 128 56 8=45827581297595)

private theorem p167k72 : fixed f167 128 72=287675316551121 :=
  step p167k64 (by decide +kernel : part f167 128 64 8=45672205046258)

private theorem p167k80 : fixed f167 128 80=339131524457541 :=
  step p167k72 (by decide +kernel : part f167 128 72 8=51456207906420)

private theorem p167k88 : fixed f167 128 88=401463253771482 :=
  step p167k80 (by decide +kernel : part f167 128 80 8=62331729313941)

private theorem p167k96 : fixed f167 128 96=471962433276167 :=
  step p167k88 (by decide +kernel : part f167 128 88 8=70499179504685)

private theorem p167k104 : fixed f167 128 104=588458683079654 :=
  step p167k96 (by decide +kernel : part f167 128 96 8=116496249803487)

private theorem p167k108 : fixed f167 128 108=689501672351646 :=
  step p167k104 (by decide +kernel : part f167 128 104 4=101042989271992)

theorem n167 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 108=689501672351646 := f167_eq ▸ p167k108

private def f168 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f168_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f168 := by decide +kernel

private theorem p168k8 : fixed f168 64 8=348194875986 :=
  step (rfl : fixed f168 64 0=0) (by decide +kernel : part f168 64 0 8=348194875986)

private theorem p168k16 : fixed f168 64 16=3397642014793 :=
  step p168k8 (by decide +kernel : part f168 64 8 8=3049447138807)

private theorem p168k24 : fixed f168 64 24=8748336613693 :=
  step p168k16 (by decide +kernel : part f168 64 16 8=5350694598900)

private theorem p168k32 : fixed f168 64 32=13817119861359 :=
  step p168k24 (by decide +kernel : part f168 64 24 8=5068783247666)

private theorem p168k40 : fixed f168 64 40=18821245450066 :=
  step p168k32 (by decide +kernel : part f168 64 32 8=5004125588707)

private theorem p168k48 : fixed f168 64 48=25914277404957 :=
  step p168k40 (by decide +kernel : part f168 64 40 8=7093031954891)

private theorem p168k54 : fixed f168 64 54=38079973401776 :=
  step p168k48 (by decide +kernel : part f168 64 48 6=12165695996819)

theorem n168 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=38079973401776 := f168_eq ▸ p168k54

private def f171 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f171_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f171 := by decide +kernel

private theorem p171k8 : fixed f171 128 8=395090848236 :=
  step (rfl : fixed f171 128 0=0) (by decide +kernel : part f171 128 0 8=395090848236)

private theorem p171k16 : fixed f171 128 16=5610919739453 :=
  step p171k8 (by decide +kernel : part f171 128 8 8=5215828891217)

private theorem p171k24 : fixed f171 128 24=23444643801835 :=
  step p171k16 (by decide +kernel : part f171 128 16 8=17833724062382)

private theorem p171k32 : fixed f171 128 32=57762052322507 :=
  step p171k24 (by decide +kernel : part f171 128 24 8=34317408520672)

private theorem p171k40 : fixed f171 128 40=105811147064519 :=
  step p171k32 (by decide +kernel : part f171 128 32 8=48049094742012)

private theorem p171k48 : fixed f171 128 48=161628076987130 :=
  step p171k40 (by decide +kernel : part f171 128 40 8=55816929922611)

private theorem p171k56 : fixed f171 128 56=220677959545132 :=
  step p171k48 (by decide +kernel : part f171 128 48 8=59049882558002)

private theorem p171k64 : fixed f171 128 64=282428951468375 :=
  step p171k56 (by decide +kernel : part f171 128 56 8=61750991923243)

private theorem p171k72 : fixed f171 128 72=351675227376636 :=
  step p171k64 (by decide +kernel : part f171 128 64 8=69246275908261)

private theorem p171k80 : fixed f171 128 80=439664574009994 :=
  step p171k72 (by decide +kernel : part f171 128 72 8=87989346633358)

private theorem p171k88 : fixed f171 128 88=495510526964960 :=
  step p171k80 (by decide +kernel : part f171 128 80 8=55845952954966)

private theorem p171k96 : fixed f171 128 96=544732920460844 :=
  step p171k88 (by decide +kernel : part f171 128 88 8=49222393495884)

private theorem p171k104 : fixed f171 128 104=627422927508980 :=
  step p171k96 (by decide +kernel : part f171 128 96 8=82690007048136)

private theorem p171k107 : fixed f171 128 107=679320314765183 :=
  step p171k104 (by decide +kernel : part f171 128 104 3=51897387256203)

theorem n171 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=679320314765183 := f171_eq ▸ p171k107

private def f172 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f172_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f172 := by decide +kernel

private theorem p172k8 : fixed f172 64 8=348311836169 :=
  step (rfl : fixed f172 64 0=0) (by decide +kernel : part f172 64 0 8=348311836169)

private theorem p172k16 : fixed f172 64 16=3402290734266 :=
  step p172k8 (by decide +kernel : part f172 64 8 8=3053978898097)

private theorem p172k24 : fixed f172 64 24=8770740543063 :=
  step p172k16 (by decide +kernel : part f172 64 16 8=5368449808797)

private theorem p172k32 : fixed f172 64 32=13865373981328 :=
  step p172k24 (by decide +kernel : part f172 64 24 8=5094633438265)

private theorem p172k40 : fixed f172 64 40=18895830974771 :=
  step p172k32 (by decide +kernel : part f172 64 32 8=5030456993443)

private theorem p172k48 : fixed f172 64 48=25798568035310 :=
  step p172k40 (by decide +kernel : part f172 64 40 8=6902737060539)

private theorem p172k54 : fixed f172 64 54=37479560145354 :=
  step p172k48 (by decide +kernel : part f172 64 48 6=11680992110044)

theorem n172 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=37479560145354 := f172_eq ▸ p172k54

private def f173 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f173_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f173 := by decide +kernel

private theorem p173k8 : fixed f173 128 8=393929646499 :=
  step (rfl : fixed f173 128 0=0) (by decide +kernel : part f173 128 0 8=393929646499)

private theorem p173k16 : fixed f173 128 16=5540975977307 :=
  step p173k8 (by decide +kernel : part f173 128 8 8=5147046330808)

private theorem p173k24 : fixed f173 128 24=22805763706668 :=
  step p173k16 (by decide +kernel : part f173 128 16 8=17264787729361)

private theorem p173k32 : fixed f173 128 32=55137085251194 :=
  step p173k24 (by decide +kernel : part f173 128 24 8=32331321544526)

private theorem p173k40 : fixed f173 128 40=98923433641080 :=
  step p173k32 (by decide +kernel : part f173 128 32 8=43786348389886)

private theorem p173k48 : fixed f173 128 48=147959657839484 :=
  step p173k40 (by decide +kernel : part f173 128 40 8=49036224198404)

private theorem p173k56 : fixed f173 128 56=197979432362107 :=
  step p173k48 (by decide +kernel : part f173 128 48 8=50019774522623)

private theorem p173k64 : fixed f173 128 64=248643151053124 :=
  step p173k56 (by decide +kernel : part f173 128 56 8=50663718691017)

private theorem p173k72 : fixed f173 128 72=304208135652454 :=
  step p173k64 (by decide +kernel : part f173 128 64 8=55564984599330)

private theorem p173k80 : fixed f173 128 80=374502785020862 :=
  step p173k72 (by decide +kernel : part f173 128 72 8=70294649368408)

private theorem p173k88 : fixed f173 128 88=417541261340192 :=
  step p173k80 (by decide +kernel : part f173 128 80 8=43038476319330)

private theorem p173k96 : fixed f173 128 96=454878579530175 :=
  step p173k88 (by decide +kernel : part f173 128 88 8=37337318189983)

private theorem p173k104 : fixed f173 128 104=518745437476405 :=
  step p173k96 (by decide +kernel : part f173 128 96 8=63866857946230)

private theorem p173k108 : fixed f173 128 108=577312675090917 :=
  step p173k104 (by decide +kernel : part f173 128 104 4=58567237614512)

theorem n173 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 108=577312675090917 := f173_eq ▸ p173k108

private def f178 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f178_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0=f178 := by decide +kernel

private theorem p178k8 : fixed f178 64 8=355469463167 :=
  step (rfl : fixed f178 64 0=0) (by decide +kernel : part f178 64 0 8=355469463167)

private theorem p178k16 : fixed f178 64 16=3643411632515 :=
  step p178k8 (by decide +kernel : part f178 64 8 8=3287942169348)

private theorem p178k24 : fixed f178 64 24=9696475732210 :=
  step p178k16 (by decide +kernel : part f178 64 16 8=6053064099695)

private theorem p178k32 : fixed f178 64 32=15131112335182 :=
  step p178k24 (by decide +kernel : part f178 64 24 8=5434636602972)

private theorem p178k40 : fixed f178 64 40=19223222588291 :=
  step p178k32 (by decide +kernel : part f178 64 32 8=4092110253109)

private theorem p178k48 : fixed f178 64 48=24546602484706 :=
  step p178k40 (by decide +kernel : part f178 64 40 8=5323379896415)

private theorem p178k55 : fixed f178 64 55=41915490221969 :=
  step p178k48 (by decide +kernel : part f178 64 48 7=17368887737263)

theorem n178 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0) 64 55=41915490221969 := f178_eq ▸ p178k55

private def f180 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f180_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f180 := by decide +kernel

private theorem p180k8 : fixed f180 128 8=395164136123 :=
  step (rfl : fixed f180 128 0=0) (by decide +kernel : part f180 128 0 8=395164136123)

private theorem p180k16 : fixed f180 128 16=5615124670986 :=
  step p180k8 (by decide +kernel : part f180 128 8 8=5219960534863)

private theorem p180k24 : fixed f180 128 24=23483049083565 :=
  step p180k16 (by decide +kernel : part f180 128 16 8=17867924412579)

private theorem p180k32 : fixed f180 128 32=57922707808148 :=
  step p180k24 (by decide +kernel : part f180 128 24 8=34439658724583)

private theorem p180k40 : fixed f180 128 40=106244611659951 :=
  step p180k32 (by decide +kernel : part f180 128 32 8=48321903851803)

private theorem p180k48 : fixed f180 128 48=162519582168696 :=
  step p180k40 (by decide +kernel : part f180 128 40 8=56274970508745)

private theorem p180k56 : fixed f180 128 56=222222738160996 :=
  step p180k48 (by decide +kernel : part f180 128 48 8=59703155992300)

private theorem p180k64 : fixed f180 128 64=284847407336073 :=
  step p180k56 (by decide +kernel : part f180 128 56 8=62624669175077)

private theorem p180k72 : fixed f180 128 72=355295315258485 :=
  step p180k64 (by decide +kernel : part f180 128 64 8=70447907922412)

private theorem p180k80 : fixed f180 128 80=445813887894020 :=
  step p180k72 (by decide +kernel : part f180 128 72 8=90518572635535)

private theorem p180k88 : fixed f180 128 88=505864094257791 :=
  step p180k80 (by decide +kernel : part f180 128 80 8=60050206363771)

private theorem p180k96 : fixed f180 128 96=561265139095193 :=
  step p180k88 (by decide +kernel : part f180 128 88 8=55401044837402)

private theorem p180k104 : fixed f180 128 104=654301886702192 :=
  step p180k96 (by decide +kernel : part f180 128 96 8=93036747606999)

private theorem p180k109 : fixed f180 128 109=764849270270902 :=
  step p180k104 (by decide +kernel : part f180 128 104 5=110547383568710)

theorem n180 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 109=764849270270902 := f180_eq ▸ p180k109

private def f181 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f181_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f181 := by decide +kernel

private theorem p181k8 : fixed f181 64 8=348584772108 :=
  step (rfl : fixed f181 64 0=0) (by decide +kernel : part f181 64 0 8=348584772108)

private theorem p181k16 : fixed f181 64 16=3412323701664 :=
  step p181k8 (by decide +kernel : part f181 64 8 8=3063738929556)

private theorem p181k24 : fixed f181 64 24=8821334125356 :=
  step p181k16 (by decide +kernel : part f181 64 16 8=5409010423692)

private theorem p181k32 : fixed f181 64 32=13985722852889 :=
  step p181k24 (by decide +kernel : part f181 64 24 8=5164388727533)

private theorem p181k40 : fixed f181 64 40=19121940888688 :=
  step p181k32 (by decide +kernel : part f181 64 32 8=5136218035799)

private theorem p181k48 : fixed f181 64 48=26662206923126 :=
  step p181k40 (by decide +kernel : part f181 64 40 8=7540266034438)

private theorem p181k55 : fixed f181 64 55=44148141439414 :=
  step p181k48 (by decide +kernel : part f181 64 48 7=17485934516288)

theorem n181 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 55=44148141439414 := f181_eq ▸ p181k55

end Borcea.HighDrift.Light.Ninety299
