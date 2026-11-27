import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f117 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (108537) 2000), (Rat.mk' (23899171) 320000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f117_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f117 := by decide +kernel

private theorem p117k8 : fixed f117 128 8=393543040531 :=
  step (rfl : fixed f117 128 0=0) (by decide +kernel : part f117 128 0 8=393543040531)

private theorem p117k16 : fixed f117 128 16=5517528483258 :=
  step p117k8 (by decide +kernel : part f117 128 8 8=5123985442727)

private theorem p117k24 : fixed f117 128 24=22593439038895 :=
  step p117k16 (by decide +kernel : part f117 128 16 8=17075910555637)

private theorem p117k32 : fixed f117 128 32=54279149134422 :=
  step p117k24 (by decide +kernel : part f117 128 24 8=31685710095527)

private theorem p117k40 : fixed f117 128 40=96720078070702 :=
  step p117k32 (by decide +kernel : part f117 128 32 8=42440928936280)

private theorem p117k48 : fixed f117 128 48=143691678725109 :=
  step p117k40 (by decide +kernel : part f117 128 40 8=46971600654407)

private theorem p117k56 : fixed f117 128 56=191074293356919 :=
  step p117k48 (by decide +kernel : part f117 128 48 8=47382614631810)

private theorem p117k64 : fixed f117 128 64=238649843932246 :=
  step p117k56 (by decide +kernel : part f117 128 56 8=47575550575327)

private theorem p117k72 : fixed f117 128 72=290609906432246 :=
  step p117k64 (by decide +kernel : part f117 128 64 8=51960062500000)

private theorem p117k80 : fixed f117 128 80=357252732664778 :=
  step p117k72 (by decide +kernel : part f117 128 72 8=66642826232532)

private theorem p117k88 : fixed f117 128 88=401210600167242 :=
  step p117k80 (by decide +kernel : part f117 128 80 8=43957867502464)

private theorem p117k96 : fixed f117 128 96=442462090328159 :=
  step p117k88 (by decide +kernel : part f117 128 88 8=41251490160917)

private theorem p117k104 : fixed f117 128 104=513538139991332 :=
  step p117k96 (by decide +kernel : part f117 128 96 8=71076049663173)

private theorem p117k107 : fixed f117 128 107=559351307584771 :=
  step p117k104 (by decide +kernel : part f117 128 104 3=45813167593439)

theorem n117 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 128 107=559351307584771 := f117_eq ▸ p117k107

private def f118 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1981473) 32000), (Rat.mk' (10819) 128), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f118_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f118 := by decide +kernel

private theorem p118k8 : fixed f118 64 8=342643669393 :=
  step (rfl : fixed f118 64 0=0) (by decide +kernel : part f118 64 0 8=342643669393)

private theorem p118k16 : fixed f118 64 16=3206705236506 :=
  step p118k8 (by decide +kernel : part f118 64 8 8=2864061567113)

private theorem p118k24 : fixed f118 64 24=7952511040535 :=
  step p118k16 (by decide +kernel : part f118 64 16 8=4745805804029)

private theorem p118k32 : fixed f118 64 32=12442933926381 :=
  step p118k24 (by decide +kernel : part f118 64 24 8=4490422885846)

private theorem p118k40 : fixed f118 64 40=17767834101775 :=
  step p118k32 (by decide +kernel : part f118 64 32 8=5324900175394)

private theorem p118k48 : fixed f118 64 48=21672106737697 :=
  step p118k40 (by decide +kernel : part f118 64 40 8=3904272635922)

private theorem p118k54 : fixed f118 64 54=28461590942678 :=
  step p118k48 (by decide +kernel : part f118 64 48 6=6789484204981)

theorem n118 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 54=28461590942678 := f118_eq ▸ p118k54

private def f119 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (126687) 2000), (Rat.mk' (6169) 64), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f119_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f119 := by decide +kernel

private theorem p119k8 : fixed f119 64 8=341214266319 :=
  step (rfl : fixed f119 64 0=0) (by decide +kernel : part f119 64 0 8=341214266319)

private theorem p119k16 : fixed f119 64 16=3155822249688 :=
  step p119k8 (by decide +kernel : part f119 64 8 8=2814607983369)

private theorem p119k24 : fixed f119 64 24=7717231575781 :=
  step p119k16 (by decide +kernel : part f119 64 16 8=4561409326093)

private theorem p119k32 : fixed f119 64 32=11924715756678 :=
  step p119k24 (by decide +kernel : part f119 64 24 8=4207484180897)

private theorem p119k40 : fixed f119 64 40=16835966886014 :=
  step p119k32 (by decide +kernel : part f119 64 32 8=4911251129336)

private theorem p119k48 : fixed f119 64 48=20357809229060 :=
  step p119k40 (by decide +kernel : part f119 64 40 8=3521842343046)

private theorem p119k54 : fixed f119 64 54=26521507421949 :=
  step p119k48 (by decide +kernel : part f119 64 48 6=6163698192889)

theorem n119 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 54=26521507421949 := f119_eq ▸ p119k54

private def f120 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (108537) 2000), (Rat.mk' (6169) 64), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f120_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f120 := by decide +kernel

private theorem p120k8 : fixed f120 32 8=195331238375 :=
  step (rfl : fixed f120 32 0=0) (by decide +kernel : part f120 32 0 8=195331238375)

private theorem p120k16 : fixed f120 32 16=617364626654 :=
  step p120k8 (by decide +kernel : part f120 32 8 8=422033388279)

private theorem p120k24 : fixed f120 32 24=912072853136 :=
  step p120k16 (by decide +kernel : part f120 32 16 8=294708226482)

private theorem p120k27 : fixed f120 32 27=1603014622134 :=
  step p120k24 (by decide +kernel : part f120 32 24 3=690941768998)

theorem n120 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 27=1603014622134 := f120_eq ▸ p120k27

private def f129 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f129_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0=f129 := by decide +kernel

private theorem p129k8 : fixed f129 128 8=397170550126 :=
  step (rfl : fixed f129 128 0=0) (by decide +kernel : part f129 128 0 8=397170550126)

private theorem p129k16 : fixed f129 128 16=5732577281619 :=
  step p129k8 (by decide +kernel : part f129 128 8 8=5335406731493)

private theorem p129k24 : fixed f129 128 24=24502702763603 :=
  step p129k16 (by decide +kernel : part f129 128 16 8=18770125481984)

private theorem p129k32 : fixed f129 128 32=61767642396453 :=
  step p129k24 (by decide +kernel : part f129 128 24 8=37264939632850)

private theorem p129k40 : fixed f129 128 40=115020325564950 :=
  step p129k32 (by decide +kernel : part f129 128 32 8=53252683168497)

private theorem p129k48 : fixed f129 128 48=176418348517907 :=
  step p129k40 (by decide +kernel : part f129 128 40 8=61398022952957)

private theorem p129k56 : fixed f129 128 56=237878291548627 :=
  step p129k48 (by decide +kernel : part f129 128 48 8=61459943030720)

private theorem p129k64 : fixed f129 128 64=294649031238198 :=
  step p129k56 (by decide +kernel : part f129 128 56 8=56770739689571)

private theorem p129k72 : fixed f129 128 72=346089169894842 :=
  step p129k64 (by decide +kernel : part f129 128 64 8=51440138656644)

private theorem p129k80 : fixed f129 128 80=395097967237633 :=
  step p129k72 (by decide +kernel : part f129 128 72 8=49008797342791)

private theorem p129k88 : fixed f129 128 88=448551844214062 :=
  step p129k80 (by decide +kernel : part f129 128 80 8=53453876976429)

private theorem p129k96 : fixed f129 128 96=523025192739712 :=
  step p129k88 (by decide +kernel : part f129 128 88 8=74473348525650)

private theorem p129k104 : fixed f129 128 104=665503899271185 :=
  step p129k96 (by decide +kernel : part f129 128 96 8=142478706531473)

private theorem p129k107 : fixed f129 128 107=752558408182734 :=
  step p129k104 (by decide +kernel : part f129 128 104 3=87054508911549)

theorem n129 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0) 128 107=752558408182734 := f129_eq ▸ p129k107

private def f130 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (2178109) 40000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f130_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0=f130 := by decide +kernel

private theorem p130k8 : fixed f130 32 8=241693350284 :=
  step (rfl : fixed f130 32 0=0) (by decide +kernel : part f130 32 0 8=241693350284)

private theorem p130k16 : fixed f130 32 16=1027944889935 :=
  step p130k8 (by decide +kernel : part f130 32 8 8=786251539651)

private theorem p130k24 : fixed f130 32 24=1535911260180 :=
  step p130k16 (by decide +kernel : part f130 32 16 8=507966370245)

private theorem p130k27 : fixed f130 32 27=2022062670422 :=
  step p130k24 (by decide +kernel : part f130 32 24 3=486151410242)

theorem n130 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0) 32 27=2022062670422 := f130_eq ▸ p130k27

private def f137 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (7) 8)⟩

private theorem f137_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ : Slab).box) 0=f137 := by decide +kernel

private theorem p137k8 : fixed f137 128 8=397176077449 :=
  step (rfl : fixed f137 128 0=0) (by decide +kernel : part f137 128 0 8=397176077449)

private theorem p137k16 : fixed f137 128 16=5735626712676 :=
  step p137k8 (by decide +kernel : part f137 128 8 8=5338450635227)

private theorem p137k24 : fixed f137 128 24=24572168611268 :=
  step p137k16 (by decide +kernel : part f137 128 16 8=18836541898592)

private theorem p137k32 : fixed f137 128 32=62309754724341 :=
  step p137k24 (by decide +kernel : part f137 128 24 8=37737586113073)

private theorem p137k40 : fixed f137 128 40=117369064686140 :=
  step p137k32 (by decide +kernel : part f137 128 32 8=55059309961799)

private theorem p137k48 : fixed f137 128 48=183434993289611 :=
  step p137k40 (by decide +kernel : part f137 128 40 8=66065928603471)

private theorem p137k56 : fixed f137 128 56=254258523563354 :=
  step p137k48 (by decide +kernel : part f137 128 48 8=70823530273743)

private theorem p137k64 : fixed f137 128 64=327185409000297 :=
  step p137k56 (by decide +kernel : part f137 128 56 8=72926885436943)

private theorem p137k72 : fixed f137 128 72=404918921351625 :=
  step p137k64 (by decide +kernel : part f137 128 64 8=77733512351328)

private theorem p137k80 : fixed f137 128 80=498348613414153 :=
  step p137k72 (by decide +kernel : part f137 128 72 8=93429692062528)

private theorem p137k88 : fixed f137 128 88=589660503001389 :=
  step p137k80 (by decide +kernel : part f137 128 80 8=91311889587236)

private theorem p137k96 : fixed f137 128 96=676746046033615 :=
  step p137k88 (by decide +kernel : part f137 128 88 8=87085543032226)

private theorem p137k104 : fixed f137 128 104=818380953468314 :=
  step p137k96 (by decide +kernel : part f137 128 96 8=141634907434699)

private theorem p137k107 : fixed f137 128 107=903390655793727 :=
  step p137k104 (by decide +kernel : part f137 128 104 3=85009702325413)

theorem n137 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ : Slab).box) 0) 128 107=903390655793727 := f137_eq ▸ p137k107

private def f139 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (7) 20), (Rat.mk' (29) 80), (Rat.mk' (7) 8), (Rat.mk' (1) 1)⟩

private theorem f139_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(29/80)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0=f139 := by decide +kernel

private theorem p139k8 : fixed f139 128 8=397191790791 :=
  step (rfl : fixed f139 128 0=0) (by decide +kernel : part f139 128 0 8=397191790791)

private theorem p139k16 : fixed f139 128 16=5739110997714 :=
  step p139k8 (by decide +kernel : part f139 128 8 8=5341919206923)

private theorem p139k24 : fixed f139 128 24=24644208103775 :=
  step p139k16 (by decide +kernel : part f139 128 16 8=18905097106061)

private theorem p139k32 : fixed f139 128 32=62848726027591 :=
  step p139k24 (by decide +kernel : part f139 128 24 8=38204517923816)

private theorem p139k40 : fixed f139 128 40=119644665906357 :=
  step p139k32 (by decide +kernel : part f139 128 32 8=56795939878766)

private theorem p139k48 : fixed f139 128 48=190126305295063 :=
  step p139k40 (by decide +kernel : part f139 128 40 8=70481639388706)

private theorem p139k56 : fixed f139 128 56=269767393175531 :=
  step p139k48 (by decide +kernel : part f139 128 48 8=79641087880468)

private theorem p139k64 : fixed f139 128 64=357829109062278 :=
  step p139k56 (by decide +kernel : part f139 128 56 8=88061715886747)

private theorem p139k72 : fixed f139 128 72=456760934432104 :=
  step p139k64 (by decide +kernel : part f139 128 64 8=98931825369826)

private theorem p139k80 : fixed f139 128 80=573831763046664 :=
  step p139k72 (by decide +kernel : part f139 128 72 8=117070828614560)

private theorem p139k88 : fixed f139 128 88=666873502608480 :=
  step p139k80 (by decide +kernel : part f139 128 80 8=93041739561816)

private theorem p139k96 : fixed f139 128 96=753959045640706 :=
  step p139k88 (by decide +kernel : part f139 128 88 8=87085543032226)

private theorem p139k104 : fixed f139 128 104=894195951385955 :=
  step p139k96 (by decide +kernel : part f139 128 96 8=140236905745249)

private theorem p139k107 : fixed f139 128 107=960934209153430 :=
  step p139k104 (by decide +kernel : part f139 128 104 3=66738257767475)

theorem n139 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(29/80)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=960934209153430 := f139_eq ▸ p139k107

private def f140 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (37479) 800), (Rat.mk' (29) 80), (Rat.mk' (3) 8), (Rat.mk' (7) 8), (Rat.mk' (1) 1)⟩

private theorem f140_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(29/80),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0=f140 := by decide +kernel

private theorem p140k8 : fixed f140 128 8=396737972578 :=
  step (rfl : fixed f140 128 0=0) (by decide +kernel : part f140 128 0 8=396737972578)

private theorem p140k16 : fixed f140 128 16=5710857032139 :=
  step p140k8 (by decide +kernel : part f140 128 8 8=5314119059561)

private theorem p140k24 : fixed f140 128 24=24370828163830 :=
  step p140k16 (by decide +kernel : part f140 128 16 8=18659971131691)

private theorem p140k32 : fixed f140 128 32=61636464114709 :=
  step p140k24 (by decide +kernel : part f140 128 24 8=37265635950879)

private theorem p140k40 : fixed f140 128 40=116163914518092 :=
  step p140k32 (by decide +kernel : part f140 128 32 8=54527450403383)

private theorem p140k48 : fixed f140 128 48=182492898064559 :=
  step p140k40 (by decide +kernel : part f140 128 40 8=66328983546467)

private theorem p140k56 : fixed f140 128 56=255656472755942 :=
  step p140k48 (by decide +kernel : part f140 128 48 8=73163574691383)

private theorem p140k64 : fixed f140 128 64=334474352321764 :=
  step p140k56 (by decide +kernel : part f140 128 56 8=78817879565822)

private theorem p140k72 : fixed f140 128 72=423602335855854 :=
  step p140k64 (by decide +kernel : part f140 128 64 8=89127983534090)

private theorem p140k80 : fixed f140 128 80=536662092120476 :=
  step p140k72 (by decide +kernel : part f140 128 72 8=113059756264622)

private theorem p140k88 : fixed f140 128 88=629703831682292 :=
  step p140k80 (by decide +kernel : part f140 128 80 8=93041739561816)

private theorem p140k96 : fixed f140 128 96=716789374714518 :=
  step p140k88 (by decide +kernel : part f140 128 88 8=87085543032226)

private theorem p140k104 : fixed f140 128 104=858424282149217 :=
  step p140k96 (by decide +kernel : part f140 128 96 8=141634907434699)

private theorem p140k107 : fixed f140 128 107=941892858038690 :=
  step p140k104 (by decide +kernel : part f140 128 104 3=83468575889473)

theorem n140 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(29/80),(3/8)⟩,⟨299,312⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=941892858038690 := f140_eq ▸ p140k107

private def f141 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (436449) 10000), (Rat.mk' (77841) 1600), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f141_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f141 := by decide +kernel

private theorem p141k8 : fixed f141 128 8=396641759841 :=
  step (rfl : fixed f141 128 0=0) (by decide +kernel : part f141 128 0 8=396641759841)

private theorem p141k16 : fixed f141 128 16=5705336341035 :=
  step p141k8 (by decide +kernel : part f141 128 8 8=5308694581194)

private theorem p141k24 : fixed f141 128 24=24324580878415 :=
  step p141k16 (by decide +kernel : part f141 128 16 8=18619244537380)

private theorem p141k32 : fixed f141 128 32=61473195494322 :=
  step p141k24 (by decide +kernel : part f141 128 24 8=37148614615907)

private theorem p141k40 : fixed f141 128 40=115841381692048 :=
  step p141k32 (by decide +kernel : part f141 128 32 8=54368186197726)

private theorem p141k48 : fixed f141 128 48=182156201517010 :=
  step p141k40 (by decide +kernel : part f141 128 40 8=66314819824962)

private theorem p141k56 : fixed f141 128 56=255808938473462 :=
  step p141k48 (by decide +kernel : part f141 128 48 8=73652736956452)

private theorem p141k64 : fixed f141 128 64=336200334567344 :=
  step p141k56 (by decide +kernel : part f141 128 56 8=80391396093882)

private theorem p141k72 : fixed f141 128 72=428911771726990 :=
  step p141k64 (by decide +kernel : part f141 128 64 8=92711437159646)

private theorem p141k80 : fixed f141 128 80=541684854545223 :=
  step p141k72 (by decide +kernel : part f141 128 72 8=112773082818233)

private theorem p141k88 : fixed f141 128 88=622806705324512 :=
  step p141k80 (by decide +kernel : part f141 128 80 8=81121850779289)

private theorem p141k96 : fixed f141 128 96=697351176152168 :=
  step p141k88 (by decide +kernel : part f141 128 88 8=74544470827656)

private theorem p141k104 : fixed f141 128 104=819612172512340 :=
  step p141k96 (by decide +kernel : part f141 128 96 8=122260996360172)

private theorem p141k107 : fixed f141 128 107=893867923956158 :=
  step p141k104 (by decide +kernel : part f141 128 104 3=74255751443818)

theorem n141 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=893867923956158 := f141_eq ▸ p141k107

private def f142 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (3346109) 80000), (Rat.mk' (77841) 1600), (Rat.mk' (3) 8), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f142_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f142 := by decide +kernel

private theorem p142k8 : fixed f142 128 8=396284908609 :=
  step (rfl : fixed f142 128 0=0) (by decide +kernel : part f142 128 0 8=396284908609)

private theorem p142k16 : fixed f142 128 16=5682741939756 :=
  step p142k8 (by decide +kernel : part f142 128 8 8=5286457031147)

private theorem p142k24 : fixed f142 128 24=24100833140833 :=
  step p142k16 (by decide +kernel : part f142 128 16 8=18418091201077)

private theorem p142k32 : fixed f142 128 32=60451312361639 :=
  step p142k24 (by decide +kernel : part f142 128 24 8=36350479220806)

private theorem p142k40 : fixed f142 128 40=112802373394422 :=
  step p142k32 (by decide +kernel : part f142 128 32 8=52351061032783)

private theorem p142k48 : fixed f142 128 48=175225794706363 :=
  step p142k40 (by decide +kernel : part f142 128 40 8=62423421311941)

private theorem p142k56 : fixed f142 128 56=242442591011535 :=
  step p142k48 (by decide +kernel : part f142 128 48 8=67216796305172)

private theorem p142k64 : fixed f142 128 64=312834558652726 :=
  step p142k56 (by decide +kernel : part f142 128 56 8=70391967641191)

private theorem p142k72 : fixed f142 128 72=389884649585141 :=
  step p142k64 (by decide +kernel : part f142 128 64 8=77050090932415)

private theorem p142k80 : fixed f142 128 80=484893205929125 :=
  step p142k72 (by decide +kernel : part f142 128 72 8=95008556343984)

private theorem p142k88 : fixed f142 128 88=576547090307772 :=
  step p142k80 (by decide +kernel : part f142 128 80 8=91653884378647)

private theorem p142k96 : fixed f142 128 96=663632633339998 :=
  step p142k88 (by decide +kernel : part f142 128 88 8=87085543032226)

private theorem p142k104 : fixed f142 128 104=805267540774697 :=
  step p142k96 (by decide +kernel : part f142 128 96 8=141634907434699)

private theorem p142k107 : fixed f142 128 107=890277243100110 :=
  step p142k104 (by decide +kernel : part f142 128 104 3=85009702325413)

theorem n142 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=890277243100110 := f142_eq ▸ p142k107

private def f145 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (243399) 5000), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f145_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f145 := by decide +kernel

private theorem p145k8 : fixed f145 128 8=396695404305 :=
  step (rfl : fixed f145 128 0=0) (by decide +kernel : part f145 128 0 8=396695404305)

private theorem p145k16 : fixed f145 128 16=5708615202082 :=
  step p145k8 (by decide +kernel : part f145 128 8 8=5311919797777)

private theorem p145k24 : fixed f145 128 24=24355324105243 :=
  step p145k16 (by decide +kernel : part f145 128 16 8=18646708903161)

private theorem p145k32 : fixed f145 128 32=61605128755223 :=
  step p145k24 (by decide +kernel : part f145 128 24 8=37249804649980)

private theorem p145k40 : fixed f145 128 40=116206075646195 :=
  step p145k32 (by decide +kernel : part f145 128 32 8=54600946890972)

private theorem p145k48 : fixed f145 128 48=182921415113357 :=
  step p145k40 (by decide +kernel : part f145 128 40 8=66715339467162)

private theorem p145k56 : fixed f145 128 56=257155008066661 :=
  step p145k48 (by decide +kernel : part f145 128 48 8=74233592953304)

private theorem p145k64 : fixed f145 128 64=338322270216932 :=
  step p145k56 (by decide +kernel : part f145 128 56 8=81167262150271)

private theorem p145k72 : fixed f145 128 72=432269782260939 :=
  step p145k64 (by decide +kernel : part f145 128 64 8=93947512044007)

private theorem p145k80 : fixed f145 128 80=548796444383361 :=
  step p145k72 (by decide +kernel : part f145 128 72 8=116526662122422)

private theorem p145k88 : fixed f145 128 88=632063208649581 :=
  step p145k80 (by decide +kernel : part f145 128 80 8=83266764266220)

private theorem p145k96 : fixed f145 128 96=709485489148287 :=
  step p145k88 (by decide +kernel : part f145 128 88 8=77422280498706)

private theorem p145k104 : fixed f145 128 104=836394371233154 :=
  step p145k96 (by decide +kernel : part f145 128 96 8=126908882084867)

private theorem p145k107 : fixed f145 128 107=913347627108732 :=
  step p145k104 (by decide +kernel : part f145 128 104 3=76953255875578)

theorem n145 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=913347627108732 := f145_eq ▸ p145k107

private def f146 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (1161849) 25600), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (3) 8), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f146_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f146 := by decide +kernel

private theorem p146k8 : fixed f146 64 8=359330123406 :=
  step (rfl : fixed f146 64 0=0) (by decide +kernel : part f146 64 0 8=359330123406)

private theorem p146k16 : fixed f146 64 16=3857156127314 :=
  step p146k8 (by decide +kernel : part f146 64 8 8=3497826003908)

private theorem p146k24 : fixed f146 64 24=11324574796864 :=
  step p146k16 (by decide +kernel : part f146 64 16 8=7467418669550)

private theorem p146k32 : fixed f146 64 32=20707142660066 :=
  step p146k24 (by decide +kernel : part f146 64 24 8=9382567863202)

private theorem p146k40 : fixed f146 64 40=33583746705649 :=
  step p146k32 (by decide +kernel : part f146 64 32 8=12876604045583)

private theorem p146k48 : fixed f146 64 48=43478092726195 :=
  step p146k40 (by decide +kernel : part f146 64 40 8=9894346020546)

private theorem p146k54 : fixed f146 64 54=58508854011268 :=
  step p146k48 (by decide +kernel : part f146 64 48 6=15030761285073)

theorem n146 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(3/8)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=58508854011268 := f146_eq ▸ p146k54

private def f147 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (8907509) 204800), (Rat.mk' (505521) 10000), (Rat.mk' (3) 8), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f147_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f147 := by decide +kernel

private theorem p147k8 : fixed f147 128 8=395754688384 :=
  step (rfl : fixed f147 128 0=0) (by decide +kernel : part f147 128 0 8=395754688384)

private theorem p147k16 : fixed f147 128 16=5650379894719 :=
  step p147k8 (by decide +kernel : part f147 128 8 8=5254625206335)

private theorem p147k24 : fixed f147 128 24=23798198798665 :=
  step p147k16 (by decide +kernel : part f147 128 16 8=18147818903946)

private theorem p147k32 : fixed f147 128 32=59171298647838 :=
  step p147k24 (by decide +kernel : part f147 128 24 8=35373099849173)

private theorem p147k40 : fixed f147 128 40=109338650538010 :=
  step p147k32 (by decide +kernel : part f147 128 32 8=50167351890172)

private theorem p147k48 : fixed f147 128 48=168145308333592 :=
  step p147k40 (by decide +kernel : part f147 128 40 8=58806657795582)

private theorem p147k56 : fixed f147 128 56=230381030945491 :=
  step p147k48 (by decide +kernel : part f147 128 48 8=62235722611899)

private theorem p147k64 : fixed f147 128 64=294541023596409 :=
  step p147k56 (by decide +kernel : part f147 128 56 8=64159992650918)

private theorem p147k72 : fixed f147 128 72=363937637337742 :=
  step p147k64 (by decide +kernel : part f147 128 64 8=69396613741333)

private theorem p147k80 : fixed f147 128 80=449035700843445 :=
  step p147k72 (by decide +kernel : part f147 128 72 8=85098063505703)

private theorem p147k88 : fixed f147 128 88=530902271145223 :=
  step p147k80 (by decide +kernel : part f147 128 80 8=81866570301778)

private theorem p147k96 : fixed f147 128 96=608324551643929 :=
  step p147k88 (by decide +kernel : part f147 128 88 8=77422280498706)

private theorem p147k104 : fixed f147 128 104=735233433728796 :=
  step p147k96 (by decide +kernel : part f147 128 96 8=126908882084867)

private theorem p147k107 : fixed f147 128 107=812186689604374 :=
  step p147k104 (by decide +kernel : part f147 128 104 3=76953255875578)

theorem n147 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(3/8),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=812186689604374 := f147_eq ▸ p147k107

private def f149 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (906471) 20000), (Rat.mk' (335389) 6400), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f149_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f149 := by decide +kernel

private theorem p149k8 : fixed f149 128 8=396135735579 :=
  step (rfl : fixed f149 128 0=0) (by decide +kernel : part f149 128 0 8=396135735579)

private theorem p149k16 : fixed f149 128 16=5674361955351 :=
  step p149k8 (by decide +kernel : part f149 128 8 8=5278226219772)

private theorem p149k24 : fixed f149 128 24=24033716826523 :=
  step p149k16 (by decide +kernel : part f149 128 16 8=18359354871172)

private theorem p149k32 : fixed f149 128 32=60234273927308 :=
  step p149k24 (by decide +kernel : part f149 128 24 8=36200557100785)

private theorem p149k40 : fixed f149 128 40=112454872073259 :=
  step p149k32 (by decide +kernel : part f149 128 32 8=52220598145951)

private theorem p149k48 : fixed f149 128 48=175143617831410 :=
  step p149k40 (by decide +kernel : part f149 128 40 8=62688745758151)

private theorem p149k56 : fixed f149 128 56=243670650865994 :=
  step p149k48 (by decide +kernel : part f149 128 48 8=68527033034584)

private theorem p149k64 : fixed f149 128 64=317424388094704 :=
  step p149k56 (by decide +kernel : part f149 128 56 8=73753737228710)

private theorem p149k72 : fixed f149 128 72=401818344081012 :=
  step p149k64 (by decide +kernel : part f149 128 64 8=84393955986308)

private theorem p149k80 : fixed f149 128 80=509747782308400 :=
  step p149k72 (by decide +kernel : part f149 128 72 8=107929438227388)

private theorem p149k88 : fixed f149 128 88=581238170531984 :=
  step p149k80 (by decide +kernel : part f149 128 80 8=71490388223584)

private theorem p149k96 : fixed f149 128 96=645816610028859 :=
  step p149k88 (by decide +kernel : part f149 128 88 8=64578439496875)

private theorem p149k104 : fixed f149 128 104=752558439305327 :=
  step p149k96 (by decide +kernel : part f149 128 96 8=106741829276468)

private theorem p149k107 : fixed f149 128 107=818100823706779 :=
  step p149k104 (by decide +kernel : part f149 128 104 3=65542384401452)

theorem n149 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 107=818100823706779 := f149_eq ▸ p149k107

private def f150 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (2413071) 51200), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f150_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f150 := by decide +kernel

private theorem p150k8 : fixed f150 64 8=357478237114 :=
  step (rfl : fixed f150 64 0=0) (by decide +kernel : part f150 64 0 8=357478237114)

private theorem p150k16 : fixed f150 64 16=3779908401508 :=
  step p150k8 (by decide +kernel : part f150 64 8 8=3422430164394)

private theorem p150k24 : fixed f150 64 24=10887084899150 :=
  step p150k16 (by decide +kernel : part f150 64 16 8=7107176497642)

private theorem p150k32 : fixed f150 64 32=19543760247429 :=
  step p150k24 (by decide +kernel : part f150 64 24 8=8656675348279)

private theorem p150k40 : fixed f150 64 40=31219334416926 :=
  step p150k32 (by decide +kernel : part f150 64 32 8=11675574169497)

private theorem p150k48 : fixed f150 64 48=39867825808176 :=
  step p150k40 (by decide +kernel : part f150 64 40 8=8648491391250)

private theorem p150k54 : fixed f150 64 54=53091025151541 :=
  step p150k48 (by decide +kernel : part f150 64 48 6=13223199343365)

theorem n150 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=53091025151541 := f150_eq ▸ p150k54

end Borcea.HighDrift.Light.Ninety299
