import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f182 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p182k8 : fixed f182 128 8=397191567518 :=
  step (rfl : fixed f182 128 0=0) (by decide +kernel : part f182 128 0 8=397191567518)

private theorem p182k16 : fixed f182 128 16=5739098954916 :=
  step p182k8 (by decide +kernel : part f182 128 8 8=5341907387398)

private theorem p182k24 : fixed f182 128 24=24644096217552 :=
  step p182k16 (by decide +kernel : part f182 128 16 8=18904997262636)

private theorem p182k32 : fixed f182 128 32=62848235595559 :=
  step p182k24 (by decide +kernel : part f182 128 24 8=38204139378007)

private theorem p182k40 : fixed f182 128 40=119643255589116 :=
  step p182k32 (by decide +kernel : part f182 128 32 8=56795019993557)

private theorem p182k48 : fixed f182 128 48=190123183003784 :=
  step p182k40 (by decide +kernel : part f182 128 40 8=70479927414668)

private theorem p182k56 : fixed f182 128 56=269761534071106 :=
  step p182k48 (by decide +kernel : part f182 128 48 8=79638351067322)

private theorem p182k64 : fixed f182 128 64=358016983245253 :=
  step p182k56 (by decide +kernel : part f182 128 56 8=88255449174147)

private theorem p182k72 : fixed f182 128 72=460897035194569 :=
  step p182k64 (by decide +kernel : part f182 128 64 8=102880051949316)

private theorem p182k80 : fixed f182 128 80=586872641804066 :=
  step p182k72 (by decide +kernel : part f182 128 72 8=125975606609497)

private theorem p182k88 : fixed f182 128 88=679880684142697 :=
  step p182k80 (by decide +kernel : part f182 128 80 8=93008042338631)

private theorem p182k96 : fixed f182 128 96=766912578478717 :=
  step p182k88 (by decide +kernel : part f182 128 88 8=87031894336020)

private theorem p182k104 : fixed f182 128 104=908459561627795 :=
  step p182k96 (by decide +kernel : part f182 128 96 8=141546983149078)

private theorem p182k105 : fixed f182 128 105=933919966989736 :=
  step p182k104 (by decide +kernel : part f182 128 104 1=25460405361941)

theorem n182 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(7/20),(3/8)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,105,0,(171/200),(2347/10000),0,1⟩ :=
  of_fixed p182k105 (by decide +kernel)

private def f183 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p183k8 : fixed f183 64 8=359845540139 :=
  step (rfl : fixed f183 64 0=0) (by decide +kernel : part f183 64 0 8=359845540139)

private theorem p183k16 : fixed f183 64 16=3871575466880 :=
  step p183k8 (by decide +kernel : part f183 64 8 8=3511729926741)

private theorem p183k24 : fixed f183 64 24=11333698555129 :=
  step p183k16 (by decide +kernel : part f183 64 16 8=7462123088249)

private theorem p183k32 : fixed f183 64 32=20413039950945 :=
  step p183k24 (by decide +kernel : part f183 64 24 8=9079341395816)

private theorem p183k40 : fixed f183 64 40=31941625552799 :=
  step p183k32 (by decide +kernel : part f183 64 32 8=11528585601854)

private theorem p183k48 : fixed f183 64 48=44673661079736 :=
  step p183k40 (by decide +kernel : part f183 64 40 8=12732035526937)

private theorem p183k52 : fixed f183 64 52=55011055917630 :=
  step p183k48 (by decide +kernel : part f183 64 48 4=10337394837894)

theorem n183 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,64,52,0,(883/1000),(1127/5000),0,1⟩ :=
  of_fixed p183k52 (by decide +kernel)

private def f187 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨299,306⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p187k8 : fixed f187 128 8=397125385137 :=
  step (rfl : fixed f187 128 0=0) (by decide +kernel : part f187 128 0 8=397125385137)

private theorem p187k16 : fixed f187 128 16=5732459393655 :=
  step p187k8 (by decide +kernel : part f187 128 8 8=5335334008518)

private theorem p187k24 : fixed f187 128 24=24542034051937 :=
  step p187k16 (by decide +kernel : part f187 128 16 8=18809574658282)

private theorem p187k32 : fixed f187 128 32=62179292828435 :=
  step p187k24 (by decide +kernel : part f187 128 24 8=37637258776498)

private theorem p187k40 : fixed f187 128 40=117008171549781 :=
  step p187k32 (by decide +kernel : part f187 128 32 8=54828878721346)

private theorem p187k48 : fixed f187 128 48=182682655845555 :=
  step p187k40 (by decide +kernel : part f187 128 40 8=65674484295774)

private theorem p187k56 : fixed f187 128 56=252958100660602 :=
  step p187k48 (by decide +kernel : part f187 128 48 8=70275444815047)

private theorem p187k64 : fixed f187 128 64=325194952013731 :=
  step p187k56 (by decide +kernel : part f187 128 56 8=72236851353129)

private theorem p187k72 : fixed f187 128 72=402083079098742 :=
  step p187k64 (by decide +kernel : part f187 128 64 8=76888127085011)

private theorem p187k80 : fixed f187 128 80=494419282977007 :=
  step p187k72 (by decide +kernel : part f187 128 72 8=92336203878265)

private theorem p187k88 : fixed f187 128 88=584533014373114 :=
  step p187k80 (by decide +kernel : part f187 128 80 8=90113731396107)

private theorem p187k96 : fixed f187 128 96=670317321509671 :=
  step p187k88 (by decide +kernel : part f187 128 88 8=85784307136557)

private theorem p187k104 : fixed f187 128 104=809944288647339 :=
  step p187k96 (by decide +kernel : part f187 128 96 8=139626967137668)

private theorem p187k107 : fixed f187 128 107=893842157308690 :=
  step p187k104 (by decide +kernel : part f187 128 104 3=83897868661351)

theorem n187 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨299,306⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ ⟨.gaussian,128,107,0,(107/125),(2341/10000),0,1⟩ :=
  of_fixed p187k107 (by decide +kernel)

private def f189 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(29/80)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p189k8 : fixed f189 192 8=403994871470 :=
  step (rfl : fixed f189 192 0=0) (by decide +kernel : part f189 192 0 8=403994871470)

private theorem p189k16 : fixed f189 192 16=6171097564646 :=
  step p189k8 (by decide +kernel : part f189 192 8 8=5767102693176)

private theorem p189k24 : fixed f189 192 24=28922012598430 :=
  step p189k16 (by decide +kernel : part f189 192 16 8=22750915033784)

private theorem p189k32 : fixed f189 192 32=82283680993744 :=
  step p189k24 (by decide +kernel : part f189 192 24 8=53361668395314)

private theorem p189k40 : fixed f189 192 40=176480314793906 :=
  step p189k32 (by decide +kernel : part f189 192 32 8=94196633800162)

private theorem p189k48 : fixed f189 192 48=315107442072898 :=
  step p189k40 (by decide +kernel : part f189 192 40 8=138627127278992)

private theorem p189k56 : fixed f189 192 56=495066130054679 :=
  step p189k48 (by decide +kernel : part f189 192 48 8=179958687981781)

private theorem p189k64 : fixed f189 192 64=708948398498714 :=
  step p189k56 (by decide +kernel : part f189 192 56 8=213882268444035)

private theorem p189k72 : fixed f189 192 72=948352831647206 :=
  step p189k64 (by decide +kernel : part f189 192 64 8=239404433148492)

private theorem p189k80 : fixed f189 192 80=1206846370706363 :=
  step p189k72 (by decide +kernel : part f189 192 72 8=258493539059157)

private theorem p189k88 : fixed f189 192 88=1481822440159011 :=
  step p189k80 (by decide +kernel : part f189 192 80 8=274976069452648)

private theorem p189k96 : fixed f189 192 96=1773178581754167 :=
  step p189k88 (by decide +kernel : part f189 192 88 8=291356141595156)

private theorem p189k104 : fixed f189 192 104=2085439561604658 :=
  step p189k96 (by decide +kernel : part f189 192 96 8=312260979850491)

private theorem p189k112 : fixed f189 192 112=2427876856871002 :=
  step p189k104 (by decide +kernel : part f189 192 104 8=342437295266344)

private theorem p189k120 : fixed f189 192 120=2814567764156890 :=
  step p189k112 (by decide +kernel : part f189 192 112 8=386690907285888)

private theorem p189k128 : fixed f189 192 128=3149299053598604 :=
  step p189k120 (by decide +kernel : part f189 192 120 8=334731289441714)

private theorem p189k136 : fixed f189 192 136=3386745582490435 :=
  step p189k128 (by decide +kernel : part f189 192 128 8=237446528891831)

private theorem p189k144 : fixed f189 192 144=3676106526386990 :=
  step p189k136 (by decide +kernel : part f189 192 136 8=289360943896555)

private theorem p189k152 : fixed f189 192 152=4074272418017642 :=
  step p189k144 (by decide +kernel : part f189 192 144 8=398165891630652)

private theorem p189k160 : fixed f189 192 160=4614062026861150 :=
  step p189k152 (by decide +kernel : part f189 192 152 8=539789608843508)

private theorem p189k161 : fixed f189 192 161=4684357357160902 :=
  step p189k160 (by decide +kernel : part f189 192 160 1=70295330299752)

theorem n189 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(29/80)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,192,161,0,(421/500),(2387/10000),0,1⟩ :=
  of_fixed p189k161 (by decide +kernel)

private def f190 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(29/80),(3/8)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p190k8 : fixed f190 192 8=403789208527 :=
  step (rfl : fixed f190 192 0=0) (by decide +kernel : part f190 192 0 8=403789208527)

private theorem p190k16 : fixed f190 192 16=6157358621786 :=
  step p190k8 (by decide +kernel : part f190 192 8 8=5753569413259)

private theorem p190k24 : fixed f190 192 24=28775014123325 :=
  step p190k16 (by decide +kernel : part f190 192 16 8=22617655501539)

private theorem p190k32 : fixed f190 192 32=81542923785939 :=
  step p190k24 (by decide +kernel : part f190 192 24 8=52767909662614)

private theorem p190k40 : fixed f190 192 40=174029765491847 :=
  step p190k32 (by decide +kernel : part f190 192 32 8=92486841705908)

private theorem p190k48 : fixed f190 192 48=308929738338038 :=
  step p190k40 (by decide +kernel : part f190 192 40 8=134899972846191)

private theorem p190k56 : fixed f190 192 56=482177893570494 :=
  step p190k48 (by decide +kernel : part f190 192 48 8=173248155232456)

private theorem p190k64 : fixed f190 192 64=685512867355115 :=
  step p190k56 (by decide +kernel : part f190 192 56 8=203334973784621)

private theorem p190k72 : fixed f190 192 72=909859151999757 :=
  step p190k64 (by decide +kernel : part f190 192 64 8=224346284644642)

private theorem p190k80 : fixed f190 192 80=1148196409743235 :=
  step p190k72 (by decide +kernel : part f190 192 72 8=238337257743478)

private theorem p190k88 : fixed f190 192 88=1397412652645196 :=
  step p190k80 (by decide +kernel : part f190 192 80 8=249216242901961)

private theorem p190k96 : fixed f190 192 96=1659427836038020 :=
  step p190k88 (by decide +kernel : part f190 192 88 8=262015183392824)

private theorem p190k104 : fixed f190 192 104=1942391450670688 :=
  step p190k96 (by decide +kernel : part f190 192 96 8=282963614632668)

private theorem p190k112 : fixed f190 192 112=2263263971434074 :=
  step p190k104 (by decide +kernel : part f190 192 104 8=320872520763386)

private theorem p190k120 : fixed f190 192 120=2644406407907205 :=
  step p190k112 (by decide +kernel : part f190 192 112 8=381142436473131)

private theorem p190k128 : fixed f190 192 128=2979137697348919 :=
  step p190k120 (by decide +kernel : part f190 192 120 8=334731289441714)

private theorem p190k136 : fixed f190 192 136=3216584226240750 :=
  step p190k128 (by decide +kernel : part f190 192 128 8=237446528891831)

private theorem p190k144 : fixed f190 192 144=3505945170137305 :=
  step p190k136 (by decide +kernel : part f190 192 136 8=289360943896555)

private theorem p190k152 : fixed f190 192 152=3904111061767957 :=
  step p190k144 (by decide +kernel : part f190 192 144 8=398165891630652)

private theorem p190k160 : fixed f190 192 160=4522916015620029 :=
  step p190k152 (by decide +kernel : part f190 192 152 8=618804953852072)

private theorem p190k161 : fixed f190 192 161=4616445986853645 :=
  step p190k160 (by decide +kernel : part f190 192 160 1=93529971233616)

theorem n190 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(29/80),(3/8)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,192,161,0,(107/125),(2341/10000),0,1⟩ :=
  of_fixed p190k161 (by decide +kernel)

private def f192 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨306,312⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p192k8 : fixed f192 128 8=396827510217 :=
  step (rfl : fixed f192 128 0=0) (by decide +kernel : part f192 128 0 8=396827510217)

private theorem p192k16 : fixed f192 128 16=5714110876687 :=
  step p192k8 (by decide +kernel : part f192 128 8 8=5317283366470)

private theorem p192k24 : fixed f192 128 24=24367851915459 :=
  step p192k16 (by decide +kernel : part f192 128 16 8=18653741038772)

private theorem p192k32 : fixed f192 128 32=61428806412120 :=
  step p192k24 (by decide +kernel : part f192 128 24 8=37060954496661)

private theorem p192k40 : fixed f192 128 40=114939775024629 :=
  step p192k32 (by decide +kernel : part f192 128 32 8=53510968612509)

private theorem p192k48 : fixed f192 128 48=178391360868993 :=
  step p192k40 (by decide +kernel : part f192 128 40 8=63451585844364)

private theorem p192k56 : fixed f192 128 56=245576816715494 :=
  step p192k48 (by decide +kernel : part f192 128 48 8=67185455846501)

private theorem p192k64 : fixed f192 128 64=313954404447467 :=
  step p192k56 (by decide +kernel : part f192 128 56 8=68377587731973)

private theorem p192k72 : fixed f192 128 72=386155069515009 :=
  step p192k64 (by decide +kernel : part f192 128 64 8=72200665067542)

private theorem p192k80 : fixed f192 128 80=472490024304529 :=
  step p192k72 (by decide +kernel : part f192 128 72 8=86334954789520)

private theorem p192k88 : fixed f192 128 88=556114234665146 :=
  step p192k80 (by decide +kernel : part f192 128 80 8=83624210360617)

private theorem p192k96 : fixed f192 128 96=634980786363968 :=
  step p192k88 (by decide +kernel : part f192 128 88 8=78866551698822)

private theorem p192k104 : fixed f192 128 104=763932381973287 :=
  step p192k96 (by decide +kernel : part f192 128 96 8=128951595609319)

private theorem p192k105 : fixed f192 128 105=787255676608653 :=
  step p192k104 (by decide +kernel : part f192 128 104 1=23323294635366)

theorem n192 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨306,312⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ ⟨.gaussian,128,105,0,(107/125),(2343/10000),0,1⟩ :=
  of_fixed p192k105 (by decide +kernel)

private def f194 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(29/80)⟩,⟨306,312⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p194k8 : fixed f194 128 8=396843796552 :=
  step (rfl : fixed f194 128 0=0) (by decide +kernel : part f194 128 0 8=396843796552)

private theorem p194k16 : fixed f194 128 16=5717666305344 :=
  step p194k8 (by decide +kernel : part f194 128 8 8=5320822508792)

private theorem p194k24 : fixed f194 128 24=24441091734681 :=
  step p194k16 (by decide +kernel : part f194 128 16 8=18723425429337)

private theorem p194k32 : fixed f194 128 32=61972894733489 :=
  step p194k24 (by decide +kernel : part f194 128 24 8=37531802998808)

private theorem p194k40 : fixed f194 128 40=117217565773835 :=
  step p194k32 (by decide +kernel : part f194 128 32 8=55244671040346)

private theorem p194k48 : fixed f194 128 48=185028474768972 :=
  step p194k40 (by decide +kernel : part f194 128 40 8=67810908995137)

private theorem p194k56 : fixed f194 128 56=260819109680994 :=
  step p194k48 (by decide +kernel : part f194 128 48 8=75790634912022)

private theorem p194k64 : fixed f194 128 64=343804474451895 :=
  step p194k56 (by decide +kernel : part f194 128 56 8=82985364770901)

private theorem p194k72 : fixed f194 128 72=436273163836891 :=
  step p194k64 (by decide +kernel : part f194 128 64 8=92468689384996)

private theorem p194k80 : fixed f194 128 80=545083512298766 :=
  step p194k72 (by decide +kernel : part f194 128 72 8=108810348461875)

private theorem p194k88 : fixed f194 128 88=630352657696310 :=
  step p194k80 (by decide +kernel : part f194 128 80 8=85269145397544)

private theorem p194k96 : fixed f194 128 96=709219209395132 :=
  step p194k88 (by decide +kernel : part f194 128 88 8=78866551698822)

private theorem p194k104 : fixed f194 128 104=836845891703001 :=
  step p194k96 (by decide +kernel : part f194 128 96 8=127626682307869)

private theorem p194k107 : fixed f194 128 107=897619006577223 :=
  step p194k104 (by decide +kernel : part f194 128 104 3=60773114874222)

theorem n194 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(29/80)⟩,⟨306,312⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,128,107,0,(421/500),(2389/10000),0,1⟩ :=
  of_fixed p194k107 (by decide +kernel)

end Borcea.HighDrift.Light.L299
