import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f207 : Frame := frame ((⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(29/80),(3/8)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p207k8 : fixed f207 128 8=396183567957 :=
  step (rfl : fixed f207 128 0=0) (by decide +kernel : part f207 128 0 8=396183567957)

private theorem p207k16 : fixed f207 128 16=5676845359561 :=
  step p207k8 (by decide +kernel : part f207 128 8 8=5280661791604)

private theorem p207k24 : fixed f207 128 24=24050943964692 :=
  step p207k16 (by decide +kernel : part f207 128 16 8=18374098605131)

private theorem p207k32 : fixed f207 128 32=60272284039003 :=
  step p207k24 (by decide +kernel : part f207 128 24 8=36221340074311)

private theorem p207k40 : fixed f207 128 40=112433707299252 :=
  step p207k32 (by decide +kernel : part f207 128 32 8=52161423260249)

private theorem p207k48 : fixed f207 128 48=174775667092222 :=
  step p207k40 (by decide +kernel : part f207 128 40 8=62341959792970)

private theorem p207k56 : fixed f207 128 56=242334420168299 :=
  step p207k48 (by decide +kernel : part f207 128 48 8=67558753076077)

private theorem p207k64 : fixed f207 128 64=313972805661774 :=
  step p207k56 (by decide +kernel : part f207 128 56 8=71638385493475)

private theorem p207k72 : fixed f207 128 72=394053359028589 :=
  step p207k64 (by decide +kernel : part f207 128 64 8=80080553366815)

private theorem p207k80 : fixed f207 128 80=495837124168357 :=
  step p207k72 (by decide +kernel : part f207 128 72 8=101783765139768)

private theorem p207k88 : fixed f207 128 88=578214692278024 :=
  step p207k80 (by decide +kernel : part f207 128 80 8=82377568109667)

private theorem p207k96 : fixed f207 128 96=654668823953196 :=
  step p207k88 (by decide +kernel : part f207 128 88 8=76454131675172)

private theorem p207k104 : fixed f207 128 104=780066304104700 :=
  step p207k96 (by decide +kernel : part f207 128 96 8=125397480151504)

private theorem p207k107 : fixed f207 128 107=855361353353608 :=
  step p207k104 (by decide +kernel : part f207 128 104 3=75295049248908)

theorem n207 : priced ⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(29/80),(3/8)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,128,107,0,(107/125),(2387/10000),0,1⟩ :=
  of_fixed p207k107 (by decide +kernel)

private def f208 : Frame := frame ((⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨306,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p208k8 : fixed f208 128 8=396346967899 :=
  step (rfl : fixed f208 128 0=0) (by decide +kernel : part f208 128 0 8=396346967899)

private theorem p208k16 : fixed f208 128 16=5687247809868 :=
  step p208k8 (by decide +kernel : part f208 128 8 8=5290900841969)

private theorem p208k24 : fixed f208 128 24=24154399046576 :=
  step p208k16 (by decide +kernel : part f208 128 16 8=18467151236708)

private theorem p208k32 : fixed f208 128 32=60747113978523 :=
  step p208k24 (by decide +kernel : part f208 128 24 8=36592714931947)

private theorem p208k40 : fixed f208 128 40=113853906998036 :=
  step p208k32 (by decide +kernel : part f208 128 32 8=53106793019513)

private theorem p208k48 : fixed f208 128 48=178035896537108 :=
  step p208k40 (by decide +kernel : part f208 128 40 8=64181989539072)

private theorem p208k56 : fixed f208 128 56=248672425149088 :=
  step p208k48 (by decide +kernel : part f208 128 48 8=70636528611980)

private theorem p208k64 : fixed f208 128 64=325163078983970 :=
  step p208k56 (by decide +kernel : part f208 128 56 8=76490653834882)

private theorem p208k72 : fixed f208 128 72=413089625333596 :=
  step p208k64 (by decide +kernel : part f208 128 64 8=87926546349626)

private theorem p208k80 : fixed f208 128 80=521594595913300 :=
  step p208k72 (by decide +kernel : part f208 128 72 8=108504970579704)

private theorem p208k88 : fixed f208 128 88=597889463731668 :=
  step p208k80 (by decide +kernel : part f208 128 80 8=76294867818368)

private theorem p208k96 : fixed f208 128 96=667981694043302 :=
  step p208k88 (by decide +kernel : part f208 128 88 8=70092230311634)

private theorem p208k104 : fixed f208 128 104=783486168264948 :=
  step p208k96 (by decide +kernel : part f208 128 96 8=115504474221646)

private theorem p208k108 : fixed f208 128 108=883424841583636 :=
  step p208k104 (by decide +kernel : part f208 128 104 4=99938673318688)

theorem n208 : priced ⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨306,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,108,0,(107/125),(2389/10000),0,1⟩ :=
  of_fixed p208k108 (by decide +kernel)

private def f209 : Frame := frame ((⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p209k8 : fixed f209 128 8=395710124243 :=
  step (rfl : fixed f209 128 0=0) (by decide +kernel : part f209 128 0 8=395710124243)

private theorem p209k16 : fixed f209 128 16=5647734045889 :=
  step p209k8 (by decide +kernel : part f209 128 8 8=5252023921646)

private theorem p209k24 : fixed f209 128 24=23773715667030 :=
  step p209k16 (by decide +kernel : part f209 128 16 8=18125981621141)

private theorem p209k32 : fixed f209 128 32=59068459323467 :=
  step p209k24 (by decide +kernel : part f209 128 24 8=35294743656437)

private theorem p209k40 : fixed f209 128 40=109061700755845 :=
  step p209k32 (by decide +kernel : part f209 128 32 8=49993241432378)

private theorem p209k48 : fixed f209 128 48=167582215696375 :=
  step p209k40 (by decide +kernel : part f209 128 40 8=58520514940530)

private theorem p209k56 : fixed f209 128 56=229426749147084 :=
  step p209k48 (by decide +kernel : part f209 128 48 8=61844533450709)

private theorem p209k64 : fixed f209 128 64=293099632178682 :=
  step p209k56 (by decide +kernel : part f209 128 56 8=63672883031598)

private theorem p209k72 : fixed f209 128 72=361898722202816 :=
  step p209k64 (by decide +kernel : part f209 128 64 8=68799090024134)

private theorem p209k80 : fixed f209 128 80=446219025183321 :=
  step p209k72 (by decide +kernel : part f209 128 72 8=84320302980505)

private theorem p209k88 : fixed f209 128 88=527210228028613 :=
  step p209k80 (by decide +kernel : part f209 128 80 8=80991202845292)

private theorem p209k96 : fixed f209 128 96=603664359703785 :=
  step p209k88 (by decide +kernel : part f209 128 88 8=76454131675172)

private theorem p209k104 : fixed f209 128 104=729061839855289 :=
  step p209k96 (by decide +kernel : part f209 128 96 8=125397480151504)

private theorem p209k106 : fixed f209 128 106=777028156269937 :=
  step p209k104 (by decide +kernel : part f209 128 104 2=47966316414648)

theorem n209 : priced ⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,106,0,(221/250),(2293/10000),0,1⟩ :=
  of_fixed p209k106 (by decide +kernel)

private def f212 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(7/20),(2/5)⟩,⟨312,325⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p212k8 : fixed f212 128 8=396641536633 :=
  step (rfl : fixed f212 128 0=0) (by decide +kernel : part f212 128 0 8=396641536633)

private theorem p212k16 : fixed f212 128 16=5705324404522 :=
  step p212k8 (by decide +kernel : part f212 128 8 8=5308682867889)

private theorem p212k24 : fixed f212 128 24=24324470546074 :=
  step p212k16 (by decide +kernel : part f212 128 16 8=18619146141552)

private theorem p212k32 : fixed f212 128 32=61472717302200 :=
  step p212k24 (by decide +kernel : part f212 128 24 8=37148246756126)

private theorem p212k40 : fixed f212 128 40=115840023439017 :=
  step p212k32 (by decide +kernel : part f212 128 32 8=54367306136817)

private theorem p212k48 : fixed f212 128 48=182153233817650 :=
  step p212k40 (by decide +kernel : part f212 128 40 8=66313210378633)

private theorem p212k56 : fixed f212 128 56=255803440943079 :=
  step p212k48 (by decide +kernel : part f212 128 48 8=73650207125429)

private theorem p212k64 : fixed f212 128 64=336191084650126 :=
  step p212k56 (by decide +kernel : part f212 128 56 8=80387643707047)

private theorem p212k72 : fixed f212 128 72=429096096551431 :=
  step p212k64 (by decide +kernel : part f212 128 64 8=92905011901305)

private theorem p212k80 : fixed f212 128 80=548424081815011 :=
  step p212k72 (by decide +kernel : part f212 128 72 8=119327985263580)

private theorem p212k88 : fixed f212 128 88=629515675970984 :=
  step p212k80 (by decide +kernel : part f212 128 80 8=81091594155973)

private theorem p212k96 : fixed f212 128 96=704012463711810 :=
  step p212k88 (by decide +kernel : part f212 128 88 8=74496787740826)

private theorem p212k103 : fixed f212 128 103=806102462679955 :=
  step p212k96 (by decide +kernel : part f212 128 96 7=102089998968145)

theorem n212 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(7/20),(2/5)⟩,⟨312,325⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,103,0,(883/1000),(2257/10000),0,1⟩ :=
  of_fixed p212k103 (by decide +kernel)

private def f215 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨312,325⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p215k8 : fixed f215 128 8=396572313418 :=
  step (rfl : fixed f215 128 0=0) (by decide +kernel : part f215 128 0 8=396572313418)

private theorem p215k16 : fixed f215 128 16=5698467326365 :=
  step p215k8 (by decide +kernel : part f215 128 8 8=5301895012947)

private theorem p215k24 : fixed f215 128 24=24219667964945 :=
  step p215k16 (by decide +kernel : part f215 128 16 8=18521200638580)

private theorem p215k32 : fixed f215 128 32=60793771821006 :=
  step p215k24 (by decide +kernel : part f215 128 24 8=36574103856061)

private theorem p215k40 : fixed f215 128 40=113200840538147 :=
  step p215k32 (by decide +kernel : part f215 128 32 8=52407068717141)

private theorem p215k48 : fixed f215 128 48=174807648499369 :=
  step p215k40 (by decide +kernel : part f215 128 40 8=61606807961222)

private theorem p215k56 : fixed f215 128 56=239453402000112 :=
  step p215k48 (by decide +kernel : part f215 128 48 8=64645753500743)

private theorem p215k64 : fixed f215 128 64=304688320883596 :=
  step p215k56 (by decide +kernel : part f215 128 56 8=65234918883484)

private theorem p215k72 : fixed f215 128 72=373099508159387 :=
  step p215k64 (by decide +kernel : part f215 128 64 8=68411187275791)

private theorem p215k80 : fixed f215 128 80=454602304570382 :=
  step p215k72 (by decide +kernel : part f215 128 72 8=81502796410995)

private theorem p215k88 : fixed f215 128 88=533040054848893 :=
  step p215k80 (by decide +kernel : part f215 128 80 8=78437750278511)

private theorem p215k96 : fixed f215 128 96=606423288550681 :=
  step p215k88 (by decide +kernel : part f215 128 88 8=73383233701788)

private theorem p215k104 : fixed f215 128 104=726877697273069 :=
  step p215k96 (by decide +kernel : part f215 128 96 8=120454408722388)

private theorem p215k105 : fixed f215 128 105=748752293994750 :=
  step p215k104 (by decide +kernel : part f215 128 104 1=21874596721681)

theorem n215 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨312,325⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ ⟨.gaussian,128,105,0,(107/125),(293/1250),0,1⟩ :=
  of_fixed p215k105 (by decide +kernel)

private def f216 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨312,325⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p216k8 : fixed f216 128 8=396588381198 :=
  step (rfl : fixed f216 128 0=0) (by decide +kernel : part f216 128 0 8=396588381198)

private theorem p216k16 : fixed f216 128 16=5702072471423 :=
  step p216k8 (by decide +kernel : part f216 128 8 8=5305484090225)

private theorem p216k24 : fixed f216 128 24=24293747628999 :=
  step p216k16 (by decide +kernel : part f216 128 16 8=18591675157576)

private theorem p216k32 : fixed f216 128 32=61341395296474 :=
  step p216k24 (by decide +kernel : part f216 128 24 8=37047647667475)

private theorem p216k40 : fixed f216 128 40=115479096283963 :=
  step p216k32 (by decide +kernel : part f216 128 32 8=54137700987489)

private theorem p216k48 : fixed f216 128 48=181401896836637 :=
  step p216k40 (by decide +kernel : part f216 128 40 8=65922800552674)

private theorem p216k56 : fixed f216 128 56=254496516160350 :=
  step p216k48 (by decide +kernel : part f216 128 48 8=73094619323713)

private theorem p216k64 : fixed f216 128 64=334160309476590 :=
  step p216k56 (by decide +kernel : part f216 128 56 8=79663793316240)

private theorem p216k72 : fixed f216 128 72=425923003563118 :=
  step p216k64 (by decide +kernel : part f216 128 64 8=91762694086528)

private theorem p216k80 : fixed f216 128 80=537420165234534 :=
  step p216k72 (by decide +kernel : part f216 128 72 8=111497161671416)

private theorem p216k88 : fixed f216 128 88=617442673689774 :=
  step p216k80 (by decide +kernel : part f216 128 80 8=80022508455240)

private theorem p216k96 : fixed f216 128 96=690825907391562 :=
  step p216k88 (by decide +kernel : part f216 128 88 8=73383233701788)

private theorem p216k104 : fixed f216 128 104=811280316113950 :=
  step p216k96 (by decide +kernel : part f216 128 96 8=120454408722388)

private theorem p216k108 : fixed f216 128 108=909184144007640 :=
  step p216k104 (by decide +kernel : part f216 128 104 4=97903827893690)

theorem n216 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨312,325⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,128,108,0,(107/125),(293/1250),0,1⟩ :=
  of_fixed p216k108 (by decide +kernel)

private def f217 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨312,325⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p217k8 : fixed f217 128 8=395639920309 :=
  step (rfl : fixed f217 128 0=0) (by decide +kernel : part f217 128 0 8=395639920309)

private theorem p217k16 : fixed f217 128 16=5643468388958 :=
  step p217k8 (by decide +kernel : part f217 128 8 8=5247828468649)

private theorem p217k24 : fixed f217 128 24=23734089920104 :=
  step p217k16 (by decide +kernel : part f217 128 16 8=18090621531146)

private theorem p217k32 : fixed f217 128 32=58901722104362 :=
  step p217k24 (by decide +kernel : part f217 128 24 8=35167632184258)

private theorem p217k40 : fixed f217 128 40=108612382281197 :=
  step p217k32 (by decide +kernel : part f217 128 32 8=49710660176835)

private theorem p217k48 : fixed f217 128 48=166666161343372 :=
  step p217k40 (by decide +kernel : part f217 128 40 8=58053779062175)

private theorem p217k56 : fixed f217 128 56=227867062567761 :=
  step p217k48 (by decide +kernel : part f217 128 48 8=61200901224389)

private theorem p217k64 : fixed f217 128 64=290728591585860 :=
  step p217k56 (by decide +kernel : part f217 128 56 8=62861529018099)

private theorem p217k72 : fixed f217 128 72=358512815261132 :=
  step p217k64 (by decide +kernel : part f217 128 64 8=67784223675272)

private theorem p217k80 : fixed f217 128 80=441471433158118 :=
  step p217k72 (by decide +kernel : part f217 128 72 8=82958617896986)

private theorem p217k88 : fixed f217 128 88=520224570448569 :=
  step p217k80 (by decide +kernel : part f217 128 80 8=78753137290451)

private theorem p217k96 : fixed f217 128 96=593607804150357 :=
  step p217k88 (by decide +kernel : part f217 128 88 8=73383233701788)

private theorem p217k104 : fixed f217 128 104=714062212872745 :=
  step p217k96 (by decide +kernel : part f217 128 96 8=120454408722388)

private theorem p217k105 : fixed f217 128 105=735936809594426 :=
  step p217k104 (by decide +kernel : part f217 128 104 1=21874596721681)

theorem n217 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨312,325⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,105,0,(221/250),(2251/10000),0,1⟩ :=
  of_fixed p217k105 (by decide +kernel)

end Borcea.HighDrift.Light.L299
