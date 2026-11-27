import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.R500

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4180 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (25021413811) 20000000), (Rat.mk' (10125) 4), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4180_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4180 := by decide +kernel

private theorem p4180k8 : fixed f4180 128 8=169262486416 :=
  step (rfl : fixed f4180 128 0=0) (by decide +kernel : part f4180 128 0 8=169262486416)

private theorem p4180k16 : fixed f4180 128 16=357276662211 :=
  step p4180k8 (by decide +kernel : part f4180 128 8 8=188014175795)

private theorem p4180k24 : fixed f4180 128 24=362121695090 :=
  step p4180k16 (by decide +kernel : part f4180 128 16 8=4845032879)

private theorem p4180k32 : fixed f4180 128 32=362128007741 :=
  step p4180k24 (by decide +kernel : part f4180 128 24 8=6312651)

private theorem p4180k40 : fixed f4180 128 40=362131030589 :=
  step p4180k32 (by decide +kernel : part f4180 128 32 8=3022848)

private theorem p4180k48 : fixed f4180 128 48=362136527421 :=
  step p4180k40 (by decide +kernel : part f4180 128 40 8=5496832)

private theorem p4180k56 : fixed f4180 128 56=362145579581 :=
  step p4180k48 (by decide +kernel : part f4180 128 48 8=9052160)

private theorem p4180k64 : fixed f4180 128 64=362163282237 :=
  step p4180k56 (by decide +kernel : part f4180 128 56 8=17702656)

private theorem p4180k72 : fixed f4180 128 72=362193572157 :=
  step p4180k64 (by decide +kernel : part f4180 128 64 8=30289920)

private theorem p4180k80 : fixed f4180 128 80=362235830589 :=
  step p4180k72 (by decide +kernel : part f4180 128 72 8=42258432)

private theorem p4180k88 : fixed f4180 128 88=362292859197 :=
  step p4180k80 (by decide +kernel : part f4180 128 80 8=57028608)

private theorem p4180k96 : fixed f4180 128 96=362367754557 :=
  step p4180k88 (by decide +kernel : part f4180 128 88 8=74895360)

private theorem p4180k104 : fixed f4180 128 104=362463908157 :=
  step p4180k96 (by decide +kernel : part f4180 128 96 8=96153600)

private theorem p4180k112 : fixed f4180 128 112=362585006397 :=
  step p4180k104 (by decide +kernel : part f4180 128 104 8=121098240)

private theorem p4180k120 : fixed f4180 128 120=362735030589 :=
  step p4180k112 (by decide +kernel : part f4180 128 112 8=150024192)

private theorem p4180k126 : fixed f4180 128 126=9948278932560 :=
  step p4180k120 (by decide +kernel : part f4180 128 120 6=9585543901971)

theorem n4180 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,126,0,(949/1000),(2193/5000),0,1⟩ :=
  of_cached_fixed f4180_eq p4180k126 (by decide +kernel)

private def f4185 : Frame := ⟨(Rat.mk' (1613) 800), (Rat.mk' (7481402729489) 8000000000), (Rat.mk' (18212383) 12800), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4185_eq : frame ((⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4185 := by decide +kernel

private theorem p4185k8 : fixed f4185 128 8=174525394020 :=
  step (rfl : fixed f4185 128 0=0) (by decide +kernel : part f4185 128 0 8=174525394020)

private theorem p4185k16 : fixed f4185 128 16=382153325950 :=
  step p4185k8 (by decide +kernel : part f4185 128 8 8=207627931930)

private theorem p4185k24 : fixed f4185 128 24=388295480148 :=
  step p4185k16 (by decide +kernel : part f4185 128 16 8=6142154198)

private theorem p4185k32 : fixed f4185 128 32=388304211026 :=
  step p4185k24 (by decide +kernel : part f4185 128 24 8=8730878)

private theorem p4185k40 : fixed f4185 128 40=388307233874 :=
  step p4185k32 (by decide +kernel : part f4185 128 32 8=3022848)

private theorem p4185k48 : fixed f4185 128 48=388312730706 :=
  step p4185k40 (by decide +kernel : part f4185 128 40 8=5496832)

private theorem p4185k56 : fixed f4185 128 56=388321782866 :=
  step p4185k48 (by decide +kernel : part f4185 128 48 8=9052160)

private theorem p4185k64 : fixed f4185 128 64=388336692561 :=
  step p4185k56 (by decide +kernel : part f4185 128 56 8=14909695)

private theorem p4185k72 : fixed f4185 128 72=388366982481 :=
  step p4185k64 (by decide +kernel : part f4185 128 64 8=30289920)

private theorem p4185k80 : fixed f4185 128 80=388409240913 :=
  step p4185k72 (by decide +kernel : part f4185 128 72 8=42258432)

private theorem p4185k88 : fixed f4185 128 88=388466269521 :=
  step p4185k80 (by decide +kernel : part f4185 128 80 8=57028608)

private theorem p4185k96 : fixed f4185 128 96=388541164881 :=
  step p4185k88 (by decide +kernel : part f4185 128 88 8=74895360)

private theorem p4185k104 : fixed f4185 128 104=388637318481 :=
  step p4185k96 (by decide +kernel : part f4185 128 96 8=96153600)

private theorem p4185k112 : fixed f4185 128 112=388758416721 :=
  step p4185k104 (by decide +kernel : part f4185 128 104 8=121098240)

private theorem p4185k120 : fixed f4185 128 120=389214594864 :=
  step p4185k112 (by decide +kernel : part f4185 128 112 8=456178143)

private theorem p4185k125 : fixed f4185 128 125=3977356423086 :=
  step p4185k120 (by decide +kernel : part f4185 128 120 5=3588141828222)

theorem n4185 : priced ⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,1,(2193/5000),0,1⟩ :=
  of_cached_fixed f4185_eq p4185k125 (by decide +kernel)

private def f4186 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (38288884054889) 32000000000), (Rat.mk' (14175) 8), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4186_eq : frame ((⟨⟨⟨(1613/800),(9/4)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4186 := by decide +kernel

private theorem p4186k8 : fixed f4186 64 8=19419290509 :=
  step (rfl : fixed f4186 64 0=0) (by decide +kernel : part f4186 64 0 8=19419290509)

private theorem p4186k16 : fixed f4186 64 16=19504536078 :=
  step p4186k8 (by decide +kernel : part f4186 64 8 8=85245569)

private theorem p4186k24 : fixed f4186 64 24=19505068558 :=
  step p4186k16 (by decide +kernel : part f4186 64 16 8=532480)

private theorem p4186k32 : fixed f4186 64 32=19506740734 :=
  step p4186k24 (by decide +kernel : part f4186 64 24 8=1672176)

private theorem p4186k40 : fixed f4186 64 40=19511275006 :=
  step p4186k32 (by decide +kernel : part f4186 64 32 8=4534272)

private theorem p4186k48 : fixed f4186 64 48=19519520254 :=
  step p4186k40 (by decide +kernel : part f4186 64 40 8=8245248)

private theorem p4186k56 : fixed f4186 64 56=19533098494 :=
  step p4186k48 (by decide +kernel : part f4186 64 48 8=13578240)

private theorem p4186k63 : fixed f4186 64 63=1691365201621 :=
  step p4186k56 (by decide +kernel : part f4186 64 56 7=1671832103127)

theorem n4186 : priced ⟨⟨⟨(1613/800),(9/4)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,63,0,1,(4961/10000),0,1⟩ :=
  of_cached_fixed f4186_eq p4186k63 (by decide +kernel)

private def f4188 : Frame := ⟨(Rat.mk' (1613) 800), (Rat.mk' (7481402729489) 8000000000), (Rat.mk' (18212383) 12800), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4188_eq : frame ((⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4188 := by decide +kernel

private theorem p4188k8 : fixed f4188 128 8=159879212146 :=
  step (rfl : fixed f4188 128 0=0) (by decide +kernel : part f4188 128 0 8=159879212146)

private theorem p4188k16 : fixed f4188 128 16=314096166678 :=
  step p4188k8 (by decide +kernel : part f4188 128 8 8=154216954532)

private theorem p4188k24 : fixed f4188 128 24=316827362655 :=
  step p4188k16 (by decide +kernel : part f4188 128 16 8=2731195977)

private theorem p4188k32 : fixed f4188 128 32=316830077708 :=
  step p4188k24 (by decide +kernel : part f4188 128 24 8=2715053)

private theorem p4188k40 : fixed f4188 128 40=316833100556 :=
  step p4188k32 (by decide +kernel : part f4188 128 32 8=3022848)

private theorem p4188k48 : fixed f4188 128 48=316838597388 :=
  step p4188k40 (by decide +kernel : part f4188 128 40 8=5496832)

private theorem p4188k56 : fixed f4188 128 56=316847649548 :=
  step p4188k48 (by decide +kernel : part f4188 128 48 8=9052160)

private theorem p4188k64 : fixed f4188 128 64=316862559243 :=
  step p4188k56 (by decide +kernel : part f4188 128 56 8=14909695)

private theorem p4188k72 : fixed f4188 128 72=316892849163 :=
  step p4188k64 (by decide +kernel : part f4188 128 64 8=30289920)

private theorem p4188k80 : fixed f4188 128 80=316935107595 :=
  step p4188k72 (by decide +kernel : part f4188 128 72 8=42258432)

private theorem p4188k88 : fixed f4188 128 88=316992136203 :=
  step p4188k80 (by decide +kernel : part f4188 128 80 8=57028608)

private theorem p4188k96 : fixed f4188 128 96=317067031563 :=
  step p4188k88 (by decide +kernel : part f4188 128 88 8=74895360)

private theorem p4188k104 : fixed f4188 128 104=317163185163 :=
  step p4188k96 (by decide +kernel : part f4188 128 96 8=96153600)

private theorem p4188k112 : fixed f4188 128 112=317284283403 :=
  step p4188k104 (by decide +kernel : part f4188 128 104 8=121098240)

private theorem p4188k120 : fixed f4188 128 120=317740461546 :=
  step p4188k112 (by decide +kernel : part f4188 128 112 8=456178143)

private theorem p4188k125 : fixed f4188 128 125=3905882289768 :=
  step p4188k120 (by decide +kernel : part f4188 128 120 5=3588141828222)

theorem n4188 : priced ⟨⟨⟨(713/400),(1613/800)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,1,(2193/5000),0,1⟩ :=
  of_cached_fixed f4188_eq p4188k125 (by decide +kernel)

private def f4190 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (175149896677) 160000000), (Rat.mk' (2025) 1), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4190_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4190 := by decide +kernel

private theorem p4190k8 : fixed f4190 128 8=152819417154 :=
  step (rfl : fixed f4190 128 0=0) (by decide +kernel : part f4190 128 0 8=152819417154)

private theorem p4190k16 : fixed f4190 128 16=285792522320 :=
  step p4190k8 (by decide +kernel : part f4190 128 8 8=132973105166)

private theorem p4190k24 : fixed f4190 128 24=287629376097 :=
  step p4190k16 (by decide +kernel : part f4190 128 16 8=1836853777)

private theorem p4190k32 : fixed f4190 128 32=287631287991 :=
  step p4190k24 (by decide +kernel : part f4190 128 24 8=1911894)

private theorem p4190k40 : fixed f4190 128 40=287634310839 :=
  step p4190k32 (by decide +kernel : part f4190 128 32 8=3022848)

private theorem p4190k48 : fixed f4190 128 48=287639807671 :=
  step p4190k40 (by decide +kernel : part f4190 128 40 8=5496832)

private theorem p4190k56 : fixed f4190 128 56=287648859831 :=
  step p4190k48 (by decide +kernel : part f4190 128 48 8=9052160)

private theorem p4190k64 : fixed f4190 128 64=287666562487 :=
  step p4190k56 (by decide +kernel : part f4190 128 56 8=17702656)

private theorem p4190k72 : fixed f4190 128 72=287696852407 :=
  step p4190k64 (by decide +kernel : part f4190 128 64 8=30289920)

private theorem p4190k80 : fixed f4190 128 80=287739110839 :=
  step p4190k72 (by decide +kernel : part f4190 128 72 8=42258432)

private theorem p4190k88 : fixed f4190 128 88=287796139447 :=
  step p4190k80 (by decide +kernel : part f4190 128 80 8=57028608)

private theorem p4190k96 : fixed f4190 128 96=287871034807 :=
  step p4190k88 (by decide +kernel : part f4190 128 88 8=74895360)

private theorem p4190k104 : fixed f4190 128 104=287967188407 :=
  step p4190k96 (by decide +kernel : part f4190 128 96 8=96153600)

private theorem p4190k112 : fixed f4190 128 112=288088286647 :=
  step p4190k104 (by decide +kernel : part f4190 128 104 8=121098240)

private theorem p4190k120 : fixed f4190 128 120=288299745550 :=
  step p4190k112 (by decide +kernel : part f4190 128 112 8=211458903)

private theorem p4190k126 : fixed f4190 128 126=20122100928535 :=
  step p4190k120 (by decide +kernel : part f4190 128 120 6=19833801182985)

theorem n4190 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,126,0,1,(2193/5000),0,1⟩ :=
  of_cached_fixed f4190_eq p4190k126 (by decide +kernel)

private def f4191 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (25021413811) 20000000), (Rat.mk' (10125) 4), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4191_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4191 := by decide +kernel

private theorem p4191k8 : fixed f4191 128 8=134601178304 :=
  step (rfl : fixed f4191 128 0=0) (by decide +kernel : part f4191 128 0 8=134601178304)

private theorem p4191k16 : fixed f4191 128 16=222550732715 :=
  step p4191k8 (by decide +kernel : part f4191 128 8 8=87949554411)

private theorem p4191k24 : fixed f4191 128 24=223125124352 :=
  step p4191k16 (by decide +kernel : part f4191 128 16 8=574391637)

private theorem p4191k32 : fixed f4191 128 32=223126557952 :=
  step p4191k24 (by decide +kernel : part f4191 128 24 8=1433600)

private theorem p4191k40 : fixed f4191 128 40=223129580800 :=
  step p4191k32 (by decide +kernel : part f4191 128 32 8=3022848)

private theorem p4191k48 : fixed f4191 128 48=223135077632 :=
  step p4191k40 (by decide +kernel : part f4191 128 40 8=5496832)

private theorem p4191k56 : fixed f4191 128 56=223144129792 :=
  step p4191k48 (by decide +kernel : part f4191 128 48 8=9052160)

private theorem p4191k64 : fixed f4191 128 64=223161832448 :=
  step p4191k56 (by decide +kernel : part f4191 128 56 8=17702656)

private theorem p4191k72 : fixed f4191 128 72=223192122368 :=
  step p4191k64 (by decide +kernel : part f4191 128 64 8=30289920)

private theorem p4191k80 : fixed f4191 128 80=223234380800 :=
  step p4191k72 (by decide +kernel : part f4191 128 72 8=42258432)

private theorem p4191k88 : fixed f4191 128 88=223291409408 :=
  step p4191k80 (by decide +kernel : part f4191 128 80 8=57028608)

private theorem p4191k96 : fixed f4191 128 96=223366304768 :=
  step p4191k88 (by decide +kernel : part f4191 128 88 8=74895360)

private theorem p4191k104 : fixed f4191 128 104=223462458368 :=
  step p4191k96 (by decide +kernel : part f4191 128 96 8=96153600)

private theorem p4191k112 : fixed f4191 128 112=223583556608 :=
  step p4191k104 (by decide +kernel : part f4191 128 104 8=121098240)

private theorem p4191k120 : fixed f4191 128 120=223733580800 :=
  step p4191k112 (by decide +kernel : part f4191 128 112 8=150024192)

private theorem p4191k126 : fixed f4191 128 126=9809277482771 :=
  step p4191k120 (by decide +kernel : part f4191 128 120 6=9585543901971)

theorem n4191 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,126,0,1,(2193/5000),0,1⟩ :=
  of_cached_fixed f4191_eq p4191k126 (by decide +kernel)

private def f4195 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (20681531) 80000), (Rat.mk' (4605363) 5120), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4195_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4195 := by decide +kernel

private theorem p4195k8 : fixed f4195 64 8=135599383210 :=
  step (rfl : fixed f4195 64 0=0) (by decide +kernel : part f4195 64 0 8=135599383210)

private theorem p4195k16 : fixed f4195 64 16=229159529750 :=
  step p4195k8 (by decide +kernel : part f4195 64 8 8=93560146540)

private theorem p4195k24 : fixed f4195 64 24=230066668811 :=
  step p4195k16 (by decide +kernel : part f4195 64 16 8=907139061)

private theorem p4195k32 : fixed f4195 64 32=230068404158 :=
  step p4195k24 (by decide +kernel : part f4195 64 24 8=1735347)

private theorem p4195k40 : fixed f4195 64 40=230072307390 :=
  step p4195k32 (by decide +kernel : part f4195 64 32 8=3903232)

private theorem p4195k48 : fixed f4195 64 48=230087063099 :=
  step p4195k40 (by decide +kernel : part f4195 64 40 8=14755709)

private theorem p4195k56 : fixed f4195 64 56=321658813626 :=
  step p4195k48 (by decide +kernel : part f4195 64 48 8=91571750527)

private theorem p4195k59 : fixed f4195 64 59=1223384614896 :=
  step p4195k56 (by decide +kernel : part f4195 64 56 3=901725801270)

theorem n4195 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,1,(1643/10000),0,1⟩ :=
  of_cached_fixed f4195_eq p4195k59 (by decide +kernel)

private def f4196 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (459001179) 1280000), (Rat.mk' (1525107) 1280), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4196_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4196 := by decide +kernel

private theorem p4196k8 : fixed f4196 32 8=10464764445 :=
  step (rfl : fixed f4196 32 0=0) (by decide +kernel : part f4196 32 0 8=10464764445)

private theorem p4196k16 : fixed f4196 32 16=10468494366 :=
  step p4196k8 (by decide +kernel : part f4196 32 8 8=3729921)

private theorem p4196k24 : fixed f4196 32 24=10496337722 :=
  step p4196k16 (by decide +kernel : part f4196 32 16 8=27843356)

private theorem p4196k30 : fixed f4196 32 30=98474647367 :=
  step p4196k24 (by decide +kernel : part f4196 32 24 6=87978309645)

theorem n4196 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(387/2000),0,1⟩ :=
  of_cached_fixed f4196_eq p4196k30 (by decide +kernel)

private def f4198 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (62044593) 160000), (Rat.mk' (3558583) 2560), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4198_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4198 := by decide +kernel

private theorem p4198k8 : fixed f4198 32 8=9127601484 :=
  step (rfl : fixed f4198 32 0=0) (by decide +kernel : part f4198 32 0 8=9127601484)

private theorem p4198k16 : fixed f4198 32 16=9129129571 :=
  step p4198k8 (by decide +kernel : part f4198 32 8 8=1528087)

private theorem p4198k24 : fixed f4198 32 24=9139522767 :=
  step p4198k16 (by decide +kernel : part f4198 32 16 8=10393196)

private theorem p4198k30 : fixed f4198 32 30=62263735113 :=
  step p4198k24 (by decide +kernel : part f4198 32 24 6=53124212346)

theorem n4198 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(493/2000),0,1⟩ :=
  of_cached_fixed f4198_eq p4198k30 (by decide +kernel)

private def f4200 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (144770717) 320000), (Rat.mk' (1525107) 1024), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4200_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4200 := by decide +kernel

private theorem p4200k8 : fixed f4200 16 8=860201869 :=
  step (rfl : fixed f4200 16 0=0) (by decide +kernel : part f4200 16 0 8=860201869)

private theorem p4200k15 : fixed f4200 16 15=6193433081 :=
  step p4200k8 (by decide +kernel : part f4200 16 8 7=5333231212)

theorem n4200 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(719/2500),0,1⟩ :=
  of_cached_fixed f4200_eq p4200k15 (by decide +kernel)

private def f4202 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (62044593) 128000), (Rat.mk' (1535121) 1280), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4202_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4202 := by decide +kernel

private theorem p4202k8 : fixed f4202 64 8=61794877894 :=
  step (rfl : fixed f4202 64 0=0) (by decide +kernel : part f4202 64 0 8=61794877894)

private theorem p4202k16 : fixed f4202 64 16=69521867430 :=
  step p4202k8 (by decide +kernel : part f4202 64 8 8=7726989536)

private theorem p4202k24 : fixed f4202 64 24=69522841960 :=
  step p4202k16 (by decide +kernel : part f4202 64 16 8=974530)

private theorem p4202k32 : fixed f4202 64 32=69524275560 :=
  step p4202k24 (by decide +kernel : part f4202 64 24 8=1433600)

private theorem p4202k40 : fixed f4202 64 40=69528178792 :=
  step p4202k32 (by decide +kernel : part f4202 64 32 8=3903232)

private theorem p4202k48 : fixed f4202 64 48=69536424040 :=
  step p4202k40 (by decide +kernel : part f4202 64 40 8=8245248)

private theorem p4202k56 : fixed f4202 64 56=69588333415 :=
  step p4202k48 (by decide +kernel : part f4202 64 48 8=51909375)

private theorem p4202k62 : fixed f4202 64 62=1908959688478 :=
  step p4202k56 (by decide +kernel : part f4202 64 56 6=1839371355063)

theorem n4202 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(1541/5000),0,1⟩ :=
  of_cached_fixed f4202_eq p4202k62 (by decide +kernel)

private def f4203 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (1377003537) 2048000), (Rat.mk' (508369) 320), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4203_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4203 := by decide +kernel

private theorem p4203k8 : fixed f4203 128 8=192142644723 :=
  step (rfl : fixed f4203 128 0=0) (by decide +kernel : part f4203 128 0 8=192142644723)

private theorem p4203k16 : fixed f4203 128 16=480969414011 :=
  step p4203k8 (by decide +kernel : part f4203 128 8 8=288826769288)

private theorem p4203k24 : fixed f4203 128 24=495338320475 :=
  step p4203k16 (by decide +kernel : part f4203 128 16 8=14368906464)

private theorem p4203k32 : fixed f4203 128 32=495379562294 :=
  step p4203k24 (by decide +kernel : part f4203 128 24 8=41241819)

private theorem p4203k40 : fixed f4203 128 40=495382585142 :=
  step p4203k32 (by decide +kernel : part f4203 128 32 8=3022848)

private theorem p4203k48 : fixed f4203 128 48=495388081974 :=
  step p4203k40 (by decide +kernel : part f4203 128 40 8=5496832)

private theorem p4203k56 : fixed f4203 128 56=495397134134 :=
  step p4203k48 (by decide +kernel : part f4203 128 48 8=9052160)

private theorem p4203k64 : fixed f4203 128 64=495411019574 :=
  step p4203k56 (by decide +kernel : part f4203 128 56 8=13885440)

private theorem p4203k72 : fixed f4203 128 72=495437935589 :=
  step p4203k64 (by decide +kernel : part f4203 128 64 8=26916015)

private theorem p4203k80 : fixed f4203 128 80=495480194021 :=
  step p4203k72 (by decide +kernel : part f4203 128 72 8=42258432)

private theorem p4203k88 : fixed f4203 128 88=495537222629 :=
  step p4203k80 (by decide +kernel : part f4203 128 80 8=57028608)

private theorem p4203k96 : fixed f4203 128 96=495612117989 :=
  step p4203k88 (by decide +kernel : part f4203 128 88 8=74895360)

private theorem p4203k104 : fixed f4203 128 104=495708271589 :=
  step p4203k96 (by decide +kernel : part f4203 128 96 8=96153600)

private theorem p4203k112 : fixed f4203 128 112=495829369829 :=
  step p4203k104 (by decide +kernel : part f4203 128 104 8=121098240)

private theorem p4203k120 : fixed f4203 128 120=508240147886 :=
  step p4203k112 (by decide +kernel : part f4203 128 112 8=12410778057)

private theorem p4203k125 : fixed f4203 128 125=17305585172018 :=
  step p4203k120 (by decide +kernel : part f4203 128 120 5=16797345024132)

theorem n4203 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,1,(3629/10000),0,1⟩ :=
  of_cached_fixed f4203_eq p4203k125 (by decide +kernel)

private def f4205 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 320000), (Rat.mk' (30375) 16), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4205_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4205 := by decide +kernel

private theorem p4205k8 : fixed f4205 64 8=64050739479 :=
  step (rfl : fixed f4205 64 0=0) (by decide +kernel : part f4205 64 0 8=64050739479)

private theorem p4205k16 : fixed f4205 64 16=72718431955 :=
  step p4205k8 (by decide +kernel : part f4205 64 8 8=8667692476)

private theorem p4205k24 : fixed f4205 64 24=72719593275 :=
  step p4205k16 (by decide +kernel : part f4205 64 16 8=1161320)

private theorem p4205k32 : fixed f4205 64 32=72721265451 :=
  step p4205k24 (by decide +kernel : part f4205 64 24 8=1672176)

private theorem p4205k40 : fixed f4205 64 40=72729346617 :=
  step p4205k32 (by decide +kernel : part f4205 64 32 8=8081166)

private theorem p4205k48 : fixed f4205 64 48=72790905276 :=
  step p4205k40 (by decide +kernel : part f4205 64 40 8=61558659)

private theorem p4205k56 : fixed f4205 64 56=74711603874 :=
  step p4205k48 (by decide +kernel : part f4205 64 48 8=1920698598)

private theorem p4205k61 : fixed f4205 64 61=1223363235984 :=
  step p4205k56 (by decide +kernel : part f4205 64 56 5=1148651632110)

theorem n4205 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(557/2500),0,1⟩ :=
  of_cached_fixed f4205_eq p4205k61 (by decide +kernel)

private def f4208 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 640000), (Rat.mk' (70875) 32), (Rat.mk' (11) 20), (Rat.mk' (13) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4208_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4208 := by decide +kernel

private theorem p4208k8 : fixed f4208 64 8=33518459252 :=
  step (rfl : fixed f4208 64 0=0) (by decide +kernel : part f4208 64 0 8=33518459252)

private theorem p4208k16 : fixed f4208 64 16=34410793052 :=
  step p4208k8 (by decide +kernel : part f4208 64 8 8=892333800)

private theorem p4208k24 : fixed f4208 64 24=34411325532 :=
  step p4208k16 (by decide +kernel : part f4208 64 16 8=532480)

private theorem p4208k32 : fixed f4208 64 32=34412997708 :=
  step p4208k24 (by decide +kernel : part f4208 64 24 8=1672176)

private theorem p4208k40 : fixed f4208 64 40=34417696269 :=
  step p4208k32 (by decide +kernel : part f4208 64 32 8=4698561)

private theorem p4208k48 : fixed f4208 64 48=34425941517 :=
  step p4208k40 (by decide +kernel : part f4208 64 40 8=8245248)

private theorem p4208k56 : fixed f4208 64 56=34441571370 :=
  step p4208k48 (by decide +kernel : part f4208 64 48 8=15629853)

private theorem p4208k61 : fixed f4208 64 61=94159085676 :=
  step p4208k56 (by decide +kernel : part f4208 64 56 5=59717514306)

theorem n4208 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(1671/5000),0,1⟩ :=
  of_cached_fixed f4208_eq p4208k61 (by decide +kernel)

private def f4211 : Frame := ⟨(Rat.mk' (1613) 800), (Rat.mk' (1064016317) 1280000), (Rat.mk' (2601769) 1280), (Rat.mk' (11) 20), (Rat.mk' (3) 5), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4211_eq : frame ((⟨⟨⟨(713/400),(1613/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/5)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4211 := by decide +kernel

private theorem p4211k8 : fixed f4211 128 8=162951815613 :=
  step (rfl : fixed f4211 128 0=0) (by decide +kernel : part f4211 128 0 8=162951815613)

private theorem p4211k16 : fixed f4211 128 16=327063926863 :=
  step p4211k8 (by decide +kernel : part f4211 128 8 8=164112111250)

private theorem p4211k24 : fixed f4211 128 24=330272487623 :=
  step p4211k16 (by decide +kernel : part f4211 128 16 8=3208560760)

private theorem p4211k32 : fixed f4211 128 32=330275563272 :=
  step p4211k24 (by decide +kernel : part f4211 128 24 8=3075649)

private theorem p4211k40 : fixed f4211 128 40=330278586120 :=
  step p4211k32 (by decide +kernel : part f4211 128 32 8=3022848)

private theorem p4211k48 : fixed f4211 128 48=330284082952 :=
  step p4211k40 (by decide +kernel : part f4211 128 40 8=5496832)

private theorem p4211k56 : fixed f4211 128 56=330293135112 :=
  step p4211k48 (by decide +kernel : part f4211 128 48 8=9052160)

private theorem p4211k64 : fixed f4211 128 64=330308044807 :=
  step p4211k56 (by decide +kernel : part f4211 128 56 8=14909695)

private theorem p4211k72 : fixed f4211 128 72=330338334727 :=
  step p4211k64 (by decide +kernel : part f4211 128 64 8=30289920)

private theorem p4211k80 : fixed f4211 128 80=330380593159 :=
  step p4211k72 (by decide +kernel : part f4211 128 72 8=42258432)

private theorem p4211k88 : fixed f4211 128 88=330437621767 :=
  step p4211k80 (by decide +kernel : part f4211 128 80 8=57028608)

private theorem p4211k96 : fixed f4211 128 96=330512517127 :=
  step p4211k88 (by decide +kernel : part f4211 128 88 8=74895360)

private theorem p4211k104 : fixed f4211 128 104=330608670727 :=
  step p4211k96 (by decide +kernel : part f4211 128 96 8=96153600)

private theorem p4211k112 : fixed f4211 128 112=330729768967 :=
  step p4211k104 (by decide +kernel : part f4211 128 104 8=121098240)

private theorem p4211k120 : fixed f4211 128 120=332892414016 :=
  step p4211k112 (by decide +kernel : part f4211 128 112 8=2162645049)

private theorem p4211k125 : fixed f4211 128 125=8092187676658 :=
  step p4211k120 (by decide +kernel : part f4211 128 120 5=7759295262642)

theorem n4211 : priced ⟨⟨⟨(713/400),(1613/800)⟩,⟨(7/8),1⟩,⟨(11/20),(3/5)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,125,0,1,(3899/10000),0,1⟩ :=
  of_cached_fixed f4211_eq p4211k125 (by decide +kernel)

end Borcea.HighDrift.Light.R500
