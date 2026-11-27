import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3780 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0

private theorem p3780k8 : fixed f3780 64 8=332114694881 :=
  step (rfl : fixed f3780 64 0=0) (by decide +kernel : part f3780 64 0 8=332114694881)

private theorem p3780k16 : fixed f3780 64 16=2847865086457 :=
  step p3780k8 (by decide +kernel : part f3780 64 8 8=2515750391576)

private theorem p3780k24 : fixed f3780 64 24=6381029259529 :=
  step p3780k16 (by decide +kernel : part f3780 64 16 8=3533164173072)

private theorem p3780k32 : fixed f3780 64 32=9146563112158 :=
  step p3780k24 (by decide +kernel : part f3780 64 24 8=2765533852629)

private theorem p3780k40 : fixed f3780 64 40=12076623992295 :=
  step p3780k32 (by decide +kernel : part f3780 64 32 8=2930060880137)

private theorem p3780k48 : fixed f3780 64 48=14048634411064 :=
  step p3780k40 (by decide +kernel : part f3780 64 40 8=1972010418769)

private theorem p3780k56 : fixed f3780 64 56=21362934860257 :=
  step p3780k48 (by decide +kernel : part f3780 64 48 8=7314300449193)

private theorem p3780k58 : fixed f3780 64 58=29809990018307 :=
  step p3780k56 (by decide +kernel : part f3780 64 56 2=8447055158050)

theorem n3780 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,64,58,0,(949/1000),(611/5000),0,1⟩ :=
  of_fixed p3780k58 (by decide +kernel)

private def f3781 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3781k8 : fixed f3781 64 8=326038832710 :=
  step (rfl : fixed f3781 64 0=0) (by decide +kernel : part f3781 64 0 8=326038832710)

private theorem p3781k16 : fixed f3781 64 16=2657378339026 :=
  step p3781k8 (by decide +kernel : part f3781 64 8 8=2331339506316)

private theorem p3781k24 : fixed f3781 64 24=5627388216083 :=
  step p3781k16 (by decide +kernel : part f3781 64 16 8=2970009877057)

private theorem p3781k32 : fixed f3781 64 32=7702707126274 :=
  step p3781k24 (by decide +kernel : part f3781 64 24 8=2075318910191)

private theorem p3781k40 : fixed f3781 64 40=9749752397457 :=
  step p3781k32 (by decide +kernel : part f3781 64 32 8=2047045271183)

private theorem p3781k48 : fixed f3781 64 48=11007633695064 :=
  step p3781k40 (by decide +kernel : part f3781 64 40 8=1257881297607)

private theorem p3781k56 : fixed f3781 64 56=15974042097167 :=
  step p3781k48 (by decide +kernel : part f3781 64 48 8=4966408402103)

private theorem p3781k58 : fixed f3781 64 58=22262771345887 :=
  step p3781k56 (by decide +kernel : part f3781 64 56 2=6288729248720)

theorem n3781 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,64,58,0,(949/1000),(611/5000),0,1⟩ :=
  of_fixed p3781k58 (by decide +kernel)

private def f3782 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3782k8 : fixed f3782 64 8=312269859765 :=
  step (rfl : fixed f3782 64 0=0) (by decide +kernel : part f3782 64 0 8=312269859765)

private theorem p3782k16 : fixed f3782 64 16=2241621935812 :=
  step p3782k8 (by decide +kernel : part f3782 64 8 8=1929352076047)

private theorem p3782k24 : fixed f3782 64 24=4058730430342 :=
  step p3782k16 (by decide +kernel : part f3782 64 16 8=1817108494530)

private theorem p3782k32 : fixed f3782 64 32=4809007443585 :=
  step p3782k24 (by decide +kernel : part f3782 64 24 8=750277013243)

private theorem p3782k40 : fixed f3782 64 40=5123118944758 :=
  step p3782k32 (by decide +kernel : part f3782 64 32 8=314111501173)

private theorem p3782k48 : fixed f3782 64 48=5517969711300 :=
  step p3782k40 (by decide +kernel : part f3782 64 40 8=394850766542)

private theorem p3782k56 : fixed f3782 64 56=11445783787018 :=
  step p3782k48 (by decide +kernel : part f3782 64 48 8=5927814075718)

private theorem p3782k58 : fixed f3782 64 58=19892838945068 :=
  step p3782k56 (by decide +kernel : part f3782 64 56 2=8447055158050)

theorem n3782 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,64,58,0,1,(611/5000),0,1⟩ :=
  of_fixed p3782k58 (by decide +kernel)

private def f3783 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3783k8 : fixed f3783 128 8=385594284811 :=
  step (rfl : fixed f3783 128 0=0) (by decide +kernel : part f3783 128 0 8=385594284811)

private theorem p3783k16 : fixed f3783 128 16=5061169597134 :=
  step p3783k8 (by decide +kernel : part f3783 128 8 8=4675575312323)

private theorem p3783k24 : fixed f3783 128 24=18717815296251 :=
  step p3783k16 (by decide +kernel : part f3783 128 16 8=13656645699117)

private theorem p3783k32 : fixed f3783 128 32=39725334690498 :=
  step p3783k24 (by decide +kernel : part f3783 128 24 8=21007519394247)

private theorem p3783k40 : fixed f3783 128 40=62083855087956 :=
  step p3783k32 (by decide +kernel : part f3783 128 32 8=22358520397458)

private theorem p3783k48 : fixed f3783 128 48=81286526314736 :=
  step p3783k40 (by decide +kernel : part f3783 128 40 8=19202671226780)

private theorem p3783k56 : fixed f3783 128 56=96325652172699 :=
  step p3783k48 (by decide +kernel : part f3783 128 48 8=15039125857963)

private theorem p3783k64 : fixed f3783 128 64=108411826476733 :=
  step p3783k56 (by decide +kernel : part f3783 128 56 8=12086174304034)

private theorem p3783k72 : fixed f3783 128 72=119707938172331 :=
  step p3783k64 (by decide +kernel : part f3783 128 64 8=11296111695598)

private theorem p3783k80 : fixed f3783 128 80=133692459631264 :=
  step p3783k72 (by decide +kernel : part f3783 128 72 8=13984521458933)

private theorem p3783k88 : fixed f3783 128 88=141725740297079 :=
  step p3783k80 (by decide +kernel : part f3783 128 80 8=8033280665815)

private theorem p3783k96 : fixed f3783 128 96=148753703933778 :=
  step p3783k88 (by decide +kernel : part f3783 128 88 8=7027963636699)

private theorem p3783k104 : fixed f3783 128 104=162378168744020 :=
  step p3783k96 (by decide +kernel : part f3783 128 96 8=13624464810242)

private theorem p3783k112 : fixed f3783 128 112=208717450554536 :=
  step p3783k104 (by decide +kernel : part f3783 128 104 8=46339281810516)

private theorem p3783k116 : fixed f3783 128 116=287766706972814 :=
  step p3783k112 (by decide +kernel : part f3783 128 112 4=79049256418278)

theorem n3783 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,128,116,0,1,(647/5000),0,1⟩ :=
  of_fixed p3783k116 (by decide +kernel)

private def f3785 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3785k8 : fixed f3785 64 8=320318043066 :=
  step (rfl : fixed f3785 64 0=0) (by decide +kernel : part f3785 64 0 8=320318043066)

private theorem p3785k16 : fixed f3785 64 16=2488338230714 :=
  step p3785k8 (by decide +kernel : part f3785 64 8 8=2168020187648)

private theorem p3785k24 : fixed f3785 64 24=5004419734368 :=
  step p3785k16 (by decide +kernel : part f3785 64 16 8=2516081503654)

private theorem p3785k32 : fixed f3785 64 32=6580505504545 :=
  step p3785k24 (by decide +kernel : part f3785 64 24 8=1576085770177)

private theorem p3785k40 : fixed f3785 64 40=8030756689660 :=
  step p3785k32 (by decide +kernel : part f3785 64 32 8=1450251185115)

private theorem p3785k48 : fixed f3785 64 48=8847926246196 :=
  step p3785k40 (by decide +kernel : part f3785 64 40 8=817169556536)

private theorem p3785k56 : fixed f3785 64 56=12275827500337 :=
  step p3785k48 (by decide +kernel : part f3785 64 48 8=3427901254141)

private theorem p3785k58 : fixed f3785 64 58=17012647578877 :=
  step p3785k56 (by decide +kernel : part f3785 64 56 2=4736820078540)

theorem n3785 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,64,58,0,1,(611/5000),0,1⟩ :=
  of_fixed p3785k58 (by decide +kernel)

private def f3786 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3786k8 : fixed f3786 64 8=310987624635 :=
  step (rfl : fixed f3786 64 0=0) (by decide +kernel : part f3786 64 0 8=310987624635)

private theorem p3786k16 : fixed f3786 64 16=2232758768828 :=
  step p3786k8 (by decide +kernel : part f3786 64 8 8=1921771144193)

private theorem p3786k24 : fixed f3786 64 24=4142778850453 :=
  step p3786k16 (by decide +kernel : part f3786 64 16 8=1910020081625)

private theorem p3786k32 : fixed f3786 64 32=5139694369884 :=
  step p3786k24 (by decide +kernel : part f3786 64 24 8=996915519431)

private theorem p3786k40 : fixed f3786 64 40=5958243921237 :=
  step p3786k32 (by decide +kernel : part f3786 64 32 8=818549551353)

private theorem p3786k48 : fixed f3786 64 48=6405725574320 :=
  step p3786k40 (by decide +kernel : part f3786 64 40 8=447481653083)

private theorem p3786k56 : fixed f3786 64 56=8521927708478 :=
  step p3786k48 (by decide +kernel : part f3786 64 48 8=2116202134158)

private theorem p3786k58 : fixed f3786 64 58=11846456748618 :=
  step p3786k56 (by decide +kernel : part f3786 64 56 2=3324529040140)

theorem n3786 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,64,58,0,1,(647/5000),0,1⟩ :=
  of_fixed p3786k58 (by decide +kernel)

private def f3789 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3789k8 : fixed f3789 128 8=382951823756 :=
  step (rfl : fixed f3789 128 0=0) (by decide +kernel : part f3789 128 0 8=382951823756)

private theorem p3789k16 : fixed f3789 128 16=4916733052080 :=
  step p3789k8 (by decide +kernel : part f3789 128 8 8=4533781228324)

private theorem p3789k24 : fixed f3789 128 24=17585400889284 :=
  step p3789k16 (by decide +kernel : part f3789 128 16 8=12668667837204)

private theorem p3789k32 : fixed f3789 128 32=35882903690012 :=
  step p3789k24 (by decide +kernel : part f3789 128 24 8=18297502800728)

private theorem p3789k40 : fixed f3789 128 40=53908700510753 :=
  step p3789k32 (by decide +kernel : part f3789 128 32 8=18025796820741)

private theorem p3789k48 : fixed f3789 128 48=68125437832566 :=
  step p3789k40 (by decide +kernel : part f3789 128 40 8=14216737321813)

private theorem p3789k56 : fixed f3789 128 56=78353297224690 :=
  step p3789k48 (by decide +kernel : part f3789 128 48 8=10227859392124)

private theorem p3789k64 : fixed f3789 128 64=85984496588446 :=
  step p3789k56 (by decide +kernel : part f3789 128 56 8=7631199363756)

private theorem p3789k72 : fixed f3789 128 72=92762579687760 :=
  step p3789k64 (by decide +kernel : part f3789 128 64 8=6778083099314)

private theorem p3789k80 : fixed f3789 128 80=101121632867070 :=
  step p3789k72 (by decide +kernel : part f3789 128 72 8=8359053179310)

private theorem p3789k88 : fixed f3789 128 88=106213951586964 :=
  step p3789k80 (by decide +kernel : part f3789 128 80 8=5092318719894)

private theorem p3789k96 : fixed f3789 128 96=110863835404144 :=
  step p3789k88 (by decide +kernel : part f3789 128 88 8=4649883817180)

private theorem p3789k104 : fixed f3789 128 104=120234184479544 :=
  step p3789k96 (by decide +kernel : part f3789 128 96 8=9370349075400)

private theorem p3789k112 : fixed f3789 128 112=154998715750909 :=
  step p3789k104 (by decide +kernel : part f3789 128 104 8=34764531271365)

private theorem p3789k118 : fixed f3789 128 118=293276885893369 :=
  step p3789k112 (by decide +kernel : part f3789 128 112 6=138278170142460)

theorem n3789 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,118,0,1,(152/625),(3/10),(457/1000)⟩ :=
  of_fixed p3789k118 (by decide +kernel)

end Borcea.HighDrift.Light.L299
