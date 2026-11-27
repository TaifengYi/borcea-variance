import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f105 : Frame := frame ((⟨⟨⟨(23383/50000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p105k8 : fixed f105 128 8=395142426450 :=
  step (rfl : fixed f105 128 0=0) (by decide +kernel : part f105 128 0 8=395142426450)

private theorem p105k16 : fixed f105 128 16=5613142510795 :=
  step p105k8 (by decide +kernel : part f105 128 8 8=5218000084345)

private theorem p105k24 : fixed f105 128 24=23463913014463 :=
  step p105k16 (by decide +kernel : part f105 128 16 8=17850770503668)

private theorem p105k32 : fixed f105 128 32=57845771213028 :=
  step p105k24 (by decide +kernel : part f105 128 24 8=34381858198565)

private theorem p105k40 : fixed f105 128 40=106055443523038 :=
  step p105k32 (by decide +kernel : part f105 128 32 8=48209672310010)

private theorem p105k48 : fixed f105 128 48=162185787058007 :=
  step p105k40 (by decide +kernel : part f105 128 40 8=56130343534969)

private theorem p105k56 : fixed f105 128 56=221768248844554 :=
  step p105k48 (by decide +kernel : part f105 128 48 8=59582461786547)

private theorem p105k64 : fixed f105 128 64=284382421265106 :=
  step p105k56 (by decide +kernel : part f105 128 56 8=62614172420552)

private theorem p105k72 : fixed f105 128 72=355085749114522 :=
  step p105k64 (by decide +kernel : part f105 128 64 8=70703327849416)

private theorem p105k80 : fixed f105 128 80=447441566649925 :=
  step p105k72 (by decide +kernel : part f105 128 72 8=92355817535403)

private theorem p105k88 : fixed f105 128 88=515471990909626 :=
  step p105k80 (by decide +kernel : part f105 128 80 8=68030424259701)

private theorem p105k93 : fixed f105 128 93=555335529342293 :=
  step p105k88 (by decide +kernel : part f105 128 88 5=39863538432667)

theorem n105 : priced ⟨⟨⟨(23383/50000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,93,0,(491/500),(219/2500),0,1⟩ :=
  of_fixed p105k93 (by decide +kernel)

private def f106 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p106k8 : fixed f106 64 8=346944398002 :=
  step (rfl : fixed f106 64 0=0) (by decide +kernel : part f106 64 0 8=346944398002)

private theorem p106k16 : fixed f106 64 16=3364200710528 :=
  step p106k8 (by decide +kernel : part f106 64 8 8=3017256312526)

private theorem p106k24 : fixed f106 64 24=8706913767093 :=
  step p106k16 (by decide +kernel : part f106 64 16 8=5342713056565)

private theorem p106k32 : fixed f106 64 32=14159542125653 :=
  step p106k24 (by decide +kernel : part f106 64 24 8=5452628358560)

private theorem p106k40 : fixed f106 64 40=20928784451763 :=
  step p106k32 (by decide +kernel : part f106 64 32 8=6769242326110)

private theorem p106k47 : fixed f106 64 47=25423810790418 :=
  step p106k40 (by decide +kernel : part f106 64 40 7=4495026338655)

theorem n106 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,47,0,(491/500),(411/5000),0,1⟩ :=
  of_fixed p106k47 (by decide +kernel)

private def f113 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p113k8 : fixed f113 128 8=398442660513 :=
  step (rfl : fixed f113 128 0=0) (by decide +kernel : part f113 128 0 8=398442660513)

private theorem p113k16 : fixed f113 128 16=5816508488324 :=
  step p113k8 (by decide +kernel : part f113 128 8 8=5418065827811)

private theorem p113k24 : fixed f113 128 24=25386349578309 :=
  step p113k16 (by decide +kernel : part f113 128 16 8=19569841089985)

private theorem p113k32 : fixed f113 128 32=66098688443429 :=
  step p113k24 (by decide +kernel : part f113 128 24 8=40712338865120)

private theorem p113k40 : fixed f113 128 40=128816564969995 :=
  step p113k32 (by decide +kernel : part f113 128 32 8=62717876526566)

private theorem p113k48 : fixed f113 128 48=209771298879276 :=
  step p113k40 (by decide +kernel : part f113 128 40 8=80954733909281)

private theorem p113k56 : fixed f113 128 56=304932625443894 :=
  step p113k48 (by decide +kernel : part f113 128 48 8=95161326564618)

private theorem p113k64 : fixed f113 128 64=414174392386108 :=
  step p113k56 (by decide +kernel : part f113 128 56 8=109241766942214)

private theorem p113k72 : fixed f113 128 72=545122400767170 :=
  step p113k64 (by decide +kernel : part f113 128 64 8=130948008381062)

private theorem p113k80 : fixed f113 128 80=717043846629001 :=
  step p113k72 (by decide +kernel : part f113 128 72 8=171921445861831)

private theorem p113k88 : fixed f113 128 88=848362161322011 :=
  step p113k80 (by decide +kernel : part f113 128 80 8=131318314693010)

theorem n113 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,88,0,(919/1000),(831/10000),0,1⟩ :=
  of_fixed p113k88 (by decide +kernel)

private def f114 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p114k8 : fixed f114 32 8=256740319449 :=
  step (rfl : fixed f114 32 0=0) (by decide +kernel : part f114 32 0 8=256740319449)

private theorem p114k16 : fixed f114 32 16=1468588758575 :=
  step p114k8 (by decide +kernel : part f114 32 8 8=1211848439126)

private theorem p114k22 : fixed f114 32 22=2907108016804 :=
  step p114k16 (by decide +kernel : part f114 32 16 6=1438519258229)

theorem n114 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,(919/1000),(831/10000),0,1⟩ :=
  of_fixed p114k22 (by decide +kernel)

private def f116 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p116k8 : fixed f116 64 8=361192638538 :=
  step (rfl : fixed f116 64 0=0) (by decide +kernel : part f116 64 0 8=361192638538)

private theorem p116k16 : fixed f116 64 16=3935591995317 :=
  step p116k8 (by decide +kernel : part f116 64 8 8=3574399356779)

private theorem p116k24 : fixed f116 64 24=11781787255674 :=
  step p116k16 (by decide +kernel : part f116 64 16 8=7846195260357)

private theorem p116k32 : fixed f116 64 32=21968053908097 :=
  step p116k24 (by decide +kernel : part f116 64 24 8=10186266652423)

private theorem p116k40 : fixed f116 64 40=36408487973307 :=
  step p116k32 (by decide +kernel : part f116 64 32 8=14440434065210)

private theorem p116k45 : fixed f116 64 45=43914089733233 :=
  step p116k40 (by decide +kernel : part f116 64 40 5=7505601759926)

theorem n116 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,45,0,(919/1000),(179/2000),0,1⟩ :=
  of_fixed p116k45 (by decide +kernel)

private def f117 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p117k8 : fixed f117 32 8=238619076392 :=
  step (rfl : fixed f117 32 0=0) (by decide +kernel : part f117 32 0 8=238619076392)

private theorem p117k16 : fixed f117 32 16=1182037275271 :=
  step p117k8 (by decide +kernel : part f117 32 8 8=943418198879)

private theorem p117k22 : fixed f117 32 22=2163379345937 :=
  step p117k16 (by decide +kernel : part f117 32 16 6=981342070666)

theorem n117 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,(919/1000),(179/2000),0,1⟩ :=
  of_fixed p117k22 (by decide +kernel)

private def f118 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p118k8 : fixed f118 32 8=243323208873 :=
  step (rfl : fixed f118 32 0=0) (by decide +kernel : part f118 32 0 8=243323208873)

private theorem p118k16 : fixed f118 32 16=1151319369989 :=
  step p118k8 (by decide +kernel : part f118 32 8 8=907996161116)

private theorem p118k22 : fixed f118 32 22=1899744543435 :=
  step p118k16 (by decide +kernel : part f118 32 16 6=748425173446)

theorem n118 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,1,(831/10000),0,1⟩ :=
  of_fixed p118k22 (by decide +kernel)

end Borcea.HighDrift.Light.L299
