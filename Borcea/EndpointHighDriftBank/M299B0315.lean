import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4072 : Frame := frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4072k8 : fixed f4072 64 8=201019664894 :=
  step (rfl : fixed f4072 64 0=0) (by decide +kernel : part f4072 64 0 8=201019664894)

private theorem p4072k16 : fixed f4072 64 16=553971201942 :=
  step p4072k8 (by decide +kernel : part f4072 64 8 8=352951537048)

private theorem p4072k24 : fixed f4072 64 24=583633373978 :=
  step p4072k16 (by decide +kernel : part f4072 64 16 8=29662172036)

private theorem p4072k32 : fixed f4072 64 32=584001648329 :=
  step p4072k24 (by decide +kernel : part f4072 64 24 8=368274351)

private theorem p4072k40 : fixed f4072 64 40=584006796319 :=
  step p4072k32 (by decide +kernel : part f4072 64 32 8=5147990)

private theorem p4072k48 : fixed f4072 64 48=584016249358 :=
  step p4072k40 (by decide +kernel : part f4072 64 40 8=9453039)

private theorem p4072k56 : fixed f4072 64 56=1210208231756 :=
  step p4072k48 (by decide +kernel : part f4072 64 48 8=626191982398)

private theorem p4072k58 : fixed f4072 64 58=4258428141431 :=
  step p4072k56 (by decide +kernel : part f4072 64 56 2=3048219909675)

theorem n4072 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1589/10000),0,1⟩ :=
  of_fixed p4072k58 (by decide +kernel)

private def f4074 : Frame := frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4074k8 : fixed f4074 64 8=179622714262 :=
  step (rfl : fixed f4074 64 0=0) (by decide +kernel : part f4074 64 0 8=179622714262)

private theorem p4074k16 : fixed f4074 64 16=417783854395 :=
  step p4074k8 (by decide +kernel : part f4074 64 8 8=238161140133)

private theorem p4074k24 : fixed f4074 64 24=428738681282 :=
  step p4074k16 (by decide +kernel : part f4074 64 16 8=10954826887)

private theorem p4074k32 : fixed f4074 64 32=428795047390 :=
  step p4074k24 (by decide +kernel : part f4074 64 24 8=56366108)

private theorem p4074k40 : fixed f4074 64 40=428798316797 :=
  step p4074k32 (by decide +kernel : part f4074 64 32 8=3269407)

private theorem p4074k48 : fixed f4074 64 48=428807769836 :=
  step p4074k40 (by decide +kernel : part f4074 64 40 8=9453039)

private theorem p4074k56 : fixed f4074 64 56=668088108177 :=
  step p4074k48 (by decide +kernel : part f4074 64 48 8=239280338341)

private theorem p4074k58 : fixed f4074 64 58=2009084917767 :=
  step p4074k56 (by decide +kernel : part f4074 64 56 2=1340996809590)

theorem n4074 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1853/10000),0,1⟩ :=
  of_fixed p4074k58 (by decide +kernel)

private def f4077 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4077k8 : fixed f4077 16 8=2928270055 :=
  step (rfl : fixed f4077 16 0=0) (by decide +kernel : part f4077 16 0 8=2928270055)

private theorem p4077k15 : fixed f4077 16 15=2929637610 :=
  step p4077k8 (by decide +kernel : part f4077 16 8 7=1367555)

theorem n4077 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(993/5000),0,1⟩ :=
  of_fixed p4077k15 (by decide +kernel)

private def f4078 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4078k8 : fixed f4078 32 8=12164994992 :=
  step (rfl : fixed f4078 32 0=0) (by decide +kernel : part f4078 32 0 8=12164994992)

private theorem p4078k16 : fixed f4078 32 16=12174539268 :=
  step p4078k8 (by decide +kernel : part f4078 32 8 8=9544276)

private theorem p4078k24 : fixed f4078 32 24=12175370723 :=
  step p4078k16 (by decide +kernel : part f4078 32 16 8=831455)

private theorem p4078k30 : fixed f4078 32 30=59867139550 :=
  step p4078k24 (by decide +kernel : part f4078 32 24 6=47691768827)

theorem n4078 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(1267/5000),0,1⟩ :=
  of_fixed p4078k30 (by decide +kernel)

private def f4080 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4080k8 : fixed f4080 128 8=321251777818 :=
  step (rfl : fixed f4080 128 0=0) (by decide +kernel : part f4080 128 0 8=321251777818)

private theorem p4080k16 : fixed f4080 128 16=2424200530467 :=
  step p4080k8 (by decide +kernel : part f4080 128 8 8=2102948752649)

private theorem p4080k24 : fixed f4080 128 24=4356285200628 :=
  step p4080k16 (by decide +kernel : part f4080 128 16 8=1932084670161)

private theorem p4080k32 : fixed f4080 128 32=4893802911634 :=
  step p4080k24 (by decide +kernel : part f4080 128 24 8=537517711006)

private theorem p4080k40 : fixed f4080 128 40=4955908373991 :=
  step p4080k32 (by decide +kernel : part f4080 128 32 8=62105462357)

private theorem p4080k48 : fixed f4080 128 48=4959649078402 :=
  step p4080k40 (by decide +kernel : part f4080 128 40 8=3740704411)

private theorem p4080k56 : fixed f4080 128 56=4959802491303 :=
  step p4080k48 (by decide +kernel : part f4080 128 48 8=153412901)

private theorem p4080k64 : fixed f4080 128 64=4959817858743 :=
  step p4080k56 (by decide +kernel : part f4080 128 56 8=15367440)

private theorem p4080k72 : fixed f4080 128 72=4959838052023 :=
  step p4080k64 (by decide +kernel : part f4080 128 64 8=20193280)

private theorem p4080k80 : fixed f4080 128 80=4959866224311 :=
  step p4080k72 (by decide +kernel : part f4080 128 72 8=28172288)

private theorem p4080k88 : fixed f4080 128 88=4959906923158 :=
  step p4080k80 (by decide +kernel : part f4080 128 80 8=40698847)

private theorem p4080k96 : fixed f4080 128 96=4959981818518 :=
  step p4080k88 (by decide +kernel : part f4080 128 88 8=74895360)

private theorem p4080k104 : fixed f4080 128 104=4960094957974 :=
  step p4080k96 (by decide +kernel : part f4080 128 96 8=113139456)

private theorem p4080k112 : fixed f4080 128 112=4960298468470 :=
  step p4080k104 (by decide +kernel : part f4080 128 104 8=203510496)

private theorem p4080k120 : fixed f4080 128 120=4960892408685 :=
  step p4080k112 (by decide +kernel : part f4080 128 112 8=593940215)

private theorem p4080k123 : fixed f4080 128 123=4995051079300 :=
  step p4080k120 (by decide +kernel : part f4080 128 120 3=34158670615)

theorem n4080 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,123,0,1,(513/2500),0,1⟩ :=
  of_fixed p4080k123 (by decide +kernel)

private def f4083 : Frame := frame ((⟨⟨⟨(173/160),(119813/100000)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4083k8 : fixed f4083 128 8=276626086655 :=
  step (rfl : fixed f4083 128 0=0) (by decide +kernel : part f4083 128 0 8=276626086655)

private theorem p4083k16 : fixed f4083 128 16=1411380498040 :=
  step p4083k8 (by decide +kernel : part f4083 128 8 8=1134754411385)

private theorem p4083k24 : fixed f4083 128 24=1844725422163 :=
  step p4083k16 (by decide +kernel : part f4083 128 16 8=433344924123)

private theorem p4083k32 : fixed f4083 128 32=1876700179796 :=
  step p4083k24 (by decide +kernel : part f4083 128 24 8=31974757633)

private theorem p4083k40 : fixed f4083 128 40=1877349041607 :=
  step p4083k32 (by decide +kernel : part f4083 128 32 8=648861811)

private theorem p4083k48 : fixed f4083 128 48=1877357829437 :=
  step p4083k40 (by decide +kernel : part f4083 128 40 8=8787830)

private theorem p4083k56 : fixed f4083 128 56=1877366881597 :=
  step p4083k48 (by decide +kernel : part f4083 128 48 8=9052160)

private theorem p4083k64 : fixed f4083 128 64=1877380767037 :=
  step p4083k56 (by decide +kernel : part f4083 128 56 8=13885440)

private theorem p4083k72 : fixed f4083 128 72=1877400960317 :=
  step p4083k64 (by decide +kernel : part f4083 128 64 8=20193280)

private theorem p4083k80 : fixed f4083 128 80=1877429132605 :=
  step p4083k72 (by decide +kernel : part f4083 128 72 8=28172288)

private theorem p4083k88 : fixed f4083 128 88=1877481909037 :=
  step p4083k80 (by decide +kernel : part f4083 128 80 8=52776432)

private theorem p4083k96 : fixed f4083 128 96=1877560288428 :=
  step p4083k88 (by decide +kernel : part f4083 128 88 8=78379391)

private theorem p4083k104 : fixed f4083 128 104=1877701418683 :=
  step p4083k96 (by decide +kernel : part f4083 128 96 8=141130255)

private theorem p4083k112 : fixed f4083 128 112=1878045189880 :=
  step p4083k104 (by decide +kernel : part f4083 128 104 8=343771197)

private theorem p4083k120 : fixed f4083 128 120=3197972422655 :=
  step p4083k112 (by decide +kernel : part f4083 128 112 8=1319927232775)

private theorem p4083k123 : fixed f4083 128 123=20920157707244 :=
  step p4083k120 (by decide +kernel : part f4083 128 120 3=17722185284589)

theorem n4083 : priced ⟨⟨⟨(173/160),(119813/100000)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,123,0,1,(1309/5000),0,1⟩ :=
  of_fixed p4083k123 (by decide +kernel)

end Borcea.HighDrift.Light.L299
