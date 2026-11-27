import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3841 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3841k8 : fixed f3841 32 8=161802860151 :=
  step (rfl : fixed f3841 32 0=0) (by decide +kernel : part f3841 32 0 8=161802860151)

private theorem p3841k16 : fixed f3841 32 16=368675554892 :=
  step p3841k8 (by decide +kernel : part f3841 32 8 8=206872694741)

private theorem p3841k24 : fixed f3841 32 24=401427380461 :=
  step p3841k16 (by decide +kernel : part f3841 32 16 8=32751825569)

private theorem p3841k30 : fixed f3841 32 30=598432660529 :=
  step p3841k24 (by decide +kernel : part f3841 32 24 6=197005280068)

theorem n3841 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.split,32,30,0,1,(1061/10000),(9/50),(417/1000)⟩ :=
  of_fixed p3841k30 (by decide +kernel)

private def f3842 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3842k8 : fixed f3842 32 8=161802860151 :=
  step (rfl : fixed f3842 32 0=0) (by decide +kernel : part f3842 32 0 8=161802860151)

private theorem p3842k16 : fixed f3842 32 16=368675554892 :=
  step p3842k8 (by decide +kernel : part f3842 32 8 8=206872694741)

private theorem p3842k24 : fixed f3842 32 24=401427380461 :=
  step p3842k16 (by decide +kernel : part f3842 32 16 8=32751825569)

private theorem p3842k30 : fixed f3842 32 30=598432660529 :=
  step p3842k24 (by decide +kernel : part f3842 32 24 6=197005280068)

theorem n3842 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,32,30,0,1,(1061/10000),0,1⟩ :=
  of_fixed p3842k30 (by decide +kernel)

private def f3844 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3844k7 : fixed f3844 8 7=3259253022 :=
  step (rfl : fixed f3844 8 0=0) (by decide +kernel : part f3844 8 0 7=3259253022)

theorem n3844 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,7,0,1,(543/5000),0,1⟩ :=
  of_fixed p3844k7 (by decide +kernel)

private def f3846 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3846k8 : fixed f3846 32 8=132100421154 :=
  step (rfl : fixed f3846 32 0=0) (by decide +kernel : part f3846 32 0 8=132100421154)

private theorem p3846k16 : fixed f3846 32 16=238428607548 :=
  step p3846k8 (by decide +kernel : part f3846 32 8 8=106328186394)

private theorem p3846k24 : fixed f3846 32 24=245396787290 :=
  step p3846k16 (by decide +kernel : part f3846 32 16 8=6968179742)

private theorem p3846k31 : fixed f3846 32 31=507024641205 :=
  step p3846k24 (by decide +kernel : part f3846 32 24 7=261627853915)

theorem n3846 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.split,32,31,0,1,(47/400),(9/50),(497/1000)⟩ :=
  of_fixed p3846k31 (by decide +kernel)

private def f3847 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3847k8 : fixed f3847 32 8=132100421154 :=
  step (rfl : fixed f3847 32 0=0) (by decide +kernel : part f3847 32 0 8=132100421154)

private theorem p3847k16 : fixed f3847 32 16=238428607548 :=
  step p3847k8 (by decide +kernel : part f3847 32 8 8=106328186394)

private theorem p3847k24 : fixed f3847 32 24=245396787290 :=
  step p3847k16 (by decide +kernel : part f3847 32 16 8=6968179742)

private theorem p3847k31 : fixed f3847 32 31=507024641205 :=
  step p3847k24 (by decide +kernel : part f3847 32 24 7=261627853915)

theorem n3847 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,32,31,0,1,(291/2500),0,1⟩ :=
  of_fixed p3847k31 (by decide +kernel)

private def f3855 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩,1,0⟩ : Slab).box) (3/4)

private theorem p3855k8 : fixed f3855 16 8=43041054438 :=
  step (rfl : fixed f3855 16 0=0) (by decide +kernel : part f3855 16 0 8=43041054438)

private theorem p3855k13 : fixed f3855 16 13=48657235198 :=
  step p3855k8 (by decide +kernel : part f3855 16 8 5=5616180760)

theorem n3855 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩,1,0⟩ ⟨.gaussian,16,13,(3/4),(411/500),(863/10000),0,1⟩ :=
  of_fixed p3855k13 (by decide +kernel)

end Borcea.HighDrift.Light.L299
