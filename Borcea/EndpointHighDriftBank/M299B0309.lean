import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3993 : Frame := frame ((⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3993k8 : fixed f3993 64 8=358820840999 :=
  step (rfl : fixed f3993 64 0=0) (by decide +kernel : part f3993 64 0 8=358820840999)

private theorem p3993k16 : fixed f3993 64 16=3773545317403 :=
  step p3993k8 (by decide +kernel : part f3993 64 8 8=3414724476404)

private theorem p3993k24 : fixed f3993 64 24=10323241357849 :=
  step p3993k16 (by decide +kernel : part f3993 64 16 8=6549696040446)

private theorem p3993k32 : fixed f3993 64 32=16266873775504 :=
  step p3993k24 (by decide +kernel : part f3993 64 24 8=5943632417655)

private theorem p3993k40 : fixed f3993 64 40=20108463219873 :=
  step p3993k32 (by decide +kernel : part f3993 64 32 8=3841589444369)

private theorem p3993k48 : fixed f3993 64 48=22626735292662 :=
  step p3993k40 (by decide +kernel : part f3993 64 40 8=2518272072789)

private theorem p3993k50 : fixed f3993 64 50=23191543116996 :=
  step p3993k48 (by decide +kernel : part f3993 64 48 2=564807824334)

theorem n3993 : priced ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,50,0,1,(237/5000),0,1⟩ :=
  of_fixed p3993k50 (by decide +kernel)

private def f3995 : Frame := frame ((⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3995k8 : fixed f3995 16 8=42764702577 :=
  step (rfl : fixed f3995 16 0=0) (by decide +kernel : part f3995 16 0 8=42764702577)

private theorem p3995k13 : fixed f3995 16 13=49279502492 :=
  step p3995k8 (by decide +kernel : part f3995 16 8 5=6514799915)

theorem n3995 : priced ⟨⟨⟨(19/50),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,13,0,1,(89/1250),0,1⟩ :=
  of_fixed p3995k13 (by decide +kernel)

private def f3997 : Frame := frame ((⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3997k7 : fixed f3997 8 7=3756442381 :=
  step (rfl : fixed f3997 8 0=0) (by decide +kernel : part f3997 8 0 7=3756442381)

theorem n3997 : priced ⟨⟨⟨(19/50),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,7,0,1,(831/10000),0,1⟩ :=
  of_fixed p3997k7 (by decide +kernel)

private def f3999 : Frame := frame ((⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3999k8 : fixed f3999 32 8=161280405200 :=
  step (rfl : fixed f3999 32 0=0) (by decide +kernel : part f3999 32 0 8=161280405200)

private theorem p3999k16 : fixed f3999 32 16=349514457741 :=
  step p3999k8 (by decide +kernel : part f3999 32 8 8=188234052541)

private theorem p3999k24 : fixed f3999 32 24=363052134181 :=
  step p3999k16 (by decide +kernel : part f3999 32 16 8=13537676440)

private theorem p3999k32 : fixed f3999 32 32=368471395413 :=
  step p3999k24 (by decide +kernel : part f3999 32 24 8=5419261232)

theorem n3999 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,32,32,0,1,(89/1000),0,1⟩ :=
  of_fixed p3999k32 (by decide +kernel)

private def f4000 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4000k8 : fixed f4000 8 8=1248751339 :=
  step (rfl : fixed f4000 8 0=0) (by decide +kernel : part f4000 8 0 8=1248751339)

theorem n4000 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,8,8,0,1,(291/2500),0,1⟩ :=
  of_fixed p4000k8 (by decide +kernel)

private def f4002 : Frame := frame ((⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4002k7 : fixed f4002 8 7=1809344000 :=
  step (rfl : fixed f4002 8 0=0) (by decide +kernel : part f4002 8 0 7=1809344000)

theorem n4002 : priced ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,7,0,1,(767/10000),0,1⟩ :=
  of_fixed p4002k7 (by decide +kernel)

end Borcea.HighDrift.Light.L299
