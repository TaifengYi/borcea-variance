import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f119 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p119k8 : fixed f119 64 8=354075663296 :=
  step (rfl : fixed f119 64 0=0) (by decide +kernel : part f119 64 0 8=354075663296)

private theorem p119k16 : fixed f119 64 16=3640783106901 :=
  step p119k8 (by decide +kernel : part f119 64 8 8=3286707443605)

private theorem p119k24 : fixed f119 64 24=10126475305390 :=
  step p119k16 (by decide +kernel : part f119 64 16 8=6485692198489)

private theorem p119k32 : fixed f119 64 32=17595574656353 :=
  step p119k24 (by decide +kernel : part f119 64 24 8=7469099350963)

private theorem p119k40 : fixed f119 64 40=27429897266526 :=
  step p119k32 (by decide +kernel : part f119 64 32 8=9834322610173)

private theorem p119k45 : fixed f119 64 45=32021099577497 :=
  step p119k40 (by decide +kernel : part f119 64 40 5=4591202310971)

theorem n119 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,45,0,1,(831/10000),0,1⟩ :=
  of_fixed p119k45 (by decide +kernel)

private def f123 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p123k8 : fixed f123 128 8=394768130671 :=
  step (rfl : fixed f123 128 0=0) (by decide +kernel : part f123 128 0 8=394768130671)

private theorem p123k16 : fixed f123 128 16=5590546366363 :=
  step p123k8 (by decide +kernel : part f123 128 8 8=5195778235692)

private theorem p123k24 : fixed f123 128 24=23256172037710 :=
  step p123k16 (by decide +kernel : part f123 128 16 8=17665625671347)

private theorem p123k32 : fixed f123 128 32=56984885515384 :=
  step p123k24 (by decide +kernel : part f123 128 24 8=33728713477674)

private theorem p123k40 : fixed f123 128 40=103774463891982 :=
  step p123k32 (by decide +kernel : part f123 128 32 8=46789578376598)

private theorem p123k48 : fixed f123 128 48=157610788145981 :=
  step p123k40 (by decide +kernel : part f123 128 40 8=53836324253999)

private theorem p123k56 : fixed f123 128 56=214086786213381 :=
  step p123k48 (by decide +kernel : part f123 128 48 8=56475998067400)

private theorem p123k64 : fixed f123 128 64=272819772197712 :=
  step p123k56 (by decide +kernel : part f123 128 56 8=58732985984331)

private theorem p123k72 : fixed f123 128 72=338650030632425 :=
  step p123k64 (by decide +kernel : part f123 128 64 8=65830258434713)

private theorem p123k80 : fixed f123 128 80=424402329081286 :=
  step p123k72 (by decide +kernel : part f123 128 72 8=85752298448861)

private theorem p123k88 : fixed f123 128 88=486595648406519 :=
  step p123k80 (by decide +kernel : part f123 128 80 8=62193319325233)

private theorem p123k95 : fixed f123 128 95=539666110822292 :=
  step p123k88 (by decide +kernel : part f123 128 88 7=53070462415773)

theorem n123 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,95,0,(919/1000),(959/10000),0,1⟩ :=
  of_fixed p123k95 (by decide +kernel)

private def f124 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p124k8 : fixed f124 32 8=221065940440 :=
  step (rfl : fixed f124 32 0=0) (by decide +kernel : part f124 32 0 8=221065940440)

private theorem p124k16 : fixed f124 32 16=949153379928 :=
  step p124k8 (by decide +kernel : part f124 32 8 8=728087439488)

private theorem p124k24 : fixed f124 32 24=1845535497163 :=
  step p124k16 (by decide +kernel : part f124 32 16 8=896382117235)

theorem n124 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,24,0,(919/1000),(959/10000),0,1⟩ :=
  of_fixed p124k24 (by decide +kernel)

private def f125 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p125k8 : fixed f125 16 8=55518457560 :=
  step (rfl : fixed f125 16 0=0) (by decide +kernel : part f125 16 0 8=55518457560)

private theorem p125k12 : fixed f125 16 12=95137244415 :=
  step p125k8 (by decide +kernel : part f125 16 8 4=39618786855)

theorem n125 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,16,12,0,1,(959/10000),0,1⟩ :=
  of_fixed p125k12 (by decide +kernel)

private def f126 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p126k8 : fixed f126 32 8=202772159826 :=
  step (rfl : fixed f126 32 0=0) (by decide +kernel : part f126 32 0 8=202772159826)

private theorem p126k16 : fixed f126 32 16=746361836389 :=
  step p126k8 (by decide +kernel : part f126 32 8 8=543589676563)

private theorem p126k24 : fixed f126 32 24=1287172856578 :=
  step p126k16 (by decide +kernel : part f126 32 16 8=540811020189)

theorem n126 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,24,0,1,(959/10000),0,1⟩ :=
  of_fixed p126k24 (by decide +kernel)

private def f137 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p137k8 : fixed f137 128 8=397625716849 :=
  step (rfl : fixed f137 128 0=0) (by decide +kernel : part f137 128 0 8=397625716849)

private theorem p137k16 : fixed f137 128 16=5765691509764 :=
  step p137k8 (by decide +kernel : part f137 128 8 8=5368065792915)

private theorem p137k24 : fixed f137 128 24=24897440260951 :=
  step p137k16 (by decide +kernel : part f137 128 16 8=19131748751187)

private theorem p137k32 : fixed f137 128 32=63949316556286 :=
  step p137k24 (by decide +kernel : part f137 128 24 8=39051876295335)

private theorem p137k40 : fixed f137 128 40=122725998062381 :=
  step p137k32 (by decide +kernel : part f137 128 32 8=58776681506095)

private theorem p137k48 : fixed f137 128 48=196674530517943 :=
  step p137k40 (by decide +kernel : part f137 128 40 8=73948532455562)

private theorem p137k56 : fixed f137 128 56=281405916418608 :=
  step p137k48 (by decide +kernel : part f137 128 48 8=84731385900665)

private theorem p137k64 : fixed f137 128 64=376506137174769 :=
  step p137k56 (by decide +kernel : part f137 128 56 8=95100220756161)

private theorem p137k72 : fixed f137 128 72=488694468552895 :=
  step p137k64 (by decide +kernel : part f137 128 64 8=112188331378126)

private theorem p137k80 : fixed f137 128 80=634996905393373 :=
  step p137k72 (by decide +kernel : part f137 128 72 8=146302436840478)

private theorem p137k88 : fixed f137 128 88=742273704233710 :=
  step p137k80 (by decide +kernel : part f137 128 80 8=107276798840337)

private theorem p137k94 : fixed f137 128 94=816974034053741 :=
  step p137k88 (by decide +kernel : part f137 128 88 6=74700329820031)

theorem n137 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,128,94,0,(437/500),(571/2500),0,1⟩ :=
  of_fixed p137k94 (by decide +kernel)

end Borcea.HighDrift.Light.L299
