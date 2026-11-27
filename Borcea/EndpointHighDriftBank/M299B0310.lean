import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4003 : Frame := frame ((⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4003k8 : fixed f4003 16 8=7380510964 :=
  step (rfl : fixed f4003 16 0=0) (by decide +kernel : part f4003 16 0 8=7380510964)

private theorem p4003k16 : fixed f4003 16 16=7382456268 :=
  step p4003k8 (by decide +kernel : part f4003 16 8 8=1945304)

theorem n4003 : priced ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,16,16,0,1,(23/200),0,1⟩ :=
  of_fixed p4003k16 (by decide +kernel)

private def f4010 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (1/2)

private theorem p4010k3 : fixed f4010 8 3=4333155182 :=
  step (rfl : fixed f4010 8 0=0) (by decide +kernel : part f4010 8 0 3=4333155182)

theorem n4010 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,8,3,(1/2),(613/1000),(529/10000),0,1⟩ :=
  of_fixed p4010k3 (by decide +kernel)

private def f4011 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4011k8 : fixed f4011 64 8=342598581298 :=
  step (rfl : fixed f4011 64 0=0) (by decide +kernel : part f4011 64 0 8=342598581298)

private theorem p4011k16 : fixed f4011 64 16=3197747460838 :=
  step p4011k8 (by decide +kernel : part f4011 64 8 8=2855148879540)

private theorem p4011k24 : fixed f4011 64 24=7955303248445 :=
  step p4011k16 (by decide +kernel : part f4011 64 16 8=4757555787607)

private theorem p4011k32 : fixed f4011 64 32=12670169271712 :=
  step p4011k24 (by decide +kernel : part f4011 64 24 8=4714866023267)

private theorem p4011k33 : fixed f4011 64 33=13286877164162 :=
  step p4011k32 (by decide +kernel : part f4011 64 32 1=616707892450)

theorem n4011 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,33,0,(613/1000),(63/1250),0,1⟩ :=
  of_fixed p4011k33 (by decide +kernel)

private def f4016 : Frame := frame ((⟨⟨⟨(339/400),(48219/50000)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (47/80)

private theorem p4016k8 : fixed f4016 32 8=193150970630 :=
  step (rfl : fixed f4016 32 0=0) (by decide +kernel : part f4016 32 0 8=193150970630)

private theorem p4016k16 : fixed f4016 32 16=660402970703 :=
  step p4016k8 (by decide +kernel : part f4016 32 8 8=467252000073)

private theorem p4016k19 : fixed f4016 32 19=834375218833 :=
  step p4016k16 (by decide +kernel : part f4016 32 16 3=173972248130)

theorem n4016 : priced ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,19,(47/80),(643/1000),(731/10000),0,1⟩ :=
  of_fixed p4016k19 (by decide +kernel)

private def f4017 : Frame := frame ((⟨⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (43/80)

private theorem p4017k8 : fixed f4017 32 8=182421154707 :=
  step (rfl : fixed f4017 32 0=0) (by decide +kernel : part f4017 32 0 8=182421154707)

private theorem p4017k16 : fixed f4017 32 16=569589271218 :=
  step p4017k8 (by decide +kernel : part f4017 32 8 8=387168116511)

private theorem p4017k21 : fixed f4017 32 21=861378021705 :=
  step p4017k16 (by decide +kernel : part f4017 32 16 5=291788750487)

theorem n4017 : priced ⟨⟨⟨(48219/50000),(173/160)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,21,(43/80),(643/1000),(87/1250),0,1⟩ :=
  of_fixed p4017k21 (by decide +kernel)

private def f4019 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(1/4),(5/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4019k8 : fixed f4019 32 8=171876023100 :=
  step (rfl : fixed f4019 32 0=0) (by decide +kernel : part f4019 32 0 8=171876023100)

private theorem p4019k16 : fixed f4019 32 16=491919572866 :=
  step p4019k8 (by decide +kernel : part f4019 32 8 8=320043549766)

private theorem p4019k21 : fixed f4019 32 21=727515013710 :=
  step p4019k16 (by decide +kernel : part f4019 32 16 5=235595440844)

theorem n4019 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/4),(5/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,21,0,(587/1000),(27/400),0,1⟩ :=
  of_fixed p4019k21 (by decide +kernel)

private def f4020 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(5/16),(3/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4020k8 : fixed f4020 64 8=301408896125 :=
  step (rfl : fixed f4020 64 0=0) (by decide +kernel : part f4020 64 0 8=301408896125)

private theorem p4020k16 : fixed f4020 64 16=1991054491985 :=
  step p4020k8 (by decide +kernel : part f4020 64 8 8=1689645595860)

private theorem p4020k24 : fixed f4020 64 24=3423985330678 :=
  step p4020k16 (by decide +kernel : part f4020 64 16 8=1432930838693)

private theorem p4020k32 : fixed f4020 64 32=4064890654265 :=
  step p4020k24 (by decide +kernel : part f4020 64 24 8=640905323587)

private theorem p4020k40 : fixed f4020 64 40=4607741725281 :=
  step p4020k32 (by decide +kernel : part f4020 64 32 8=542851071016)

private theorem p4020k47 : fixed f4020 64 47=6987257950122 :=
  step p4020k40 (by decide +kernel : part f4020 64 40 7=2379516224841)

theorem n4020 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(5/16),(3/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,47,0,(643/1000),(211/2500),0,1⟩ :=
  of_fixed p4020k47 (by decide +kernel)

end Borcea.HighDrift.Light.L299
