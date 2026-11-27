import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f95 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (71/80)

private theorem p95k8 : fixed f95 32 8=251841288271 :=
  step (rfl : fixed f95 32 0=0) (by decide +kernel : part f95 32 0 8=251841288271)

private theorem p95k16 : fixed f95 32 16=1386817310514 :=
  step p95k8 (by decide +kernel : part f95 32 8 8=1134976022243)

private theorem p95k22 : fixed f95 32 22=2707176008932 :=
  step p95k16 (by decide +kernel : part f95 32 16 6=1320358698418)

theorem n95 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,(71/80),(111/125),(161/2000),0,1⟩ :=
  of_fixed p95k22 (by decide +kernel)

private def f96 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p96k8 : fixed f96 32 8=262197604829 :=
  step (rfl : fixed f96 32 0=0) (by decide +kernel : part f96 32 0 8=262197604829)

private theorem p96k16 : fixed f96 32 16=1447974020715 :=
  step p96k8 (by decide +kernel : part f96 32 8 8=1185776415886)

private theorem p96k22 : fixed f96 32 22=2644498399486 :=
  step p96k16 (by decide +kernel : part f96 32 16 6=1196524378771)

theorem n96 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,22,0,(491/500),(89/1250),0,1⟩ :=
  of_fixed p96k22 (by decide +kernel)

private def f98 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) (71/80)

private theorem p98k8 : fixed f98 128 8=396142479000 :=
  step (rfl : fixed f98 128 0=0) (by decide +kernel : part f98 128 0 8=396142479000)

private theorem p98k16 : fixed f98 128 16=5674399433085 :=
  step p98k8 (by decide +kernel : part f98 128 8 8=5278256954085)

private theorem p98k24 : fixed f98 128 24=24033353385279 :=
  step p98k16 (by decide +kernel : part f98 128 16 8=18358953952194)

private theorem p98k32 : fixed f98 128 32=60234543177784 :=
  step p98k24 (by decide +kernel : part f98 128 24 8=36201189792505)

private theorem p98k40 : fixed f98 128 40=112467259338275 :=
  step p98k32 (by decide +kernel : part f98 128 32 8=52232716160491)

private theorem p98k48 : fixed f98 128 48=175205301816282 :=
  step p98k40 (by decide +kernel : part f98 128 40 8=62738042478007)

private theorem p98k56 : fixed f98 128 56=243861393245503 :=
  step p98k48 (by decide +kernel : part f98 128 48 8=68656091429221)

private theorem p98k64 : fixed f98 128 64=317895233473451 :=
  step p98k56 (by decide +kernel : part f98 128 56 8=74033840227948)

private theorem p98k72 : fixed f98 128 72=402867113185277 :=
  step p98k64 (by decide +kernel : part f98 128 64 8=84971879711826)

private theorem p98k80 : fixed f98 128 80=513287894492452 :=
  step p98k72 (by decide +kernel : part f98 128 72 8=110420781307175)

private theorem p98k87 : fixed f98 128 87=583559558493228 :=
  step p98k80 (by decide +kernel : part f98 128 80 7=70271664000776)

theorem n98 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,87,(71/80),(111/125),(187/2500),0,1⟩ :=
  of_fixed p98k87 (by decide +kernel)

private def f99 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p99k8 : fixed f99 16 8=70195455909 :=
  step (rfl : fixed f99 16 0=0) (by decide +kernel : part f99 16 0 8=70195455909)

private theorem p99k11 : fixed f99 16 11=110962871662 :=
  step p99k8 (by decide +kernel : part f99 16 8 3=40767415753)

theorem n99 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(3/4),(7/8)⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,16,11,0,(491/500),(89/1250),0,1⟩ :=
  of_fixed p99k11 (by decide +kernel)

private def f103 : Frame := frame ((⟨⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p103k8 : fixed f103 64 8=362071881356 :=
  step (rfl : fixed f103 64 0=0) (by decide +kernel : part f103 64 0 8=362071881356)

private theorem p103k16 : fixed f103 64 16=3972991839935 :=
  step p103k8 (by decide +kernel : part f103 64 8 8=3610919958579)

private theorem p103k24 : fixed f103 64 24=12004130037805 :=
  step p103k16 (by decide +kernel : part f103 64 16 8=8031138197870)

private theorem p103k32 : fixed f103 64 32=22596023971345 :=
  step p103k24 (by decide +kernel : part f103 64 24 8=10591893933540)

private theorem p103k40 : fixed f103 64 40=37862286701999 :=
  step p103k32 (by decide +kernel : part f103 64 32 8=15266262730654)

private theorem p103k45 : fixed f103 64 45=46264538205337 :=
  step p103k40 (by decide +kernel : part f103 64 40 5=8402251503338)

theorem n103 : priced ⟨⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,45,0,(491/500),(411/5000),0,1⟩ :=
  of_fixed p103k45 (by decide +kernel)

private def f104 : Frame := frame ((⟨⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p104k8 : fixed f104 32 8=241011606649 :=
  step (rfl : fixed f104 32 0=0) (by decide +kernel : part f104 32 0 8=241011606649)

private theorem p104k16 : fixed f104 32 16=1217855622342 :=
  step p104k8 (by decide +kernel : part f104 32 8 8=976844015693)

private theorem p104k23 : fixed f104 32 23=2443228003101 :=
  step p104k16 (by decide +kernel : part f104 32 16 7=1225372380759)

theorem n104 : priced ⟨⟨⟨(10961/25000),(23383/50000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,32,23,0,(491/500),(411/5000),0,1⟩ :=
  of_fixed p104k23 (by decide +kernel)

end Borcea.HighDrift.Light.L299
