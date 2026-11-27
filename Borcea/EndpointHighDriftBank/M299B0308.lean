import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3982 : Frame := frame ((⟨⟨⟨(78907/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3982k8 : fixed f3982 64 8=169996261405 :=
  step (rfl : fixed f3982 64 0=0) (by decide +kernel : part f3982 64 0 8=169996261405)

private theorem p3982k16 : fixed f3982 64 16=370384492824 :=
  step p3982k8 (by decide +kernel : part f3982 64 8 8=200388231419)

private theorem p3982k24 : fixed f3982 64 24=377944482880 :=
  step p3982k16 (by decide +kernel : part f3982 64 16 8=7559990056)

private theorem p3982k32 : fixed f3982 64 32=377981597452 :=
  step p3982k24 (by decide +kernel : part f3982 64 24 8=37114572)

private theorem p3982k40 : fixed f3982 64 40=377984620300 :=
  step p3982k32 (by decide +kernel : part f3982 64 32 8=3022848)

private theorem p3982k48 : fixed f3982 64 48=377990117132 :=
  step p3982k40 (by decide +kernel : part f3982 64 40 8=5496832)

private theorem p3982k56 : fixed f3982 64 56=379263051842 :=
  step p3982k48 (by decide +kernel : part f3982 64 48 8=1272934710)

private theorem p3982k61 : fixed f3982 64 61=2394436890251 :=
  step p3982k56 (by decide +kernel : part f3982 64 56 5=2015173838409)

theorem n3982 : priced ⟨⟨⟨(78907/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(1941/10000),0,1⟩ :=
  of_fixed p3982k61 (by decide +kernel)

private def f3984 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3984k8 : fixed f3984 64 8=223647881612 :=
  step (rfl : fixed f3984 64 0=0) (by decide +kernel : part f3984 64 0 8=223647881612)

private theorem p3984k16 : fixed f3984 64 16=746887901793 :=
  step p3984k8 (by decide +kernel : part f3984 64 8 8=523240020181)

private theorem p3984k24 : fixed f3984 64 24=827191341056 :=
  step p3984k16 (by decide +kernel : part f3984 64 16 8=80303439263)

private theorem p3984k32 : fixed f3984 64 32=829761909905 :=
  step p3984k24 (by decide +kernel : part f3984 64 24 8=2570568849)

private theorem p3984k40 : fixed f3984 64 40=829831413639 :=
  step p3984k32 (by decide +kernel : part f3984 64 32 8=69503734)

private theorem p3984k48 : fixed f3984 64 48=829846667672 :=
  step p3984k40 (by decide +kernel : part f3984 64 40 8=15254033)

private theorem p3984k56 : fixed f3984 64 56=830573925045 :=
  step p3984k48 (by decide +kernel : part f3984 64 48 8=727257373)

private theorem p3984k61 : fixed f3984 64 61=1664773056943 :=
  step p3984k56 (by decide +kernel : part f3984 64 56 5=834199131898)

theorem n3984 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(151/1000),0,1⟩ :=
  of_fixed p3984k61 (by decide +kernel)

private def f3985 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3985k8 : fixed f3985 32 8=31459817236 :=
  step (rfl : fixed f3985 32 0=0) (by decide +kernel : part f3985 32 0 8=31459817236)

private theorem p3985k16 : fixed f3985 32 16=32393121994 :=
  step p3985k8 (by decide +kernel : part f3985 32 8 8=933304758)

private theorem p3985k24 : fixed f3985 32 24=32393654474 :=
  step p3985k16 (by decide +kernel : part f3985 32 16 8=532480)

private theorem p3985k31 : fixed f3985 32 31=225444452612 :=
  step p3985k24 (by decide +kernel : part f3985 32 24 7=193050798138)

theorem n3985 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,32,31,0,1,(899/5000),0,1⟩ :=
  of_fixed p3985k31 (by decide +kernel)

private def f3987 : Frame := frame ((⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3987k8 : fixed f3987 16 8=30494378057 :=
  step (rfl : fixed f3987 16 0=0) (by decide +kernel : part f3987 16 0 8=30494378057)

private theorem p3987k14 : fixed f3987 16 14=41974921486 :=
  step p3987k8 (by decide +kernel : part f3987 16 8 6=11480543429)

theorem n3987 : priced ⟨⟨⟨(491/800),(339/400)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,14,0,1,(767/10000),0,1⟩ :=
  of_fixed p3987k14 (by decide +kernel)

private def f3989 : Frame := frame ((⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3989k7 : fixed f3989 8 7=1798257181 :=
  step (rfl : fixed f3989 8 0=0) (by decide +kernel : part f3989 8 0 7=1798257181)

theorem n3989 : priced ⟨⟨⟨(491/800),(339/400)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,8,7,0,1,(23/200),0,1⟩ :=
  of_fixed p3989k7 (by decide +kernel)

private def f3990 : Frame := frame ((⟨⟨⟨(491/800),(339/400)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3990k8 : fixed f3990 64 8=262455200001 :=
  step (rfl : fixed f3990 64 0=0) (by decide +kernel : part f3990 64 0 8=262455200001)

private theorem p3990k16 : fixed f3990 64 16=1215304548879 :=
  step p3990k8 (by decide +kernel : part f3990 64 8 8=952849348878)

private theorem p3990k24 : fixed f3990 64 24=1546487542843 :=
  step p3990k16 (by decide +kernel : part f3990 64 16 8=331182993964)

private theorem p3990k32 : fixed f3990 64 32=1578195331186 :=
  step p3990k24 (by decide +kernel : part f3990 64 24 8=31707788343)

private theorem p3990k40 : fixed f3990 64 40=1580439395354 :=
  step p3990k32 (by decide +kernel : part f3990 64 32 8=2244064168)

private theorem p3990k48 : fixed f3990 64 48=1580902676149 :=
  step p3990k40 (by decide +kernel : part f3990 64 40 8=463280795)

private theorem p3990k56 : fixed f3990 64 56=1583521991559 :=
  step p3990k48 (by decide +kernel : part f3990 64 48 8=2619315410)

private theorem p3990k63 : fixed f3990 64 63=3373145148378 :=
  step p3990k56 (by decide +kernel : part f3990 64 56 7=1789623156819)

theorem n3990 : priced ⟨⟨⟨(491/800),(339/400)⟩,⟨(7/8),1⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,63,0,1,(671/5000),0,1⟩ :=
  of_fixed p3990k63 (by decide +kernel)

end Borcea.HighDrift.Light.L299
