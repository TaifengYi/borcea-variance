import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3766 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3766k8 : fixed f3766 64 8=323801084154 :=
  step (rfl : fixed f3766 64 0=0) (by decide +kernel : part f3766 64 0 8=323801084154)

private theorem p3766k16 : fixed f3766 64 16=2589828401577 :=
  step p3766k8 (by decide +kernel : part f3766 64 8 8=2266027317423)

private theorem p3766k24 : fixed f3766 64 24=5373933797217 :=
  step p3766k16 (by decide +kernel : part f3766 64 16 8=2784105395640)

private theorem p3766k32 : fixed f3766 64 32=7240602909142 :=
  step p3766k24 (by decide +kernel : part f3766 64 24 8=1866669111925)

private theorem p3766k40 : fixed f3766 64 40=9040317098447 :=
  step p3766k32 (by decide +kernel : part f3766 64 32 8=1799714189305)

private theorem p3766k48 : fixed f3766 64 48=10221141980052 :=
  step p3766k40 (by decide +kernel : part f3766 64 40 8=1180824881605)

private theorem p3766k56 : fixed f3766 64 56=15070150469931 :=
  step p3766k48 (by decide +kernel : part f3766 64 48 8=4849008489879)

private theorem p3766k58 : fixed f3766 64 58=21345870435971 :=
  step p3766k56 (by decide +kernel : part f3766 64 56 2=6275719966040)

theorem n3766 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,58,0,1,(2233/10000),(27/100),(417/1000)⟩ :=
  of_fixed p3766k58 (by decide +kernel)

private def f3767 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3767k8 : fixed f3767 64 8=320426645846 :=
  step (rfl : fixed f3767 64 0=0) (by decide +kernel : part f3767 64 0 8=320426645846)

private theorem p3767k16 : fixed f3767 64 16=2491221261356 :=
  step p3767k8 (by decide +kernel : part f3767 64 8 8=2170794615510)

private theorem p3767k24 : fixed f3767 64 24=5015246293058 :=
  step p3767k16 (by decide +kernel : part f3767 64 16 8=2524025031702)

private theorem p3767k32 : fixed f3767 64 32=6601458593635 :=
  step p3767k24 (by decide +kernel : part f3767 64 24 8=1586212300577)

private theorem p3767k40 : fixed f3767 64 40=8069035108012 :=
  step p3767k32 (by decide +kernel : part f3767 64 32 8=1467576514377)

private theorem p3767k48 : fixed f3767 64 48=8987190315089 :=
  step p3767k40 (by decide +kernel : part f3767 64 40 8=918155207077)

private theorem p3767k56 : fixed f3767 64 56=12896904461877 :=
  step p3767k48 (by decide +kernel : part f3767 64 48 8=3909714146788)

private theorem p3767k58 : fixed f3767 64 58=18220128377122 :=
  step p3767k56 (by decide +kernel : part f3767 64 56 2=5323223915245)

theorem n3767 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,58,0,1,(2121/10000),(27/100),(52/125)⟩ :=
  of_fixed p3767k58 (by decide +kernel)

private def f3771 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0

private theorem p3771k8 : fixed f3771 64 8=332114694881 :=
  step (rfl : fixed f3771 64 0=0) (by decide +kernel : part f3771 64 0 8=332114694881)

private theorem p3771k16 : fixed f3771 64 16=2847865086457 :=
  step p3771k8 (by decide +kernel : part f3771 64 8 8=2515750391576)

private theorem p3771k24 : fixed f3771 64 24=6381029259529 :=
  step p3771k16 (by decide +kernel : part f3771 64 16 8=3533164173072)

private theorem p3771k32 : fixed f3771 64 32=9146563112158 :=
  step p3771k24 (by decide +kernel : part f3771 64 24 8=2765533852629)

private theorem p3771k40 : fixed f3771 64 40=12076623992295 :=
  step p3771k32 (by decide +kernel : part f3771 64 32 8=2930060880137)

private theorem p3771k48 : fixed f3771 64 48=14048634411064 :=
  step p3771k40 (by decide +kernel : part f3771 64 40 8=1972010418769)

private theorem p3771k56 : fixed f3771 64 56=21362934860257 :=
  step p3771k48 (by decide +kernel : part f3771 64 48 8=7314300449193)

private theorem p3771k58 : fixed f3771 64 58=29809990018307 :=
  step p3771k56 (by decide +kernel : part f3771 64 56 2=8447055158050)

theorem n3771 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.split,64,58,0,1,(123/625),(27/100),(83/200)⟩ :=
  of_fixed p3771k58 (by decide +kernel)

private def f3772 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0

private theorem p3772k8 : fixed f3772 64 8=323801084154 :=
  step (rfl : fixed f3772 64 0=0) (by decide +kernel : part f3772 64 0 8=323801084154)

private theorem p3772k16 : fixed f3772 64 16=2589828401577 :=
  step p3772k8 (by decide +kernel : part f3772 64 8 8=2266027317423)

private theorem p3772k24 : fixed f3772 64 24=5373933797217 :=
  step p3772k16 (by decide +kernel : part f3772 64 16 8=2784105395640)

private theorem p3772k32 : fixed f3772 64 32=7240602909142 :=
  step p3772k24 (by decide +kernel : part f3772 64 24 8=1866669111925)

private theorem p3772k40 : fixed f3772 64 40=9040317098447 :=
  step p3772k32 (by decide +kernel : part f3772 64 32 8=1799714189305)

private theorem p3772k48 : fixed f3772 64 48=10221141980052 :=
  step p3772k40 (by decide +kernel : part f3772 64 40 8=1180824881605)

private theorem p3772k56 : fixed f3772 64 56=15070150469931 :=
  step p3772k48 (by decide +kernel : part f3772 64 48 8=4849008489879)

private theorem p3772k58 : fixed f3772 64 58=21345870435971 :=
  step p3772k56 (by decide +kernel : part f3772 64 56 2=6275719966040)

theorem n3772 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.radial,64,58,0,1,(2099/10000),0,1⟩ :=
  of_fixed p3772k58 (by decide +kernel)

private def f3773 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0

private theorem p3773k8 : fixed f3773 64 8=320426645846 :=
  step (rfl : fixed f3773 64 0=0) (by decide +kernel : part f3773 64 0 8=320426645846)

private theorem p3773k16 : fixed f3773 64 16=2491221261356 :=
  step p3773k8 (by decide +kernel : part f3773 64 8 8=2170794615510)

private theorem p3773k24 : fixed f3773 64 24=5015246293058 :=
  step p3773k16 (by decide +kernel : part f3773 64 16 8=2524025031702)

private theorem p3773k32 : fixed f3773 64 32=6601458593635 :=
  step p3773k24 (by decide +kernel : part f3773 64 24 8=1586212300577)

private theorem p3773k40 : fixed f3773 64 40=8069035108012 :=
  step p3773k32 (by decide +kernel : part f3773 64 32 8=1467576514377)

private theorem p3773k48 : fixed f3773 64 48=8987190315089 :=
  step p3773k40 (by decide +kernel : part f3773 64 40 8=918155207077)

private theorem p3773k56 : fixed f3773 64 56=12896904461877 :=
  step p3773k48 (by decide +kernel : part f3773 64 48 8=3909714146788)

private theorem p3773k58 : fixed f3773 64 58=18220128377122 :=
  step p3773k56 (by decide +kernel : part f3773 64 56 2=5323223915245)

theorem n3773 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.radial,64,58,0,1,(2007/10000),0,1⟩ :=
  of_fixed p3773k58 (by decide +kernel)

private def f3779 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0

private theorem p3779k8 : fixed f3779 64 8=332114694881 :=
  step (rfl : fixed f3779 64 0=0) (by decide +kernel : part f3779 64 0 8=332114694881)

private theorem p3779k16 : fixed f3779 64 16=2847865086457 :=
  step p3779k8 (by decide +kernel : part f3779 64 8 8=2515750391576)

private theorem p3779k24 : fixed f3779 64 24=6381029259529 :=
  step p3779k16 (by decide +kernel : part f3779 64 16 8=3533164173072)

private theorem p3779k32 : fixed f3779 64 32=9146563112158 :=
  step p3779k24 (by decide +kernel : part f3779 64 24 8=2765533852629)

private theorem p3779k40 : fixed f3779 64 40=12076623992295 :=
  step p3779k32 (by decide +kernel : part f3779 64 32 8=2930060880137)

private theorem p3779k48 : fixed f3779 64 48=14048634411064 :=
  step p3779k40 (by decide +kernel : part f3779 64 40 8=1972010418769)

private theorem p3779k56 : fixed f3779 64 56=21362934860257 :=
  step p3779k48 (by decide +kernel : part f3779 64 48 8=7314300449193)

private theorem p3779k58 : fixed f3779 64 58=29809990018307 :=
  step p3779k56 (by decide +kernel : part f3779 64 56 2=8447055158050)

theorem n3779 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,8,16⟩ ⟨.radial,64,58,0,(949/1000),(2197/10000),0,1⟩ :=
  of_fixed p3779k58 (by decide +kernel)

end Borcea.HighDrift.Light.L299
