import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f9 : Frame := frame ((⟨⟨⟨(19/50),(491/800)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p9k8 : fixed f9 64 8=370549553949 :=
  step (rfl : fixed f9 64 0=0) (by decide +kernel : part f9 64 0 8=370549553949)

private theorem p9k16 : fixed f9 64 16=4298020146206 :=
  step p9k8 (by decide +kernel : part f9 64 8 8=3927470592257)

private theorem p9k24 : fixed f9 64 24=13441791252535 :=
  step p9k16 (by decide +kernel : part f9 64 16 8=9143771106329)

private theorem p9k32 : fixed f9 64 32=24239027519951 :=
  step p9k24 (by decide +kernel : part f9 64 24 8=10797236267416)

private theorem p9k38 : fixed f9 64 38=31445780799531 :=
  step p9k32 (by decide +kernel : part f9 64 32 6=7206753279580)

theorem n9 : priced ⟨⟨⟨(19/50),(491/800)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,38,0,1,(91/2500),0,1⟩ :=
  of_fixed p9k38 (by decide +kernel)

private def f17 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(3/8),(1/2)⟩,⟨(9/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (7/10)

private theorem p17k8 : fixed f17 16 8=48845662796 :=
  step (rfl : fixed f17 16 0=0) (by decide +kernel : part f17 16 0 8=48845662796)

private theorem p17k11 : fixed f17 16 11=67456877638 :=
  step p17k8 (by decide +kernel : part f17 16 8 3=18611214842)

theorem n17 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(3/8),(1/2)⟩,⟨(9/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,16,11,(7/10),(371/500),(751/10000),0,1⟩ :=
  of_fixed p17k11 (by decide +kernel)

private def f18 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(3/8),(1/2)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (13/20)

private theorem p18k6 : fixed f18 8 6=5708371655 :=
  step (rfl : fixed f18 8 0=0) (by decide +kernel : part f18 8 0 6=5708371655)

theorem n18 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(3/8),(1/2)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,8,6,(13/20),(867/1000),(81/1250),0,1⟩ :=
  of_fixed p18k6 (by decide +kernel)

private def f23 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(9/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (53/80)

private theorem p23k8 : fixed f23 128 8=389285449088 :=
  step (rfl : fixed f23 128 0=0) (by decide +kernel : part f23 128 0 8=389285449088)

private theorem p23k16 : fixed f23 128 16=5266047184519 :=
  step p23k8 (by decide +kernel : part f23 128 8 8=4876761735431)

private theorem p23k24 : fixed f23 128 24=20397913799460 :=
  step p23k16 (by decide +kernel : part f23 128 16 8=15131866614941)

private theorem p23k32 : fixed f23 128 32=45779568791000 :=
  step p23k24 (by decide +kernel : part f23 128 24 8=25381654991540)

private theorem p23k40 : fixed f23 128 40=75859223653291 :=
  step p23k32 (by decide +kernel : part f23 128 32 8=30079654862291)

private theorem p23k48 : fixed f23 128 48=105018873593252 :=
  step p23k40 (by decide +kernel : part f23 128 40 8=29159649939961)

private theorem p23k56 : fixed f23 128 56=130903861891685 :=
  step p23k48 (by decide +kernel : part f23 128 48 8=25884988298433)

private theorem p23k64 : fixed f23 128 64=154307823596408 :=
  step p23k56 (by decide +kernel : part f23 128 56 8=23403961704723)

private theorem p23k72 : fixed f23 128 72=178396642282410 :=
  step p23k64 (by decide +kernel : part f23 128 64 8=24088818686002)

private theorem p23k80 : fixed f23 128 80=210283112611089 :=
  step p23k72 (by decide +kernel : part f23 128 72 8=31886470328679)

private theorem p23k88 : fixed f23 128 88=248570678667519 :=
  step p23k80 (by decide +kernel : part f23 128 80 8=38287566056430)

private theorem p23k93 : fixed f23 128 93=276887668101912 :=
  step p23k88 (by decide +kernel : part f23 128 88 5=28316989434393)

theorem n23 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(9/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,128,93,(53/80),(671/1000),(801/10000),0,1⟩ :=
  of_fixed p23k93 (by decide +kernel)

private def f24 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(3/8),(1/2)⟩,⟨(9/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (51/80)

private theorem p24k8 : fixed f24 16 8=36778819688 :=
  step (rfl : fixed f24 16 0=0) (by decide +kernel : part f24 16 0 8=36778819688)

private theorem p24k12 : fixed f24 16 12=52754251840 :=
  step p24k8 (by decide +kernel : part f24 16 8 4=15975432152)

theorem n24 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(3/8),(1/2)⟩,⟨(9/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,16,12,(51/80),(371/500),(371/5000),0,1⟩ :=
  of_fixed p24k12 (by decide +kernel)

private def f25 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (3/5)

private theorem p25k6 : fixed f25 8 6=3791228436 :=
  step (rfl : fixed f25 8 0=0) (by decide +kernel : part f25 8 0 6=3791228436)

theorem n25 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(1/4),(1/2)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,8,6,(3/5),(867/1000),(657/10000),0,1⟩ :=
  of_fixed p25k6 (by decide +kernel)

end Borcea.HighDrift.Light.L299
