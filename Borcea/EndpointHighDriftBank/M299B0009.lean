import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f138 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p138k8 : fixed f138 64 8=360870188162 :=
  step (rfl : fixed f138 64 0=0) (by decide +kernel : part f138 64 0 8=360870188162)

private theorem p138k16 : fixed f138 64 16=3922237174196 :=
  step p138k8 (by decide +kernel : part f138 64 8 8=3561366986034)

private theorem p138k24 : fixed f138 64 24=11701879314317 :=
  step p138k16 (by decide +kernel : part f138 64 16 8=7779642140121)

private theorem p138k32 : fixed f138 64 32=21736578360365 :=
  step p138k24 (by decide +kernel : part f138 64 24 8=10034699046048)

private theorem p138k40 : fixed f138 64 40=35808518403308 :=
  step p138k32 (by decide +kernel : part f138 64 32 8=14071940042943)

private theorem p138k47 : fixed f138 64 47=45593882890053 :=
  step p138k40 (by decide +kernel : part f138 64 40 7=9785364486745)

theorem n138 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,64,47,0,(437/500),(2289/10000),0,1⟩ :=
  of_fixed p138k47 (by decide +kernel)

private def f139 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(95313/100000)⟩,⟨(2/5),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p139k8 : fixed f139 32 8=250041053949 :=
  step (rfl : fixed f139 32 0=0) (by decide +kernel : part f139 32 0 8=250041053949)

private theorem p139k16 : fixed f139 32 16=1294187834336 :=
  step p139k8 (by decide +kernel : part f139 32 8 8=1044146780387)

private theorem p139k24 : fixed f139 32 24=3072108140636 :=
  step p139k16 (by decide +kernel : part f139 32 16 8=1777920306300)

theorem n139 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(95313/100000)⟩,⟨(2/5),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,32,24,0,(927/1000),(2103/10000),0,1⟩ :=
  of_fixed p139k24 (by decide +kernel)

private def f141 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p141k8 : fixed f141 128 8=397392401832 :=
  step (rfl : fixed f141 128 0=0) (by decide +kernel : part f141 128 0 8=397392401832)

private theorem p141k16 : fixed f141 128 16=5746168341200 :=
  step p141k8 (by decide +kernel : part f141 128 8 8=5348775939368)

private theorem p141k24 : fixed f141 128 24=24632443929697 :=
  step p141k16 (by decide +kernel : part f141 128 16 8=18886275588497)

private theorem p141k32 : fixed f141 128 32=62330619570085 :=
  step p141k24 (by decide +kernel : part f141 128 24 8=37698175640388)

private theorem p141k40 : fixed f141 128 40=116580403718599 :=
  step p141k32 (by decide +kernel : part f141 128 32 8=54249784148514)

private theorem p141k48 : fixed f141 128 48=179657184175038 :=
  step p141k40 (by decide +kernel : part f141 128 40 8=63076780456439)

private theorem p141k56 : fixed f141 128 56=243414097507851 :=
  step p141k48 (by decide +kernel : part f141 128 48 8=63756913332813)

private theorem p141k64 : fixed f141 128 64=302952572322725 :=
  step p141k56 (by decide +kernel : part f141 128 56 8=59538474814874)

private theorem p141k72 : fixed f141 128 72=357561545184985 :=
  step p141k64 (by decide +kernel : part f141 128 64 8=54608972862260)

private theorem p141k80 : fixed f141 128 80=410311695575835 :=
  step p141k72 (by decide +kernel : part f141 128 72 8=52750150390850)

private theorem p141k88 : fixed f141 128 88=468791356141209 :=
  step p141k80 (by decide +kernel : part f141 128 80 8=58479660565374)

private theorem p141k96 : fixed f141 128 96=551971106095585 :=
  step p141k88 (by decide +kernel : part f141 128 88 8=83179749954376)

private theorem p141k102 : fixed f141 128 102=660535724988027 :=
  step p141k96 (by decide +kernel : part f141 128 96 6=108564618892442)

theorem n141 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ ⟨.gaussian,128,102,0,(467/500),(519/2500),0,1⟩ :=
  of_fixed p141k102 (by decide +kernel)

private def f146 : Frame := frame ((⟨⟨⟨(19/50),(39461/100000)⟩,⟨(95313/100000),(48047/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,325⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p146k8 : fixed f146 64 8=363863013397 :=
  step (rfl : fixed f146 64 0=0) (by decide +kernel : part f146 64 0 8=363863013397)

private theorem p146k16 : fixed f146 64 16=4052099694647 :=
  step p146k8 (by decide +kernel : part f146 64 8 8=3688236681250)

private theorem p146k24 : fixed f146 64 24=12473444530565 :=
  step p146k16 (by decide +kernel : part f146 64 16 8=8421344835918)

private theorem p146k32 : fixed f146 64 32=23881596968087 :=
  step p146k24 (by decide +kernel : part f146 64 24 8=11408152437522)

private theorem p146k40 : fixed f146 64 40=40317074557813 :=
  step p146k32 (by decide +kernel : part f146 64 32 8=16435477589726)

private theorem p146k48 : fixed f146 64 48=54023542972508 :=
  step p146k40 (by decide +kernel : part f146 64 40 8=13706468414695)

private theorem p146k49 : fixed f146 64 49=56234795842488 :=
  step p146k48 (by decide +kernel : part f146 64 48 1=2211252869980)

theorem n146 : priced ⟨⟨⟨(19/50),(39461/100000)⟩,⟨(95313/100000),(48047/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,325⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,64,49,0,(877/1000),(142/625),0,1⟩ :=
  of_fixed p146k49 (by decide +kernel)

private def f148 : Frame := frame ((⟨⟨⟨(19/50),(39461/100000)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p148k8 : fixed f148 128 8=397302203734 :=
  step (rfl : fixed f148 128 0=0) (by decide +kernel : part f148 128 0 8=397302203734)

private theorem p148k16 : fixed f148 128 16=5745843958169 :=
  step p148k8 (by decide +kernel : part f148 128 8 8=5348541754435)

private theorem p148k24 : fixed f148 128 24=24708210284088 :=
  step p148k16 (by decide +kernel : part f148 128 16 8=18962366325919)

private theorem p148k32 : fixed f148 128 32=63125989662697 :=
  step p148k24 (by decide +kernel : part f148 128 24 8=38417779378609)

private theorem p148k40 : fixed f148 128 40=120418675784038 :=
  step p148k32 (by decide +kernel : part f148 128 32 8=57292686121341)

private theorem p148k48 : fixed f148 128 48=191766622364333 :=
  step p148k40 (by decide +kernel : part f148 128 40 8=71347946580295)

private theorem p148k56 : fixed f148 128 56=272674980469660 :=
  step p148k48 (by decide +kernel : part f148 128 48 8=80908358105327)

private theorem p148k64 : fixed f148 128 64=362633496207750 :=
  step p148k56 (by decide +kernel : part f148 128 56 8=89958515738090)

private theorem p148k72 : fixed f148 128 72=467999168581790 :=
  step p148k64 (by decide +kernel : part f148 128 64 8=105365672374040)

private theorem p148k80 : fixed f148 128 80=604414567592596 :=
  step p148k72 (by decide +kernel : part f148 128 72 8=136415399010806)

private theorem p148k88 : fixed f148 128 88=701152691500548 :=
  step p148k80 (by decide +kernel : part f148 128 80 8=96738123907952)

private theorem p148k96 : fixed f148 128 96=792852210468660 :=
  step p148k88 (by decide +kernel : part f148 128 88 8=91699518968112)

private theorem p148k103 : fixed f148 128 103=917474641082266 :=
  step p148k96 (by decide +kernel : part f148 128 96 7=124622430613606)

theorem n148 : priced ⟨⟨⟨(19/50),(39461/100000)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,103,0,(881/1000),(113/500),0,1⟩ :=
  of_fixed p148k103 (by decide +kernel)

private def f149 : Frame := frame ((⟨⟨⟨(19/50),(39461/100000)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨312,325⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p149k8 : fixed f149 64 8=361561729106 :=
  step (rfl : fixed f149 64 0=0) (by decide +kernel : part f149 64 0 8=361561729106)

private theorem p149k16 : fixed f149 64 16=3952068858851 :=
  step p149k8 (by decide +kernel : part f149 64 8 8=3590507129745)

private theorem p149k24 : fixed f149 64 24=11875875331333 :=
  step p149k16 (by decide +kernel : part f149 64 16 8=7923806472482)

private theorem p149k32 : fixed f149 64 32=22208992674432 :=
  step p149k24 (by decide +kernel : part f149 64 24 8=10333117343099)

private theorem p149k40 : fixed f149 64 40=36748671249524 :=
  step p149k32 (by decide +kernel : part f149 64 32 8=14539678575092)

private theorem p149k48 : fixed f149 64 48=48364812545960 :=
  step p149k40 (by decide +kernel : part f149 64 40 8=11616141296436)

private theorem p149k52 : fixed f149 64 52=57814925912910 :=
  step p149k48 (by decide +kernel : part f149 64 48 4=9450113366950)

theorem n149 : priced ⟨⟨⟨(19/50),(39461/100000)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨312,325⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,64,52,0,(881/1000),(2263/10000),0,1⟩ :=
  of_fixed p149k52 (by decide +kernel)

end Borcea.HighDrift.Light.L299
