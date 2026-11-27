import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4024 : Frame := frame ((⟨⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4024k8 : fixed f4024 64 8=326230954516 :=
  step (rfl : fixed f4024 64 0=0) (by decide +kernel : part f4024 64 0 8=326230954516)

private theorem p4024k16 : fixed f4024 64 16=2659767172726 :=
  step p4024k8 (by decide +kernel : part f4024 64 8 8=2333536218210)

private theorem p4024k24 : fixed f4024 64 24=5648795917064 :=
  step p4024k16 (by decide +kernel : part f4024 64 16 8=2989028744338)

private theorem p4024k32 : fixed f4024 64 32=7789871375792 :=
  step p4024k24 (by decide +kernel : part f4024 64 24 8=2141075458728)

private theorem p4024k40 : fixed f4024 64 40=10070750396572 :=
  step p4024k32 (by decide +kernel : part f4024 64 32 8=2280879020780)

private theorem p4024k48 : fixed f4024 64 48=15209198708392 :=
  step p4024k40 (by decide +kernel : part f4024 64 40 8=5138448311820)

private theorem p4024k49 : fixed f4024 64 49=16298241025252 :=
  step p4024k48 (by decide +kernel : part f4024 64 48 1=1089042316860)

theorem n4024 : priced ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,49,0,(371/500),(397/5000),0,1⟩ :=
  of_fixed p4024k49 (by decide +kernel)

private def f4025 : Frame := frame ((⟨⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4025k8 : fixed f4025 32 8=139091720169 :=
  step (rfl : fixed f4025 32 0=0) (by decide +kernel : part f4025 32 0 8=139091720169)

private theorem p4025k16 : fixed f4025 32 16=296557998155 :=
  step p4025k8 (by decide +kernel : part f4025 32 8 8=157466277986)

private theorem p4025k24 : fixed f4025 32 24=453827507038 :=
  step p4025k16 (by decide +kernel : part f4025 32 16 8=157269508883)

private theorem p4025k25 : fixed f4025 32 25=510882966065 :=
  step p4025k24 (by decide +kernel : part f4025 32 24 1=57055459027)

theorem n4025 : priced ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,25,0,(371/500),(397/5000),0,1⟩ :=
  of_fixed p4025k25 (by decide +kernel)

private def f4026 : Frame := frame ((⟨⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4026k8 : fixed f4026 64 8=304920536246 :=
  step (rfl : fixed f4026 64 0=0) (by decide +kernel : part f4026 64 0 8=304920536246)

private theorem p4026k16 : fixed f4026 64 16=2076401342804 :=
  step p4026k8 (by decide +kernel : part f4026 64 8 8=1771480806558)

private theorem p4026k24 : fixed f4026 64 24=3669111945886 :=
  step p4026k16 (by decide +kernel : part f4026 64 16 8=1592710603082)

private theorem p4026k32 : fixed f4026 64 32=4423453332840 :=
  step p4026k24 (by decide +kernel : part f4026 64 24 8=754341386954)

private theorem p4026k40 : fixed f4026 64 40=5053292183731 :=
  step p4026k32 (by decide +kernel : part f4026 64 32 8=629838850891)

private theorem p4026k48 : fixed f4026 64 48=7044238629006 :=
  step p4026k40 (by decide +kernel : part f4026 64 40 8=1990946445275)

private theorem p4026k51 : fixed f4026 64 51=8842308678374 :=
  step p4026k48 (by decide +kernel : part f4026 64 48 3=1798070049368)

theorem n4026 : priced ⟨⟨⟨(48219/50000),(173/160)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,51,0,(371/500),(113/1250),0,1⟩ :=
  of_fixed p4026k51 (by decide +kernel)

private def f4027 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4027k8 : fixed f4027 64 8=283106346068 :=
  step (rfl : fixed f4027 64 0=0) (by decide +kernel : part f4027 64 0 8=283106346068)

private theorem p4027k16 : fixed f4027 64 16=1599662144671 :=
  step p4027k8 (by decide +kernel : part f4027 64 8 8=1316555798603)

private theorem p4027k24 : fixed f4027 64 24=2405773771627 :=
  step p4027k16 (by decide +kernel : part f4027 64 16 8=806111626956)

private theorem p4027k32 : fixed f4027 64 32=2647921180770 :=
  step p4027k24 (by decide +kernel : part f4027 64 24 8=242147409143)

private theorem p4027k40 : fixed f4027 64 40=2805489954501 :=
  step p4027k32 (by decide +kernel : part f4027 64 32 8=157568773731)

private theorem p4027k48 : fixed f4027 64 48=3813602314668 :=
  step p4027k40 (by decide +kernel : part f4027 64 40 8=1008112360167)

private theorem p4027k54 : fixed f4027 64 54=6665624785251 :=
  step p4027k48 (by decide +kernel : part f4027 64 48 6=2852022470583)

theorem n4027 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,54,0,(371/500),(1013/10000),0,1⟩ :=
  of_fixed p4027k54 (by decide +kernel)

private def f4028 : Frame := frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4028k8 : fixed f4028 128 8=385568647670 :=
  step (rfl : fixed f4028 128 0=0) (by decide +kernel : part f4028 128 0 8=385568647670)

private theorem p4028k16 : fixed f4028 128 16=5047480277169 :=
  step p4028k8 (by decide +kernel : part f4028 128 8 8=4661911629499)

private theorem p4028k24 : fixed f4028 128 24=18520670373324 :=
  step p4028k16 (by decide +kernel : part f4028 128 16 8=13473190096155)

private theorem p4028k32 : fixed f4028 128 32=38683692727358 :=
  step p4028k24 (by decide +kernel : part f4028 128 24 8=20163022354034)

private theorem p4028k40 : fixed f4028 128 40=58931584668688 :=
  step p4028k32 (by decide +kernel : part f4028 128 32 8=20247891941330)

private theorem p4028k48 : fixed f4028 128 48=74553351218591 :=
  step p4028k40 (by decide +kernel : part f4028 128 40 8=15621766549903)

private theorem p4028k56 : fixed f4028 128 56=84775647768891 :=
  step p4028k48 (by decide +kernel : part f4028 128 48 8=10222296550300)

private theorem p4028k64 : fixed f4028 128 64=90981360783158 :=
  step p4028k56 (by decide +kernel : part f4028 128 56 8=6205713014267)

private theorem p4028k72 : fixed f4028 128 72=94813693907821 :=
  step p4028k64 (by decide +kernel : part f4028 128 64 8=3832333124663)

private theorem p4028k80 : fixed f4028 128 80=97478701895022 :=
  step p4028k72 (by decide +kernel : part f4028 128 72 8=2665007987201)

private theorem p4028k88 : fixed f4028 128 88=99829510313618 :=
  step p4028k80 (by decide +kernel : part f4028 128 80 8=2350808418596)

private theorem p4028k96 : fixed f4028 128 96=102895913615776 :=
  step p4028k88 (by decide +kernel : part f4028 128 88 8=3066403302158)

private theorem p4028k104 : fixed f4028 128 104=110533885514084 :=
  step p4028k96 (by decide +kernel : part f4028 128 96 8=7637971898308)

private theorem p4028k107 : fixed f4028 128 107=119198503169145 :=
  step p4028k104 (by decide +kernel : part f4028 128 104 3=8664617655061)

theorem n4028 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(1/4),(1/2)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,128,107,0,(867/1000),(529/10000),0,1⟩ :=
  of_fixed p4028k107 (by decide +kernel)

private def f4029 : Frame := frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4029k8 : fixed f4029 32 8=168575065186 :=
  step (rfl : fixed f4029 32 0=0) (by decide +kernel : part f4029 32 0 8=168575065186)

private theorem p4029k16 : fixed f4029 32 16=387855408790 :=
  step p4029k8 (by decide +kernel : part f4029 32 8 8=219280343604)

private theorem p4029k24 : fixed f4029 32 24=410949693306 :=
  step p4029k16 (by decide +kernel : part f4029 32 16 8=23094284516)

private theorem p4029k27 : fixed f4029 32 27=417821610822 :=
  step p4029k24 (by decide +kernel : part f4029 32 24 3=6871917516)

theorem n4029 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨0,(1/2)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,27,0,1,(79/2000),0,1⟩ :=
  of_fixed p4029k27 (by decide +kernel)

end Borcea.HighDrift.Light.L299
