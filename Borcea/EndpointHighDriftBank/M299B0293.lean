import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3790 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3790k8 : fixed f3790 64 8=301560843943 :=
  step (rfl : fixed f3790 64 0=0) (by decide +kernel : part f3790 64 0 8=301560843943)

private theorem p3790k16 : fixed f3790 64 16=1998260115806 :=
  step p3790k8 (by decide +kernel : part f3790 64 8 8=1696699271863)

private theorem p3790k24 : fixed f3790 64 24=3434331962026 :=
  step p3790k16 (by decide +kernel : part f3790 64 16 8=1436071846220)

private theorem p3790k32 : fixed f3790 64 32=4053991037344 :=
  step p3790k24 (by decide +kernel : part f3790 64 24 8=619659075318)

private theorem p3790k40 : fixed f3790 64 40=4506586652384 :=
  step p3790k32 (by decide +kernel : part f3790 64 32 8=452595615040)

private theorem p3790k48 : fixed f3790 64 48=4780912086164 :=
  step p3790k40 (by decide +kernel : part f3790 64 40 8=274325433780)

private theorem p3790k56 : fixed f3790 64 56=6280490651344 :=
  step p3790k48 (by decide +kernel : part f3790 64 48 8=1499578565180)

private theorem p3790k59 : fixed f3790 64 59=12255825766729 :=
  step p3790k56 (by decide +kernel : part f3790 64 56 3=5975335115385)

theorem n3790 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.radial,64,59,0,1,(2441/10000),0,1⟩ :=
  of_fixed p3790k59 (by decide +kernel)

private def f3794 : Frame := frame ((⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3794k8 : fixed f3794 64 8=315265301744 :=
  step (rfl : fixed f3794 64 0=0) (by decide +kernel : part f3794 64 0 8=315265301744)

private theorem p3794k16 : fixed f3794 64 16=2346577506728 :=
  step p3794k8 (by decide +kernel : part f3794 64 8 8=2031312204984)

private theorem p3794k24 : fixed f3794 64 24=4515521387026 :=
  step p3794k16 (by decide +kernel : part f3794 64 16 8=2168943880298)

private theorem p3794k32 : fixed f3794 64 32=5749479370371 :=
  step p3794k24 (by decide +kernel : part f3794 64 24 8=1233957983345)

private theorem p3794k40 : fixed f3794 64 40=6824366899562 :=
  step p3794k32 (by decide +kernel : part f3794 64 32 8=1074887529191)

private theorem p3794k48 : fixed f3794 64 48=7519558884942 :=
  step p3794k40 (by decide +kernel : part f3794 64 40 8=695191985380)

private theorem p3794k56 : fixed f3794 64 56=10703972698755 :=
  step p3794k48 (by decide +kernel : part f3794 64 48 8=3184413813813)

private theorem p3794k59 : fixed f3794 64 59=20602617834330 :=
  step p3794k56 (by decide +kernel : part f3794 64 56 3=9898645135575)

theorem n3794 : priced ⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.radial,64,59,0,1,(473/2000),0,1⟩ :=
  of_fixed p3794k59 (by decide +kernel)

private def f3797 : Frame := frame ((⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0

private theorem p3797k8 : fixed f3797 64 8=315265301744 :=
  step (rfl : fixed f3797 64 0=0) (by decide +kernel : part f3797 64 0 8=315265301744)

private theorem p3797k16 : fixed f3797 64 16=2346577506728 :=
  step p3797k8 (by decide +kernel : part f3797 64 8 8=2031312204984)

private theorem p3797k24 : fixed f3797 64 24=4515521387026 :=
  step p3797k16 (by decide +kernel : part f3797 64 16 8=2168943880298)

private theorem p3797k32 : fixed f3797 64 32=5749479370371 :=
  step p3797k24 (by decide +kernel : part f3797 64 24 8=1233957983345)

private theorem p3797k40 : fixed f3797 64 40=6824366899562 :=
  step p3797k32 (by decide +kernel : part f3797 64 32 8=1074887529191)

private theorem p3797k48 : fixed f3797 64 48=7519558884942 :=
  step p3797k40 (by decide +kernel : part f3797 64 40 8=695191985380)

private theorem p3797k56 : fixed f3797 64 56=10703972698755 :=
  step p3797k48 (by decide +kernel : part f3797 64 48 8=3184413813813)

private theorem p3797k59 : fixed f3797 64 59=20602617834330 :=
  step p3797k56 (by decide +kernel : part f3797 64 56 3=9898645135575)

theorem n3797 : priced ⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.radial,64,59,0,1,(2231/10000),0,1⟩ :=
  of_fixed p3797k59 (by decide +kernel)

private def f3798 : Frame := frame ((⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3798k8 : fixed f3798 64 8=315265301744 :=
  step (rfl : fixed f3798 64 0=0) (by decide +kernel : part f3798 64 0 8=315265301744)

private theorem p3798k16 : fixed f3798 64 16=2346577506728 :=
  step p3798k8 (by decide +kernel : part f3798 64 8 8=2031312204984)

private theorem p3798k24 : fixed f3798 64 24=4515521387026 :=
  step p3798k16 (by decide +kernel : part f3798 64 16 8=2168943880298)

private theorem p3798k32 : fixed f3798 64 32=5749479370371 :=
  step p3798k24 (by decide +kernel : part f3798 64 24 8=1233957983345)

private theorem p3798k40 : fixed f3798 64 40=6824366899562 :=
  step p3798k32 (by decide +kernel : part f3798 64 32 8=1074887529191)

private theorem p3798k48 : fixed f3798 64 48=7519558884942 :=
  step p3798k40 (by decide +kernel : part f3798 64 40 8=695191985380)

private theorem p3798k56 : fixed f3798 64 56=10703972698755 :=
  step p3798k48 (by decide +kernel : part f3798 64 48 8=3184413813813)

private theorem p3798k59 : fixed f3798 64 59=20602617834330 :=
  step p3798k56 (by decide +kernel : part f3798 64 56 3=9898645135575)

theorem n3798 : priced ⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,64,59,0,1,(683/5000),0,1⟩ :=
  of_fixed p3798k59 (by decide +kernel)

private def f3799 : Frame := frame ((⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3799k8 : fixed f3799 128 8=380637667898 :=
  step (rfl : fixed f3799 128 0=0) (by decide +kernel : part f3799 128 0 8=380637667898)

private theorem p3799k16 : fixed f3799 128 16=4793760535573 :=
  step p3799k8 (by decide +kernel : part f3799 128 8 8=4413122867675)

private theorem p3799k24 : fixed f3799 128 24=16657077508157 :=
  step p3799k16 (by decide +kernel : part f3799 128 16 8=11863316972584)

private theorem p3799k32 : fixed f3799 128 32=32870593403865 :=
  step p3799k24 (by decide +kernel : part f3799 128 24 8=16213515895708)

private theorem p3799k40 : fixed f3799 128 40=47791879486710 :=
  step p3799k32 (by decide +kernel : part f3799 128 32 8=14921286082845)

private theorem p3799k48 : fixed f3799 128 48=58702037506350 :=
  step p3799k40 (by decide +kernel : part f3799 128 40 8=10910158019640)

private theorem p3799k56 : fixed f3799 128 56=65972979225707 :=
  step p3799k48 (by decide +kernel : part f3799 128 48 8=7270941719357)

private theorem p3799k64 : fixed f3799 128 64=71037662131504 :=
  step p3799k56 (by decide +kernel : part f3799 128 56 8=5064682905797)

private theorem p3799k72 : fixed f3799 128 72=75315005285037 :=
  step p3799k64 (by decide +kernel : part f3799 128 64 8=4277343153533)

private theorem p3799k80 : fixed f3799 128 80=80478725422654 :=
  step p3799k72 (by decide +kernel : part f3799 128 72 8=5163720137617)

private theorem p3799k88 : fixed f3799 128 88=83189139107264 :=
  step p3799k80 (by decide +kernel : part f3799 128 80 8=2710413684610)

private theorem p3799k96 : fixed f3799 128 96=85421012137352 :=
  step p3799k88 (by decide +kernel : part f3799 128 88 8=2231873030088)

private theorem p3799k104 : fixed f3799 128 104=90071276159706 :=
  step p3799k96 (by decide +kernel : part f3799 128 96 8=4650264022354)

private theorem p3799k112 : fixed f3799 128 112=109137291181504 :=
  step p3799k104 (by decide +kernel : part f3799 128 104 8=19066015021798)

private theorem p3799k117 : fixed f3799 128 117=168296561939938 :=
  step p3799k112 (by decide +kernel : part f3799 128 112 5=59159270758434)

theorem n3799 : priced ⟨⟨⟨(13883/25000),(29227/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,4,0⟩ ⟨.radial,128,117,0,1,(683/5000),0,1⟩ :=
  of_fixed p3799k117 (by decide +kernel)

private def f3801 : Frame := frame ((⟨⟨⟨(29227/50000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3801k8 : fixed f3801 64 8=306543475839 :=
  step (rfl : fixed f3801 64 0=0) (by decide +kernel : part f3801 64 0 8=306543475839)

private theorem p3801k16 : fixed f3801 64 16=2119126373797 :=
  step p3801k8 (by decide +kernel : part f3801 64 8 8=1812582897958)

private theorem p3801k24 : fixed f3801 64 24=3790279450380 :=
  step p3801k16 (by decide +kernel : part f3801 64 16 8=1671153076583)

private theorem p3801k32 : fixed f3801 64 32=4589410293700 :=
  step p3801k24 (by decide +kernel : part f3801 64 24 8=799130843320)

private theorem p3801k40 : fixed f3801 64 40=5213690147946 :=
  step p3801k32 (by decide +kernel : part f3801 64 32 8=624279854246)

private theorem p3801k48 : fixed f3801 64 48=5616409791310 :=
  step p3801k40 (by decide +kernel : part f3801 64 40 8=402719643364)

private theorem p3801k56 : fixed f3801 64 56=7689918555035 :=
  step p3801k48 (by decide +kernel : part f3801 64 48 8=2073508763725)

private theorem p3801k59 : fixed f3801 64 59=15188887336470 :=
  step p3801k56 (by decide +kernel : part f3801 64 56 3=7498968781435)

theorem n3801 : priced ⟨⟨⟨(29227/50000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.radial,64,59,0,1,(156/625),0,1⟩ :=
  of_fixed p3801k59 (by decide +kernel)

end Borcea.HighDrift.Light.L299
