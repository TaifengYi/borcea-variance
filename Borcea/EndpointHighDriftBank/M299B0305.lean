import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3946 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3946k8 : fixed f3946 64 8=271562334631 :=
  step (rfl : fixed f3946 64 0=0) (by decide +kernel : part f3946 64 0 8=271562334631)

private theorem p3946k16 : fixed f3946 64 16=1372969574841 :=
  step p3946k8 (by decide +kernel : part f3946 64 8 8=1101407240210)

private theorem p3946k24 : fixed f3946 64 24=1862716786155 :=
  step p3946k16 (by decide +kernel : part f3946 64 16 8=489747211314)

private theorem p3946k32 : fixed f3946 64 32=1938075231549 :=
  step p3946k24 (by decide +kernel : part f3946 64 24 8=75358445394)

private theorem p3946k40 : fixed f3946 64 40=1950600887390 :=
  step p3946k32 (by decide +kernel : part f3946 64 32 8=12525655841)

private theorem p3946k48 : fixed f3946 64 48=1962936718591 :=
  step p3946k40 (by decide +kernel : part f3946 64 40 8=12335831201)

private theorem p3946k56 : fixed f3946 64 56=2934599798792 :=
  step p3946k48 (by decide +kernel : part f3946 64 48 8=971663080201)

private theorem p3946k60 : fixed f3946 64 60=17020238290601 :=
  step p3946k56 (by decide +kernel : part f3946 64 56 4=14085638491809)

theorem n3946 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,64,60,0,1,(1467/5000),(17/50),(61/125)⟩ :=
  of_fixed p3946k60 (by decide +kernel)

private def f3947 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3947k8 : fixed f3947 128 8=368280608532 :=
  step (rfl : fixed f3947 128 0=0) (by decide +kernel : part f3947 128 0 8=368280608532)

private theorem p3947k16 : fixed f3947 128 16=4175252916503 :=
  step p3947k8 (by decide +kernel : part f3947 128 8 8=3806972307971)

private theorem p3947k24 : fixed f3947 128 24=12407181662511 :=
  step p3947k16 (by decide +kernel : part f3947 128 16 8=8231928746008)

private theorem p3947k32 : fixed f3947 128 32=20539921316378 :=
  step p3947k24 (by decide +kernel : part f3947 128 24 8=8132739653867)

private theorem p3947k40 : fixed f3947 128 40=25419994085574 :=
  step p3947k32 (by decide +kernel : part f3947 128 32 8=4880072769196)

private theorem p3947k48 : fixed f3947 128 48=27531662734571 :=
  step p3947k40 (by decide +kernel : part f3947 128 40 8=2111668648997)

private theorem p3947k56 : fixed f3947 128 56=28293952821905 :=
  step p3947k48 (by decide +kernel : part f3947 128 48 8=762290087334)

private theorem p3947k64 : fixed f3947 128 64=28559976103605 :=
  step p3947k56 (by decide +kernel : part f3947 128 56 8=266023281700)

private theorem p3947k72 : fixed f3947 128 72=28665392794678 :=
  step p3947k64 (by decide +kernel : part f3947 128 64 8=105416691073)

private theorem p3947k80 : fixed f3947 128 80=28722284071975 :=
  step p3947k72 (by decide +kernel : part f3947 128 72 8=56891277297)

private theorem p3947k88 : fixed f3947 128 88=28773785121876 :=
  step p3947k80 (by decide +kernel : part f3947 128 80 8=51501049901)

private theorem p3947k96 : fixed f3947 128 96=28873261948722 :=
  step p3947k88 (by decide +kernel : part f3947 128 88 8=99476826846)

private theorem p3947k104 : fixed f3947 128 104=29413013521620 :=
  step p3947k96 (by decide +kernel : part f3947 128 96 8=539751572898)

private theorem p3947k112 : fixed f3947 128 112=40020922647349 :=
  step p3947k104 (by decide +kernel : part f3947 128 104 8=10607909125729)

private theorem p3947k119 : fixed f3947 128 119=154113174494504 :=
  step p3947k112 (by decide +kernel : part f3947 128 112 7=114092251847155)

theorem n3947 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,4,0⟩ ⟨.radial,128,119,0,1,(151/1000),0,1⟩ :=
  of_fixed p3947k119 (by decide +kernel)

private def f3948 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3948k8 : fixed f3948 32 8=86985307893 :=
  step (rfl : fixed f3948 32 0=0) (by decide +kernel : part f3948 32 0 8=86985307893)

private theorem p3948k16 : fixed f3948 32 16=116129277394 :=
  step p3948k8 (by decide +kernel : part f3948 32 8 8=29143969501)

private theorem p3948k24 : fixed f3948 32 24=116544464624 :=
  step p3948k16 (by decide +kernel : part f3948 32 16 8=415187230)

private theorem p3948k30 : fixed f3948 32 30=243496048003 :=
  step p3948k24 (by decide +kernel : part f3948 32 24 6=126951583379)

theorem n3948 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,2,0⟩ ⟨.radial,32,30,0,1,(743/5000),0,1⟩ :=
  of_fixed p3948k30 (by decide +kernel)

private def f3950 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3950k8 : fixed f3950 64 8=252679908459 :=
  step (rfl : fixed f3950 64 0=0) (by decide +kernel : part f3950 64 0 8=252679908459)

private theorem p3950k16 : fixed f3950 64 16=1085623787819 :=
  step p3950k8 (by decide +kernel : part f3950 64 8 8=832943879360)

private theorem p3950k24 : fixed f3950 64 24=1338719062585 :=
  step p3950k16 (by decide +kernel : part f3950 64 16 8=253095274766)

private theorem p3950k32 : fixed f3950 64 32=1361955168151 :=
  step p3950k24 (by decide +kernel : part f3950 64 24 8=23236105566)

private theorem p3950k40 : fixed f3950 64 40=1364301644648 :=
  step p3950k32 (by decide +kernel : part f3950 64 32 8=2346476497)

private theorem p3950k48 : fixed f3950 64 48=1366310587383 :=
  step p3950k40 (by decide +kernel : part f3950 64 40 8=2008942735)

private theorem p3950k56 : fixed f3950 64 56=1734165842184 :=
  step p3950k48 (by decide +kernel : part f3950 64 48 8=367855254801)

private theorem p3950k60 : fixed f3950 64 60=11223358984396 :=
  step p3950k56 (by decide +kernel : part f3950 64 56 4=9489193142212)

theorem n3950 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,64,60,0,1,(2957/10000),0,1⟩ :=
  of_fixed p3950k60 (by decide +kernel)

private def f3953 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3953k8 : fixed f3953 64 8=252679908459 :=
  step (rfl : fixed f3953 64 0=0) (by decide +kernel : part f3953 64 0 8=252679908459)

private theorem p3953k16 : fixed f3953 64 16=1085623787819 :=
  step p3953k8 (by decide +kernel : part f3953 64 8 8=832943879360)

private theorem p3953k24 : fixed f3953 64 24=1338719062585 :=
  step p3953k16 (by decide +kernel : part f3953 64 16 8=253095274766)

private theorem p3953k32 : fixed f3953 64 32=1361955168151 :=
  step p3953k24 (by decide +kernel : part f3953 64 24 8=23236105566)

private theorem p3953k40 : fixed f3953 64 40=1364301644648 :=
  step p3953k32 (by decide +kernel : part f3953 64 32 8=2346476497)

private theorem p3953k48 : fixed f3953 64 48=1366310587383 :=
  step p3953k40 (by decide +kernel : part f3953 64 40 8=2008942735)

private theorem p3953k56 : fixed f3953 64 56=1734165842184 :=
  step p3953k48 (by decide +kernel : part f3953 64 48 8=367855254801)

private theorem p3953k60 : fixed f3953 64 60=11223358984396 :=
  step p3953k56 (by decide +kernel : part f3953 64 56 4=9489193142212)

theorem n3953 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,4⟩ ⟨.radial,64,60,0,1,(3227/10000),0,1⟩ :=
  of_fixed p3953k60 (by decide +kernel)

private def f3954 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3954k8 : fixed f3954 128 8=361275933455 :=
  step (rfl : fixed f3954 128 0=0) (by decide +kernel : part f3954 128 0 8=361275933455)

private theorem p3954k16 : fixed f3954 128 16=3858940160541 :=
  step p3954k8 (by decide +kernel : part f3954 128 8 8=3497664227086)

private theorem p3954k24 : fixed f3954 128 24=10553617262223 :=
  step p3954k16 (by decide +kernel : part f3954 128 16 8=6694677101682)

private theorem p3954k32 : fixed f3954 128 32=16095712092680 :=
  step p3954k24 (by decide +kernel : part f3954 128 24 8=5542094830457)

private theorem p3954k40 : fixed f3954 128 40=18755817849719 :=
  step p3954k32 (by decide +kernel : part f3954 128 32 8=2660105757039)

private theorem p3954k48 : fixed f3954 128 48=19645815465503 :=
  step p3954k40 (by decide +kernel : part f3954 128 40 8=889997615784)

private theorem p3954k56 : fixed f3954 128 56=19889953611988 :=
  step p3954k48 (by decide +kernel : part f3954 128 48 8=244138146485)

private theorem p3954k64 : fixed f3954 128 64=19954928811594 :=
  step p3954k56 (by decide +kernel : part f3954 128 56 8=64975199606)

private theorem p3954k72 : fixed f3954 128 72=19975156525818 :=
  step p3954k64 (by decide +kernel : part f3954 128 64 8=20227714224)

private theorem p3954k80 : fixed f3954 128 80=19984278579384 :=
  step p3954k72 (by decide +kernel : part f3954 128 72 8=9122053566)

private theorem p3954k88 : fixed f3954 128 88=19991917466327 :=
  step p3954k80 (by decide +kernel : part f3954 128 80 8=7638886943)

private theorem p3954k96 : fixed f3954 128 96=20007731571297 :=
  step p3954k88 (by decide +kernel : part f3954 128 88 8=15814104970)

private theorem p3954k104 : fixed f3954 128 104=20120751971355 :=
  step p3954k96 (by decide +kernel : part f3954 128 96 8=113020400058)

private theorem p3954k112 : fixed f3954 128 112=24137617483231 :=
  step p3954k104 (by decide +kernel : part f3954 128 104 8=4016865511876)

private theorem p3954k119 : fixed f3954 128 119=94842750822190 :=
  step p3954k112 (by decide +kernel : part f3954 128 112 7=70705133338959)

theorem n3954 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,128,119,0,1,(1627/10000),0,1⟩ :=
  of_fixed p3954k119 (by decide +kernel)

private def f3955 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3955k8 : fixed f3955 16 8=7301691075 :=
  step (rfl : fixed f3955 16 0=0) (by decide +kernel : part f3955 16 0 8=7301691075)

private theorem p3955k15 : fixed f3955 16 15=15462899891 :=
  step p3955k8 (by decide +kernel : part f3955 16 8 7=8161208816)

theorem n3955 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,16,15,0,1,(1627/10000),0,1⟩ :=
  of_fixed p3955k15 (by decide +kernel)

end Borcea.HighDrift.Light.L299
