import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3906 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3906k8 : fixed f3906 128 8=371639885981 :=
  step (rfl : fixed f3906 128 0=0) (by decide +kernel : part f3906 128 0 8=371639885981)

private theorem p3906k16 : fixed f3906 128 16=4339498102183 :=
  step p3906k8 (by decide +kernel : part f3906 128 8 8=3967858216202)

private theorem p3906k24 : fixed f3906 128 24=13497065220597 :=
  step p3906k16 (by decide +kernel : part f3906 128 16 8=9157567118414)

private theorem p3906k32 : fixed f3906 128 32=23565614923873 :=
  step p3906k24 (by decide +kernel : part f3906 128 24 8=10068549703276)

private theorem p3906k40 : fixed f3906 128 40=30654962594522 :=
  step p3906k32 (by decide +kernel : part f3906 128 32 8=7089347670649)

private theorem p3906k48 : fixed f3906 128 48=34508110251799 :=
  step p3906k40 (by decide +kernel : part f3906 128 40 8=3853147657277)

private theorem p3906k56 : fixed f3906 128 56=36415537617952 :=
  step p3906k48 (by decide +kernel : part f3906 128 48 8=1907427366153)

private theorem p3906k64 : fixed f3906 128 64=37437568217430 :=
  step p3906k56 (by decide +kernel : part f3906 128 56 8=1022030599478)

private theorem p3906k72 : fixed f3906 128 72=38156408004869 :=
  step p3906k64 (by decide +kernel : part f3906 128 64 8=718839787439)

private theorem p3906k80 : fixed f3906 128 80=38985047523190 :=
  step p3906k72 (by decide +kernel : part f3906 128 72 8=828639518321)

private theorem p3906k88 : fixed f3906 128 88=39550832243919 :=
  step p3906k80 (by decide +kernel : part f3906 128 80 8=565784720729)

private theorem p3906k96 : fixed f3906 128 96=40069093650171 :=
  step p3906k88 (by decide +kernel : part f3906 128 88 8=518261406252)

private theorem p3906k104 : fixed f3906 128 104=41296719338669 :=
  step p3906k96 (by decide +kernel : part f3906 128 96 8=1227625688498)

private theorem p3906k112 : fixed f3906 128 112=48079495704833 :=
  step p3906k104 (by decide +kernel : part f3906 128 104 8=6782776366164)

private theorem p3906k119 : fixed f3906 128 119=118784629043792 :=
  step p3906k112 (by decide +kernel : part f3906 128 112 7=70705133338959)

theorem n3906 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,128,119,0,(949/1000),(1627/10000),0,1⟩ :=
  of_fixed p3906k119 (by decide +kernel)

private def f3909 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3909k8 : fixed f3909 64 8=263243441870 :=
  step (rfl : fixed f3909 64 0=0) (by decide +kernel : part f3909 64 0 8=263243441870)

private theorem p3909k16 : fixed f3909 64 16=1255977331400 :=
  step p3909k8 (by decide +kernel : part f3909 64 8 8=992733889530)

private theorem p3909k24 : fixed f3909 64 24=1672341789287 :=
  step p3909k16 (by decide +kernel : part f3909 64 16 8=416364457887)

private theorem p3909k32 : fixed f3909 64 32=1748322916021 :=
  step p3909k24 (by decide +kernel : part f3909 64 24 8=75981126734)

private theorem p3909k40 : fixed f3909 64 40=1780045851910 :=
  step p3909k32 (by decide +kernel : part f3909 64 32 8=31722935889)

private theorem p3909k48 : fixed f3909 64 48=1809456475350 :=
  step p3909k40 (by decide +kernel : part f3909 64 40 8=29410623440)

private theorem p3909k56 : fixed f3909 64 56=2108985919551 :=
  step p3909k48 (by decide +kernel : part f3909 64 48 8=299529444201)

private theorem p3909k60 : fixed f3909 64 60=7840602907945 :=
  step p3909k56 (by decide +kernel : part f3909 64 56 4=5731616988394)

theorem n3909 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,60,0,(471/500),(1769/10000),0,1⟩ :=
  of_fixed p3909k60 (by decide +kernel)

private def f3910 : Frame := frame ((⟨⟨⟨(78907/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3910k8 : fixed f3910 64 8=245104298380 :=
  step (rfl : fixed f3910 64 0=0) (by decide +kernel : part f3910 64 0 8=245104298380)

private theorem p3910k16 : fixed f3910 64 16=1001034781016 :=
  step p3910k8 (by decide +kernel : part f3910 64 8 8=755930482636)

private theorem p3910k24 : fixed f3910 64 24=1221001018964 :=
  step p3910k16 (by decide +kernel : part f3910 64 16 8=219966237948)

private theorem p3910k32 : fixed f3910 64 32=1246223226975 :=
  step p3910k24 (by decide +kernel : part f3910 64 24 8=25222208011)

private theorem p3910k40 : fixed f3910 64 40=1253869413826 :=
  step p3910k32 (by decide +kernel : part f3910 64 32 8=7646186851)

private theorem p3910k48 : fixed f3910 64 48=1262609607348 :=
  step p3910k40 (by decide +kernel : part f3910 64 40 8=8740193522)

private theorem p3910k56 : fixed f3910 64 56=1385061856168 :=
  step p3910k48 (by decide +kernel : part f3910 64 48 8=122452248820)

private theorem p3910k60 : fixed f3910 64 60=4520599047706 :=
  step p3910k56 (by decide +kernel : part f3910 64 56 4=3135537191538)

theorem n3910 : priced ⟨⟨⟨(78907/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,60,0,(471/500),(1911/10000),0,1⟩ :=
  of_fixed p3910k60 (by decide +kernel)

private def f3913 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3913k8 : fixed f3913 32 8=88857805627 :=
  step (rfl : fixed f3913 32 0=0) (by decide +kernel : part f3913 32 0 8=88857805627)

private theorem p3913k16 : fixed f3913 32 16=126101837159 :=
  step p3913k8 (by decide +kernel : part f3913 32 8 8=37244031532)

private theorem p3913k24 : fixed f3913 32 24=132262379328 :=
  step p3913k16 (by decide +kernel : part f3913 32 16 8=6160542169)

private theorem p3913k30 : fixed f3913 32 30=791887471346 :=
  step p3913k24 (by decide +kernel : part f3913 32 24 6=659625092018)

theorem n3913 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,32,30,0,(949/1000),(3951/10000),0,1⟩ :=
  of_fixed p3913k30 (by decide +kernel)

private def f3915 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3915k8 : fixed f3915 32 8=88857805627 :=
  step (rfl : fixed f3915 32 0=0) (by decide +kernel : part f3915 32 0 8=88857805627)

private theorem p3915k16 : fixed f3915 32 16=126101837159 :=
  step p3915k8 (by decide +kernel : part f3915 32 8 8=37244031532)

private theorem p3915k24 : fixed f3915 32 24=132262379328 :=
  step p3915k16 (by decide +kernel : part f3915 32 16 8=6160542169)

private theorem p3915k30 : fixed f3915 32 30=791887471346 :=
  step p3915k24 (by decide +kernel : part f3915 32 24 6=659625092018)

theorem n3915 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,4⟩ ⟨.radial,32,30,0,(949/1000),(971/2500),0,1⟩ :=
  of_fixed p3915k30 (by decide +kernel)

private def f3916 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3916k8 : fixed f3916 64 8=261399902686 :=
  step (rfl : fixed f3916 64 0=0) (by decide +kernel : part f3916 64 0 8=261399902686)

private theorem p3916k16 : fixed f3916 64 16=1227616640778 :=
  step p3916k8 (by decide +kernel : part f3916 64 8 8=966216738092)

private theorem p3916k24 : fixed f3916 64 24=1618499993999 :=
  step p3916k16 (by decide +kernel : part f3916 64 16 8=390883353221)

private theorem p3916k32 : fixed f3916 64 32=1686648637438 :=
  step p3916k24 (by decide +kernel : part f3916 64 24 8=68148643439)

private theorem p3916k40 : fixed f3916 64 40=1714207920102 :=
  step p3916k32 (by decide +kernel : part f3916 64 32 8=27559282664)

private theorem p3916k48 : fixed f3916 64 48=1739424754278 :=
  step p3916k40 (by decide +kernel : part f3916 64 40 8=25216834176)

private theorem p3916k56 : fixed f3916 64 56=2003635875993 :=
  step p3916k48 (by decide +kernel : part f3916 64 48 8=264211121715)

private theorem p3916k60 : fixed f3916 64 60=7311816216647 :=
  step p3916k56 (by decide +kernel : part f3916 64 56 4=5308180340654)

theorem n3916 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,64,60,0,(949/1000),(899/5000),0,1⟩ :=
  of_fixed p3916k60 (by decide +kernel)

end Borcea.HighDrift.Light.L299
