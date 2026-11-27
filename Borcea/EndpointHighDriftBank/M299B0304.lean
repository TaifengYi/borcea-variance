import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3931 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3931k8 : fixed f3931 64 8=246449941730 :=
  step (rfl : fixed f3931 64 0=0) (by decide +kernel : part f3931 64 0 8=246449941730)

private theorem p3931k16 : fixed f3931 64 16=1018454639460 :=
  step p3931k8 (by decide +kernel : part f3931 64 8 8=772004697730)

private theorem p3931k24 : fixed f3931 64 24=1249406310220 :=
  step p3931k16 (by decide +kernel : part f3931 64 16 8=230951670760)

private theorem p3931k32 : fixed f3931 64 32=1276728698384 :=
  step p3931k24 (by decide +kernel : part f3931 64 24 8=27322388164)

private theorem p3931k40 : fixed f3931 64 40=1285051644277 :=
  step p3931k32 (by decide +kernel : part f3931 64 32 8=8322945893)

private theorem p3931k48 : fixed f3931 64 48=1289875003299 :=
  step p3931k40 (by decide +kernel : part f3931 64 40 8=4823359022)

private theorem p3931k56 : fixed f3931 64 56=1352645774951 :=
  step p3931k48 (by decide +kernel : part f3931 64 48 8=62770771652)

private theorem p3931k60 : fixed f3931 64 60=3495320314196 :=
  step p3931k56 (by decide +kernel : part f3931 64 56 4=2142674539245)

theorem n3931 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,64,60,0,(949/1000),(827/5000),0,1⟩ :=
  of_fixed p3931k60 (by decide +kernel)

private def f3933 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3933k8 : fixed f3933 128 8=350206953353 :=
  step (rfl : fixed f3933 128 0=0) (by decide +kernel : part f3933 128 0 8=350206953353)

private theorem p3933k16 : fixed f3933 128 16=3408468520115 :=
  step p3933k8 (by decide +kernel : part f3933 128 8 8=3058261566762)

private theorem p3933k24 : fixed f3933 128 24=8276883006047 :=
  step p3933k16 (by decide +kernel : part f3933 128 16 8=4868414485932)

private theorem p3933k32 : fixed f3933 128 32=11418598759116 :=
  step p3933k24 (by decide +kernel : part f3933 128 24 8=3141715753069)

private theorem p3933k40 : fixed f3933 128 40=12561014590009 :=
  step p3933k32 (by decide +kernel : part f3933 128 32 8=1142415830893)

private theorem p3933k48 : fixed f3933 128 48=12857629277287 :=
  step p3933k40 (by decide +kernel : part f3933 128 40 8=296614687278)

private theorem p3933k56 : fixed f3933 128 56=12927022515492 :=
  step p3933k48 (by decide +kernel : part f3933 128 48 8=69393238205)

private theorem p3933k64 : fixed f3933 128 64=12945980028156 :=
  step p3933k56 (by decide +kernel : part f3933 128 56 8=18957512664)

private theorem p3933k72 : fixed f3933 128 72=12954174828532 :=
  step p3933k64 (by decide +kernel : part f3933 128 64 8=8194800376)

private theorem p3933k80 : fixed f3933 128 80=12962238736351 :=
  step p3933k72 (by decide +kernel : part f3933 128 72 8=8063907819)

private theorem p3933k88 : fixed f3933 128 88=12967421679185 :=
  step p3933k80 (by decide +kernel : part f3933 128 80 8=5182942834)

private theorem p3933k96 : fixed f3933 128 96=12971401018922 :=
  step p3933k88 (by decide +kernel : part f3933 128 88 8=3979339737)

private theorem p3933k104 : fixed f3933 128 104=12984228367796 :=
  step p3933k96 (by decide +kernel : part f3933 128 96 8=12827348874)

private theorem p3933k112 : fixed f3933 128 112=13145078207820 :=
  step p3933k104 (by decide +kernel : part f3933 128 104 8=160849840024)

private theorem p3933k120 : fixed f3933 128 120=23828402376107 :=
  step p3933k112 (by decide +kernel : part f3933 128 112 8=10683324168287)

private theorem p3933k122 : fixed f3933 128 122=52679644916012 :=
  step p3933k120 (by decide +kernel : part f3933 128 120 2=28851242539905)

theorem n3933 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,122,0,(949/1000),(899/5000),0,1⟩ :=
  of_fixed p3933k122 (by decide +kernel)

private def f3934 : Frame := frame ((⟨⟨⟨(78907/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3934k8 : fixed f3934 64 8=205243149066 :=
  step (rfl : fixed f3934 64 0=0) (by decide +kernel : part f3934 64 0 8=205243149066)

private theorem p3934k16 : fixed f3934 64 16=599453584055 :=
  step p3934k8 (by decide +kernel : part f3934 64 8 8=394210434989)

private theorem p3934k24 : fixed f3934 64 24=645763997997 :=
  step p3934k16 (by decide +kernel : part f3934 64 16 8=46310413942)

private theorem p3934k32 : fixed f3934 64 32=647374508603 :=
  step p3934k24 (by decide +kernel : part f3934 64 24 8=1610510606)

private theorem p3934k40 : fixed f3934 64 40=647577365868 :=
  step p3934k32 (by decide +kernel : part f3934 64 32 8=202857265)

private theorem p3934k48 : fixed f3934 64 48=647764355878 :=
  step p3934k40 (by decide +kernel : part f3934 64 40 8=186990010)

private theorem p3934k56 : fixed f3934 64 56=653344298516 :=
  step p3934k48 (by decide +kernel : part f3934 64 48 8=5579942638)

private theorem p3934k61 : fixed f3934 64 61=2668518136925 :=
  step p3934k56 (by decide +kernel : part f3934 64 56 5=2015173838409)

theorem n3934 : priced ⟨⟨⟨(78907/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,(949/1000),(1941/10000),0,1⟩ :=
  of_fixed p3934k61 (by decide +kernel)

private def f3939 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3939k8 : fixed f3939 128 8=368910333580 :=
  step (rfl : fixed f3939 128 0=0) (by decide +kernel : part f3939 128 0 8=368910333580)

private theorem p3939k16 : fixed f3939 128 16=4204735849182 :=
  step p3939k8 (by decide +kernel : part f3939 128 8 8=3835825515602)

private theorem p3939k24 : fixed f3939 128 24=12589783328901 :=
  step p3939k16 (by decide +kernel : part f3939 128 16 8=8385047479719)

private theorem p3939k32 : fixed f3939 128 32=21005363731464 :=
  step p3939k24 (by decide +kernel : part f3939 128 24 8=8415580402563)

private theorem p3939k40 : fixed f3939 128 40=26156630509358 :=
  step p3939k32 (by decide +kernel : part f3939 128 32 8=5151266777894)

private theorem p3939k48 : fixed f3939 128 48=28437318008245 :=
  step p3939k40 (by decide +kernel : part f3939 128 40 8=2280687498887)

private theorem p3939k56 : fixed f3939 128 56=29281031114368 :=
  step p3939k48 (by decide +kernel : part f3939 128 48 8=843713106123)

private theorem p3939k64 : fixed f3939 128 64=29582685528218 :=
  step p3939k56 (by decide +kernel : part f3939 128 56 8=301654413850)

private theorem p3939k72 : fixed f3939 128 72=29704844805190 :=
  step p3939k64 (by decide +kernel : part f3939 128 64 8=122159276972)

private theorem p3939k80 : fixed f3939 128 80=29771864116963 :=
  step p3939k72 (by decide +kernel : part f3939 128 72 8=67019311773)

private theorem p3939k88 : fixed f3939 128 88=29833005937690 :=
  step p3939k80 (by decide +kernel : part f3939 128 80 8=61141820727)

private theorem p3939k96 : fixed f3939 128 96=29950509022618 :=
  step p3939k88 (by decide +kernel : part f3939 128 88 8=117503084928)

private theorem p3939k104 : fixed f3939 128 104=30573851484950 :=
  step p3939k96 (by decide +kernel : part f3939 128 96 8=623342462332)

private theorem p3939k112 : fixed f3939 128 112=42298292028992 :=
  step p3939k104 (by decide +kernel : part f3939 128 104 8=11724440544042)

private theorem p3939k119 : fixed f3939 128 119=164417458418232 :=
  step p3939k112 (by decide +kernel : part f3939 128 112 7=122119166389240)

theorem n3939 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,128,119,0,1,(1347/5000),0,1⟩ :=
  of_fixed p3939k119 (by decide +kernel)

private def f3941 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3941k8 : fixed f3941 16 8=10411080318 :=
  step (rfl : fixed f3941 16 0=0) (by decide +kernel : part f3941 16 0 8=10411080318)

private theorem p3941k15 : fixed f3941 16 15=12151101128 :=
  step p3941k8 (by decide +kernel : part f3941 16 8 7=1740020810)

theorem n3941 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩,2,0⟩ ⟨.radial,16,15,0,1,(743/5000),0,1⟩ :=
  of_fixed p3941k15 (by decide +kernel)

private def f3944 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3944k8 : fixed f3944 64 8=273317119041 :=
  step (rfl : fixed f3944 64 0=0) (by decide +kernel : part f3944 64 0 8=273317119041)

private theorem p3944k16 : fixed f3944 64 16=1402917471315 :=
  step p3944k8 (by decide +kernel : part f3944 64 8 8=1129600352274)

private theorem p3944k24 : fixed f3944 64 24=1922684149834 :=
  step p3944k16 (by decide +kernel : part f3944 64 16 8=519766678519)

private theorem p3944k32 : fixed f3944 64 32=2006432144989 :=
  step p3944k24 (by decide +kernel : part f3944 64 24 8=83747995155)

private theorem p3944k40 : fixed f3944 64 40=2020985677152 :=
  step p3944k32 (by decide +kernel : part f3944 64 32 8=14553532163)

private theorem p3944k48 : fixed f3944 64 48=2035522794333 :=
  step p3944k40 (by decide +kernel : part f3944 64 40 8=14537117181)

private theorem p3944k56 : fixed f3944 64 56=3106223799273 :=
  step p3944k48 (by decide +kernel : part f3944 64 48 8=1070701004940)

private theorem p3944k59 : fixed f3944 64 59=10000164752358 :=
  step p3944k56 (by decide +kernel : part f3944 64 56 3=6893940953085)

theorem n3944 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,2,0⟩ ⟨.gaussian,64,59,0,(993/1000),(743/5000),0,1⟩ :=
  of_fixed p3944k59 (by decide +kernel)

end Borcea.HighDrift.Light.L299
