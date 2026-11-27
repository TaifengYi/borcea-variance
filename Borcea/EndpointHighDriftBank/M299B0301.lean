import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3895 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3895k8 : fixed f3895 128 8=377735786429 :=
  step (rfl : fixed f3895 128 0=0) (by decide +kernel : part f3895 128 0 8=377735786429)

private theorem p3895k16 : fixed f3895 128 16=4642650367238 :=
  step p3895k8 (by decide +kernel : part f3895 128 8 8=4264914580809)

private theorem p3895k24 : fixed f3895 128 24=15558621545232 :=
  step p3895k16 (by decide +kernel : part f3895 128 16 8=10915971177994)

private theorem p3895k32 : fixed f3895 128 32=29470726846678 :=
  step p3895k24 (by decide +kernel : part f3895 128 24 8=13912105301446)

private theorem p3895k40 : fixed f3895 128 40=41221999962184 :=
  step p3895k32 (by decide +kernel : part f3895 128 32 8=11751273115506)

private theorem p3895k48 : fixed f3895 128 48=49038938787754 :=
  step p3895k40 (by decide +kernel : part f3895 128 40 8=7816938825570)

private theorem p3895k56 : fixed f3895 128 56=53780257143020 :=
  step p3895k48 (by decide +kernel : part f3895 128 48 8=4741318355266)

private theorem p3895k64 : fixed f3895 128 64=56822624037574 :=
  step p3895k56 (by decide +kernel : part f3895 128 56 8=3042366894554)

private theorem p3895k72 : fixed f3895 128 72=59253328434233 :=
  step p3895k64 (by decide +kernel : part f3895 128 64 8=2430704396659)

private theorem p3895k80 : fixed f3895 128 80=62161677916784 :=
  step p3895k72 (by decide +kernel : part f3895 128 72 8=2908349482551)

private theorem p3895k88 : fixed f3895 128 88=64004459316012 :=
  step p3895k80 (by decide +kernel : part f3895 128 80 8=1842781399228)

private theorem p3895k96 : fixed f3895 128 96=65684545776089 :=
  step p3895k88 (by decide +kernel : part f3895 128 88 8=1680086460077)

private theorem p3895k104 : fixed f3895 128 104=69333491966243 :=
  step p3895k96 (by decide +kernel : part f3895 128 96 8=3648946190154)

private theorem p3895k112 : fixed f3895 128 112=85600309896072 :=
  step p3895k104 (by decide +kernel : part f3895 128 104 8=16266817929829)

private theorem p3895k119 : fixed f3895 128 119=207719476285312 :=
  step p3895k112 (by decide +kernel : part f3895 128 112 7=122119166389240)

theorem n3895 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,2,4⟩ ⟨.radial,128,119,0,(949/1000),(3241/10000),0,1⟩ :=
  of_fixed p3895k119 (by decide +kernel)

private def f3897 : Frame := frame ((⟨⟨⟨(491/800),(64297/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3897k8 : fixed f3897 128 8=377703242095 :=
  step (rfl : fixed f3897 128 0=0) (by decide +kernel : part f3897 128 0 8=377703242095)

private theorem p3897k16 : fixed f3897 128 16=4641190987507 :=
  step p3897k8 (by decide +kernel : part f3897 128 8 8=4263487745412)

private theorem p3897k24 : fixed f3897 128 24=15548442594698 :=
  step p3897k16 (by decide +kernel : part f3897 128 16 8=10907251607191)

private theorem p3897k32 : fixed f3897 128 32=29439575889604 :=
  step p3897k24 (by decide +kernel : part f3897 128 24 8=13891133294906)

private theorem p3897k40 : fixed f3897 128 40=41161596318263 :=
  step p3897k32 (by decide +kernel : part f3897 128 32 8=11722020428659)

private theorem p3897k48 : fixed f3897 128 48=48948946542365 :=
  step p3897k40 (by decide +kernel : part f3897 128 40 8=7787350224102)

private theorem p3897k56 : fixed f3897 128 56=53664411225293 :=
  step p3897k48 (by decide +kernel : part f3897 128 48 8=4715464682928)

private theorem p3897k64 : fixed f3897 128 64=56683732446965 :=
  step p3897k56 (by decide +kernel : part f3897 128 56 8=3019321221672)

private theorem p3897k72 : fixed f3897 128 72=59089473868318 :=
  step p3897k64 (by decide +kernel : part f3897 128 64 8=2405741421353)

private theorem p3897k80 : fixed f3897 128 80=61957933091400 :=
  step p3897k72 (by decide +kernel : part f3897 128 72 8=2868459223082)

private theorem p3897k88 : fixed f3897 128 88=63611981853983 :=
  step p3897k80 (by decide +kernel : part f3897 128 80 8=1654048762583)

private theorem p3897k96 : fixed f3897 128 96=65042745848969 :=
  step p3897k88 (by decide +kernel : part f3897 128 88 8=1430763994986)

private theorem p3897k104 : fixed f3897 128 104=68150940108392 :=
  step p3897k96 (by decide +kernel : part f3897 128 96 8=3108194259423)

private theorem p3897k112 : fixed f3897 128 112=82156758102065 :=
  step p3897k104 (by decide +kernel : part f3897 128 104 8=14005817993673)

private theorem p3897k118 : fixed f3897 128 118=154448322216666 :=
  step p3897k112 (by decide +kernel : part f3897 128 112 6=72291564114601)

theorem n3897 : priced ⟨⟨⟨(491/800),(64297/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,128,118,0,(949/1000),(743/5000),0,1⟩ :=
  of_fixed p3897k118 (by decide +kernel)

private def f3898 : Frame := frame ((⟨⟨⟨(64297/100000),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3898k8 : fixed f3898 128 8=374712501736 :=
  step (rfl : fixed f3898 128 0=0) (by decide +kernel : part f3898 128 0 8=374712501736)

private theorem p3898k16 : fixed f3898 128 16=4490191307917 :=
  step p3898k8 (by decide +kernel : part f3898 128 8 8=4115478806181)

private theorem p3898k24 : fixed f3898 128 24=14498754747273 :=
  step p3898k16 (by decide +kernel : part f3898 128 16 8=10008563439356)

private theorem p3898k32 : fixed f3898 128 32=26356392178151 :=
  step p3898k24 (by decide +kernel : part f3898 128 24 8=11857637430878)

private theorem p3898k40 : fixed f3898 128 40=35510033035519 :=
  step p3898k32 (by decide +kernel : part f3898 128 32 8=9153640857368)

private theorem p3898k48 : fixed f3898 128 48=41019220979985 :=
  step p3898k40 (by decide +kernel : part f3898 128 40 8=5509187944466)

private theorem p3898k56 : fixed f3898 128 56=44040014979994 :=
  step p3898k48 (by decide +kernel : part f3898 128 48 8=3020794000009)

private theorem p3898k64 : fixed f3898 128 64=45811301353513 :=
  step p3898k56 (by decide +kernel : part f3898 128 56 8=1771286373519)

private theorem p3898k72 : fixed f3898 128 72=47137574846323 :=
  step p3898k64 (by decide +kernel : part f3898 128 64 8=1326273492810)

private theorem p3898k80 : fixed f3898 128 80=48690401311430 :=
  step p3898k72 (by decide +kernel : part f3898 128 72 8=1552826465107)

private theorem p3898k88 : fixed f3898 128 88=49608532769962 :=
  step p3898k80 (by decide +kernel : part f3898 128 80 8=918131458532)

private theorem p3898k96 : fixed f3898 128 96=50401162641721 :=
  step p3898k88 (by decide +kernel : part f3898 128 88 8=792629871759)

private theorem p3898k104 : fixed f3898 128 104=52198176730201 :=
  step p3898k96 (by decide +kernel : part f3898 128 96 8=1797014088480)

private theorem p3898k112 : fixed f3898 128 112=61201062607831 :=
  step p3898k104 (by decide +kernel : part f3898 128 104 8=9002885877630)

private theorem p3898k119 : fixed f3898 128 119=142268317242697 :=
  step p3898k112 (by decide +kernel : part f3898 128 112 7=81067254634866)

theorem n3898 : priced ⟨⟨⟨(64297/100000),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,128,119,0,(949/1000),(1557/10000),0,1⟩ :=
  of_fixed p3898k119 (by decide +kernel)

private def f3900 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3900k8 : fixed f3900 64 8=283738101386 :=
  step (rfl : fixed f3900 64 0=0) (by decide +kernel : part f3900 64 0 8=283738101386)

private theorem p3900k16 : fixed f3900 64 16=1614447813451 :=
  step p3900k8 (by decide +kernel : part f3900 64 8 8=1330709712065)

private theorem p3900k24 : fixed f3900 64 24=2435458501528 :=
  step p3900k16 (by decide +kernel : part f3900 64 16 8=821010688077)

private theorem p3900k32 : fixed f3900 64 32=2676959548649 :=
  step p3900k24 (by decide +kernel : part f3900 64 24 8=241501047121)

private theorem p3900k40 : fixed f3900 64 40=2814633187726 :=
  step p3900k32 (by decide +kernel : part f3900 64 32 8=137673639077)

private theorem p3900k48 : fixed f3900 64 48=2901631008378 :=
  step p3900k40 (by decide +kernel : part f3900 64 40 8=86997820652)

private theorem p3900k56 : fixed f3900 64 56=3520691860247 :=
  step p3900k48 (by decide +kernel : part f3900 64 48 8=619060851869)

private theorem p3900k60 : fixed f3900 64 60=11531860398037 :=
  step p3900k56 (by decide +kernel : part f3900 64 56 4=8011168537790)

theorem n3900 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,2,4⟩ ⟨.radial,64,60,0,(949/1000),(3261/10000),0,1⟩ :=
  of_fixed p3900k60 (by decide +kernel)

private def f3901 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3901k8 : fixed f3901 64 8=283738101386 :=
  step (rfl : fixed f3901 64 0=0) (by decide +kernel : part f3901 64 0 8=283738101386)

private theorem p3901k16 : fixed f3901 64 16=1614447813451 :=
  step p3901k8 (by decide +kernel : part f3901 64 8 8=1330709712065)

private theorem p3901k24 : fixed f3901 64 24=2435458501528 :=
  step p3901k16 (by decide +kernel : part f3901 64 16 8=821010688077)

private theorem p3901k32 : fixed f3901 64 32=2676959548649 :=
  step p3901k24 (by decide +kernel : part f3901 64 24 8=241501047121)

private theorem p3901k40 : fixed f3901 64 40=2814633187726 :=
  step p3901k32 (by decide +kernel : part f3901 64 32 8=137673639077)

private theorem p3901k48 : fixed f3901 64 48=2901631008378 :=
  step p3901k40 (by decide +kernel : part f3901 64 40 8=86997820652)

private theorem p3901k56 : fixed f3901 64 56=3520691860247 :=
  step p3901k48 (by decide +kernel : part f3901 64 48 8=619060851869)

private theorem p3901k60 : fixed f3901 64 60=11531860398037 :=
  step p3901k56 (by decide +kernel : part f3901 64 56 4=8011168537790)

theorem n3901 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,64,60,0,(949/1000),(743/5000),0,1⟩ :=
  of_fixed p3901k60 (by decide +kernel)

private def f3903 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3903k8 : fixed f3903 64 8=281382480295 :=
  step (rfl : fixed f3903 64 0=0) (by decide +kernel : part f3903 64 0 8=281382480295)

private theorem p3903k16 : fixed f3903 64 16=1568808461389 :=
  step p3903k8 (by decide +kernel : part f3903 64 8 8=1287425981094)

private theorem p3903k24 : fixed f3903 64 24=2329749402348 :=
  step p3903k16 (by decide +kernel : part f3903 64 16 8=760940940959)

private theorem p3903k32 : fixed f3903 64 32=2542505337220 :=
  step p3903k24 (by decide +kernel : part f3903 64 24 8=212755934872)

private theorem p3903k40 : fixed f3903 64 40=2660634054077 :=
  step p3903k32 (by decide +kernel : part f3903 64 32 8=118128716857)

private theorem p3903k48 : fixed f3903 64 48=2755692233287 :=
  step p3903k40 (by decide +kernel : part f3903 64 40 8=95058179210)

private theorem p3903k56 : fixed f3903 64 56=3478926001585 :=
  step p3903k48 (by decide +kernel : part f3903 64 48 8=723233768298)

private theorem p3903k60 : fixed f3903 64 60=12968119143797 :=
  step p3903k56 (by decide +kernel : part f3903 64 56 4=9489193142212)

theorem n3903 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,64,60,0,(949/1000),(363/1000),0,1⟩ :=
  of_fixed p3903k60 (by decide +kernel)

private def f3905 : Frame := frame ((⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3905k8 : fixed f3905 64 8=281382480295 :=
  step (rfl : fixed f3905 64 0=0) (by decide +kernel : part f3905 64 0 8=281382480295)

private theorem p3905k16 : fixed f3905 64 16=1568808461389 :=
  step p3905k8 (by decide +kernel : part f3905 64 8 8=1287425981094)

private theorem p3905k24 : fixed f3905 64 24=2329749402348 :=
  step p3905k16 (by decide +kernel : part f3905 64 16 8=760940940959)

private theorem p3905k32 : fixed f3905 64 32=2542505337220 :=
  step p3905k24 (by decide +kernel : part f3905 64 24 8=212755934872)

private theorem p3905k40 : fixed f3905 64 40=2660634054077 :=
  step p3905k32 (by decide +kernel : part f3905 64 32 8=118128716857)

private theorem p3905k48 : fixed f3905 64 48=2755692233287 :=
  step p3905k40 (by decide +kernel : part f3905 64 40 8=95058179210)

private theorem p3905k56 : fixed f3905 64 56=3478926001585 :=
  step p3905k48 (by decide +kernel : part f3905 64 48 8=723233768298)

private theorem p3905k60 : fixed f3905 64 60=12968119143797 :=
  step p3905k56 (by decide +kernel : part f3905 64 56 4=9489193142212)

theorem n3905 : priced ⟨⟨⟨(67219/100000),(73063/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,4⟩ ⟨.radial,64,60,0,(949/1000),(3563/10000),0,1⟩ :=
  of_fixed p3905k60 (by decide +kernel)

end Borcea.HighDrift.Light.L299
