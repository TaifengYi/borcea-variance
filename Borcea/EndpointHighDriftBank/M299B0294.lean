import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3802 : Frame := frame ((⟨⟨⟨(29227/50000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3802k8 : fixed f3802 128 8=380120303938 :=
  step (rfl : fixed f3802 128 0=0) (by decide +kernel : part f3802 128 0 8=380120303938)

private theorem p3802k16 : fixed f3802 128 16=4766403874759 :=
  step p3802k8 (by decide +kernel : part f3802 128 8 8=4386283570821)

private theorem p3802k24 : fixed f3802 128 24=16454591975398 :=
  step p3802k16 (by decide +kernel : part f3802 128 16 8=11688188100639)

private theorem p3802k32 : fixed f3802 128 32=32230765010957 :=
  step p3802k24 (by decide +kernel : part f3802 128 24 8=15776173035559)

private theorem p3802k40 : fixed f3802 128 40=46529875192902 :=
  step p3802k32 (by decide +kernel : part f3802 128 32 8=14299110181945)

private theorem p3802k48 : fixed f3802 128 48=56811759203813 :=
  step p3802k40 (by decide +kernel : part f3802 128 40 8=10281884010911)

private theorem p3802k56 : fixed f3802 128 56=63552008019224 :=
  step p3802k48 (by decide +kernel : part f3802 128 48 8=6740248815411)

private theorem p3802k64 : fixed f3802 128 64=68181451964506 :=
  step p3802k56 (by decide +kernel : part f3802 128 56 8=4629443945282)

private theorem p3802k72 : fixed f3802 128 72=72056306683376 :=
  step p3802k64 (by decide +kernel : part f3802 128 64 8=3874854718870)

private theorem p3802k80 : fixed f3802 128 80=76741288906020 :=
  step p3802k72 (by decide +kernel : part f3802 128 72 8=4684982222644)

private theorem p3802k88 : fixed f3802 128 88=79372494558728 :=
  step p3802k80 (by decide +kernel : part f3802 128 80 8=2631205652708)

private theorem p3802k96 : fixed f3802 128 96=81639782425747 :=
  step p3802k88 (by decide +kernel : part f3802 128 88 8=2267287867019)

private theorem p3802k104 : fixed f3802 128 104=86397697185841 :=
  step p3802k96 (by decide +kernel : part f3802 128 96 8=4757914760094)

private theorem p3802k112 : fixed f3802 128 112=106103025687417 :=
  step p3802k104 (by decide +kernel : part f3802 128 104 8=19705328501576)

private theorem p3802k118 : fixed f3802 128 118=197108744528932 :=
  step p3802k112 (by decide +kernel : part f3802 128 112 6=91005718841515)

theorem n3802 : priced ⟨⟨⟨(29227/50000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,4,0⟩ ⟨.radial,128,118,0,1,(719/5000),0,1⟩ :=
  of_fixed p3802k118 (by decide +kernel)

private def f3804 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3804k8 : fixed f3804 64 8=301560843943 :=
  step (rfl : fixed f3804 64 0=0) (by decide +kernel : part f3804 64 0 8=301560843943)

private theorem p3804k16 : fixed f3804 64 16=1998260115806 :=
  step p3804k8 (by decide +kernel : part f3804 64 8 8=1696699271863)

private theorem p3804k24 : fixed f3804 64 24=3434331962026 :=
  step p3804k16 (by decide +kernel : part f3804 64 16 8=1436071846220)

private theorem p3804k32 : fixed f3804 64 32=4053991037344 :=
  step p3804k24 (by decide +kernel : part f3804 64 24 8=619659075318)

private theorem p3804k40 : fixed f3804 64 40=4506586652384 :=
  step p3804k32 (by decide +kernel : part f3804 64 32 8=452595615040)

private theorem p3804k48 : fixed f3804 64 48=4780912086164 :=
  step p3804k40 (by decide +kernel : part f3804 64 40 8=274325433780)

private theorem p3804k56 : fixed f3804 64 56=6280490651344 :=
  step p3804k48 (by decide +kernel : part f3804 64 48 8=1499578565180)

private theorem p3804k59 : fixed f3804 64 59=12255825766729 :=
  step p3804k56 (by decide +kernel : part f3804 64 56 3=5975335115385)

theorem n3804 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.radial,64,59,0,1,(149/625),0,1⟩ :=
  of_fixed p3804k59 (by decide +kernel)

private def f3805 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3805k8 : fixed f3805 128 8=378489533458 :=
  step (rfl : fixed f3805 128 0=0) (by decide +kernel : part f3805 128 0 8=378489533458)

private theorem p3805k16 : fixed f3805 128 16=4681748639471 :=
  step p3805k8 (by decide +kernel : part f3805 128 8 8=4303259106013)

private theorem p3805k24 : fixed f3805 128 24=15838565055389 :=
  step p3805k16 (by decide +kernel : part f3805 128 16 8=11156816415918)

private theorem p3805k32 : fixed f3805 128 32=30319840915509 :=
  step p3805k24 (by decide +kernel : part f3805 128 24 8=14481275860120)

private theorem p3805k40 : fixed f3805 128 40=42827866698129 :=
  step p3805k32 (by decide +kernel : part f3805 128 32 8=12508025782620)

private theorem p3805k48 : fixed f3805 128 48=51353379941657 :=
  step p3805k40 (by decide +kernel : part f3805 128 40 8=8525513243528)

private theorem p3805k56 : fixed f3805 128 56=56649170309288 :=
  step p3805k48 (by decide +kernel : part f3805 128 48 8=5295790367631)

private theorem p3805k64 : fixed f3805 128 64=60115952634340 :=
  step p3805k56 (by decide +kernel : part f3805 128 56 8=3466782325052)

private theorem p3805k72 : fixed f3805 128 72=62919252480463 :=
  step p3805k64 (by decide +kernel : part f3805 128 64 8=2803299846123)

private theorem p3805k80 : fixed f3805 128 80=66269839609913 :=
  step p3805k72 (by decide +kernel : part f3805 128 72 8=3350587129450)

private theorem p3805k88 : fixed f3805 128 88=68066917936611 :=
  step p3805k80 (by decide +kernel : part f3805 128 80 8=1797078326698)

private theorem p3805k96 : fixed f3805 128 96=69562862501770 :=
  step p3805k88 (by decide +kernel : part f3805 128 88 8=1495944565159)

private theorem p3805k104 : fixed f3805 128 104=72777099217822 :=
  step p3805k96 (by decide +kernel : part f3805 128 96 8=3214236716052)

private theorem p3805k112 : fixed f3805 128 112=86970933353045 :=
  step p3805k104 (by decide +kernel : part f3805 128 104 8=14193834135223)

private theorem p3805k119 : fixed f3805 128 119=192617932756133 :=
  step p3805k112 (by decide +kernel : part f3805 128 112 7=105646999403088)

theorem n3805 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,4,0⟩ ⟨.radial,128,119,0,1,(683/5000),0,1⟩ :=
  of_fixed p3805k119 (by decide +kernel)

private def f3808 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3808k8 : fixed f3808 64 8=309324903576 :=
  step (rfl : fixed f3808 64 0=0) (by decide +kernel : part f3808 64 0 8=309324903576)

private theorem p3808k16 : fixed f3808 64 16=2189740117689 :=
  step p3808k8 (by decide +kernel : part f3808 64 8 8=1880415214113)

private theorem p3808k24 : fixed f3808 64 24=4006907336065 :=
  step p3808k16 (by decide +kernel : part f3808 64 16 8=1817167218376)

private theorem p3808k32 : fixed f3808 64 32=4924146266865 :=
  step p3808k24 (by decide +kernel : part f3808 64 24 8=917238930800)

private theorem p3808k40 : fixed f3808 64 40=5661105790096 :=
  step p3808k32 (by decide +kernel : part f3808 64 32 8=736959523231)

private theorem p3808k48 : fixed f3808 64 48=6054409175040 :=
  step p3808k40 (by decide +kernel : part f3808 64 40 8=393303384944)

private theorem p3808k56 : fixed f3808 64 56=7950107940593 :=
  step p3808k48 (by decide +kernel : part f3808 64 48 8=1895698765553)

private theorem p3808k58 : fixed f3808 64 58=11004885265893 :=
  step p3808k56 (by decide +kernel : part f3808 64 56 2=3054777325300)

theorem n3808 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,64,58,0,1,(437/2000),(27/100),(411/1000)⟩ :=
  of_fixed p3808k58 (by decide +kernel)

private def f3810 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3810k8 : fixed f3810 32 8=151133860889 :=
  step (rfl : fixed f3810 32 0=0) (by decide +kernel : part f3810 32 0 8=151133860889)

private theorem p3810k16 : fixed f3810 32 16=356120629305 :=
  step p3810k8 (by decide +kernel : part f3810 32 8 8=204986768416)

private theorem p3810k24 : fixed f3810 32 24=459083661256 :=
  step p3810k16 (by decide +kernel : part f3810 32 16 8=102963031951)

private theorem p3810k29 : fixed f3810 32 29=986101645205 :=
  step p3810k24 (by decide +kernel : part f3810 32 24 5=527017983949)

theorem n3810 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,32,29,0,1,(427/2000),(27/100),(83/200)⟩ :=
  of_fixed p3810k29 (by decide +kernel)

private def f3812 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0

private theorem p3812k8 : fixed f3812 32 8=151133860889 :=
  step (rfl : fixed f3812 32 0=0) (by decide +kernel : part f3812 32 0 8=151133860889)

private theorem p3812k16 : fixed f3812 32 16=356120629305 :=
  step p3812k8 (by decide +kernel : part f3812 32 8 8=204986768416)

private theorem p3812k24 : fixed f3812 32 24=459083661256 :=
  step p3812k16 (by decide +kernel : part f3812 32 16 8=102963031951)

private theorem p3812k29 : fixed f3812 32 29=986101645205 :=
  step p3812k24 (by decide +kernel : part f3812 32 24 5=527017983949)

theorem n3812 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,4,8⟩ ⟨.radial,32,29,0,1,(407/2000),0,1⟩ :=
  of_fixed p3812k29 (by decide +kernel)

private def f3813 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,8,0⟩ : Slab).box) 0

private theorem p3813k8 : fixed f3813 128 8=381021052437 :=
  step (rfl : fixed f3813 128 0=0) (by decide +kernel : part f3813 128 0 8=381021052437)

private theorem p3813k16 : fixed f3813 128 16=4814203105656 :=
  step p3813k8 (by decide +kernel : part f3813 128 8 8=4433182053219)

private theorem p3813k24 : fixed f3813 128 24=16809479940510 :=
  step p3813k16 (by decide +kernel : part f3813 128 16 8=11995276834854)

private theorem p3813k32 : fixed f3813 128 32=33355884663501 :=
  step p3813k24 (by decide +kernel : part f3813 128 24 8=16546404722991)

private theorem p3813k40 : fixed f3813 128 40=48756554551868 :=
  step p3813k32 (by decide +kernel : part f3813 128 32 8=15400669888367)

private theorem p3813k48 : fixed f3813 128 48=60157092827105 :=
  step p3813k40 (by decide +kernel : part f3813 128 40 8=11400538275237)

private theorem p3813k56 : fixed f3813 128 56=67847081233526 :=
  step p3813k48 (by decide +kernel : part f3813 128 48 8=7689988406421)

private theorem p3813k64 : fixed f3813 128 64=73258317545307 :=
  step p3813k56 (by decide +kernel : part f3813 128 56 8=5411236311781)

private theorem p3813k72 : fixed f3813 128 72=77856702081699 :=
  step p3813k64 (by decide +kernel : part f3813 128 64 8=4598384536392)

private theorem p3813k80 : fixed f3813 128 80=83362831532678 :=
  step p3813k72 (by decide +kernel : part f3813 128 72 8=5506129450979)

private theorem p3813k88 : fixed f3813 128 88=86075019875021 :=
  step p3813k80 (by decide +kernel : part f3813 128 80 8=2712188342343)

private theorem p3813k96 : fixed f3813 128 96=88197140837785 :=
  step p3813k88 (by decide +kernel : part f3813 128 88 8=2122120962764)

private theorem p3813k104 : fixed f3813 128 104=92597430307056 :=
  step p3813k96 (by decide +kernel : part f3813 128 96 8=4400289469271)

private theorem p3813k112 : fixed f3813 128 112=110564620720848 :=
  step p3813k104 (by decide +kernel : part f3813 128 104 8=17967190413792)

private theorem p3813k117 : fixed f3813 128 117=166170502186012 :=
  step p3813k112 (by decide +kernel : part f3813 128 112 5=55605881465164)

theorem n3813 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,8,0⟩ ⟨.radial,128,117,0,1,(611/5000),0,1⟩ :=
  of_fixed p3813k117 (by decide +kernel)

end Borcea.HighDrift.Light.L299
