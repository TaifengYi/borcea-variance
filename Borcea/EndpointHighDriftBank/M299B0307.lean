import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3968 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3968k8 : fixed f3968 64 8=216346311760 :=
  step (rfl : fixed f3968 64 0=0) (by decide +kernel : part f3968 64 0 8=216346311760)

private theorem p3968k16 : fixed f3968 64 16=679549336059 :=
  step p3968k8 (by decide +kernel : part f3968 64 8 8=463203024299)

private theorem p3968k24 : fixed f3968 64 24=739216030940 :=
  step p3968k16 (by decide +kernel : part f3968 64 16 8=59666694881)

private theorem p3968k32 : fixed f3968 64 32=740705062247 :=
  step p3968k24 (by decide +kernel : part f3968 64 24 8=1489031307)

private theorem p3968k40 : fixed f3968 64 40=740737414200 :=
  step p3968k32 (by decide +kernel : part f3968 64 32 8=32351953)

private theorem p3968k48 : fixed f3968 64 48=740745486104 :=
  step p3968k40 (by decide +kernel : part f3968 64 40 8=8071904)

private theorem p3968k56 : fixed f3968 64 56=741158376455 :=
  step p3968k48 (by decide +kernel : part f3968 64 48 8=412890351)

private theorem p3968k61 : fixed f3968 64 61=1575245830888 :=
  step p3968k56 (by decide +kernel : part f3968 64 56 5=834087454433)

theorem n3968 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(899/5000),0,1⟩ :=
  of_fixed p3968k61 (by decide +kernel)

private def f3971 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3971k8 : fixed f3971 64 8=239339112019 :=
  step (rfl : fixed f3971 64 0=0) (by decide +kernel : part f3971 64 0 8=239339112019)

private theorem p3971k16 : fixed f3971 64 16=917377358564 :=
  step p3971k8 (by decide +kernel : part f3971 64 8 8=678038246545)

private theorem p3971k24 : fixed f3971 64 24=1072349576592 :=
  step p3971k16 (by decide +kernel : part f3971 64 16 8=154972218028)

private theorem p3971k32 : fixed f3971 64 32=1081951284522 :=
  step p3971k24 (by decide +kernel : part f3971 64 24 8=9601707930)

private theorem p3971k40 : fixed f3971 64 40=1082609499234 :=
  step p3971k32 (by decide +kernel : part f3971 64 32 8=658214712)

private theorem p3971k48 : fixed f3971 64 48=1083106396080 :=
  step p3971k40 (by decide +kernel : part f3971 64 40 8=496896846)

private theorem p3971k56 : fixed f3971 64 56=1248004692977 :=
  step p3971k48 (by decide +kernel : part f3971 64 48 8=164898296897)

private theorem p3971k59 : fixed f3971 64 59=3531798721872 :=
  step p3971k56 (by decide +kernel : part f3971 64 56 3=2283794028895)

theorem n3971 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,1,(743/5000),0,1⟩ :=
  of_fixed p3971k59 (by decide +kernel)

private def f3972 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3972k8 : fixed f3972 32 8=39033131053 :=
  step (rfl : fixed f3972 32 0=0) (by decide +kernel : part f3972 32 0 8=39033131053)

private theorem p3972k16 : fixed f3972 32 16=41198510222 :=
  step p3972k8 (by decide +kernel : part f3972 32 8 8=2165379169)

private theorem p3972k24 : fixed f3972 32 24=41199614616 :=
  step p3972k16 (by decide +kernel : part f3972 32 16 8=1104394)

private theorem p3972k30 : fixed f3972 32 30=236879278236 :=
  step p3972k24 (by decide +kernel : part f3972 32 24 6=195679663620)

theorem n3972 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(1769/10000),0,1⟩ :=
  of_fixed p3972k30 (by decide +kernel)

private def f3976 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3976k8 : fixed f3976 32 8=66121672445 :=
  step (rfl : fixed f3976 32 0=0) (by decide +kernel : part f3976 32 0 8=66121672445)

private theorem p3976k16 : fixed f3976 32 16=78834215040 :=
  step p3976k8 (by decide +kernel : part f3976 32 8 8=12712542595)

private theorem p3976k24 : fixed f3976 32 24=78941783013 :=
  step p3976k16 (by decide +kernel : part f3976 32 16 8=107567973)

private theorem p3976k30 : fixed f3976 32 30=735565127605 :=
  step p3976k24 (by decide +kernel : part f3976 32 24 6=656623344592)

theorem n3976 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.split,32,30,0,1,(1509/5000),(17/50),(503/1000)⟩ :=
  of_fixed p3976k30 (by decide +kernel)

private def f3978 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3978k8 : fixed f3978 32 8=66121672445 :=
  step (rfl : fixed f3978 32 0=0) (by decide +kernel : part f3978 32 0 8=66121672445)

private theorem p3978k16 : fixed f3978 32 16=78834215040 :=
  step p3978k8 (by decide +kernel : part f3978 32 8 8=12712542595)

private theorem p3978k24 : fixed f3978 32 24=78941783013 :=
  step p3978k16 (by decide +kernel : part f3978 32 16 8=107567973)

private theorem p3978k30 : fixed f3978 32 30=735565127605 :=
  step p3978k24 (by decide +kernel : part f3978 32 24 6=656623344592)

theorem n3978 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,4⟩ ⟨.radial,32,30,0,1,(371/1250),0,1⟩ :=
  of_fixed p3978k30 (by decide +kernel)

private def f3979 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3979k8 : fixed f3979 128 8=355239543403 :=
  step (rfl : fixed f3979 128 0=0) (by decide +kernel : part f3979 128 0 8=355239543403)

private theorem p3979k16 : fixed f3979 128 16=3603917294703 :=
  step p3979k8 (by decide +kernel : part f3979 128 8 8=3248677751300)

private theorem p3979k24 : fixed f3979 128 24=9196530924065 :=
  step p3979k16 (by decide +kernel : part f3979 128 16 8=5592613629362)

private theorem p3979k32 : fixed f3979 128 32=13165334184420 :=
  step p3979k24 (by decide +kernel : part f3979 128 24 8=3968803260355)

private theorem p3979k40 : fixed f3979 128 40=14732655727581 :=
  step p3979k32 (by decide +kernel : part f3979 128 32 8=1567321543161)

private theorem p3979k48 : fixed f3979 128 48=15151160299017 :=
  step p3979k40 (by decide +kernel : part f3979 128 40 8=418504571436)

private theorem p3979k56 : fixed f3979 128 56=15241308363550 :=
  step p3979k48 (by decide +kernel : part f3979 128 48 8=90148064533)

private theorem p3979k64 : fixed f3979 128 64=15260184992646 :=
  step p3979k56 (by decide +kernel : part f3979 128 56 8=18876629096)

private theorem p3979k72 : fixed f3979 128 72=15264929350217 :=
  step p3979k64 (by decide +kernel : part f3979 128 64 8=4744357571)

private theorem p3979k80 : fixed f3979 128 80=15266754049225 :=
  step p3979k72 (by decide +kernel : part f3979 128 72 8=1824699008)

private theorem p3979k88 : fixed f3979 128 88=15268169302828 :=
  step p3979k80 (by decide +kernel : part f3979 128 80 8=1415253603)

private theorem p3979k96 : fixed f3979 128 96=15271244439128 :=
  step p3979k88 (by decide +kernel : part f3979 128 88 8=3075136300)

private theorem p3979k104 : fixed f3979 128 104=15298750517462 :=
  step p3979k96 (by decide +kernel : part f3979 128 96 8=27506078334)

private theorem p3979k112 : fixed f3979 128 112=16840634500065 :=
  step p3979k104 (by decide +kernel : part f3979 128 104 8=1541883982603)

private theorem p3979k120 : fixed f3979 128 120=77483739751094 :=
  step p3979k112 (by decide +kernel : part f3979 128 112 8=60643105251029)

theorem n3979 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,4,0⟩ ⟨.radial,128,120,0,1,(151/1000),0,1⟩ :=
  of_fixed p3979k120 (by decide +kernel)

private def f3981 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3981k8 : fixed f3981 128 8=334805869722 :=
  step (rfl : fixed f3981 128 0=0) (by decide +kernel : part f3981 128 0 8=334805869722)

private theorem p3981k16 : fixed f3981 128 16=2848094085041 :=
  step p3981k8 (by decide +kernel : part f3981 128 8 8=2513288215319)

private theorem p3981k24 : fixed f3981 128 24=5846031934590 :=
  step p3981k16 (by decide +kernel : part f3981 128 16 8=2997937849549)

private theorem p3981k32 : fixed f3981 128 32=7091328888244 :=
  step p3981k24 (by decide +kernel : part f3981 128 24 8=1245296953654)

private theorem p3981k40 : fixed f3981 128 40=7340099686338 :=
  step p3981k32 (by decide +kernel : part f3981 128 32 8=248770798094)

private theorem p3981k48 : fixed f3981 128 48=7370224390164 :=
  step p3981k40 (by decide +kernel : part f3981 128 40 8=30124703826)

private theorem p3981k56 : fixed f3981 128 56=7373001304677 :=
  step p3981k48 (by decide +kernel : part f3981 128 48 8=2776914513)

private theorem p3981k64 : fixed f3981 128 64=7373260251642 :=
  step p3981k56 (by decide +kernel : part f3981 128 56 8=258946965)

private theorem p3981k72 : fixed f3981 128 72=7373298823724 :=
  step p3981k64 (by decide +kernel : part f3981 128 64 8=38572082)

private theorem p3981k80 : fixed f3981 128 80=7373326996012 :=
  step p3981k72 (by decide +kernel : part f3981 128 72 8=28172288)

private theorem p3981k88 : fixed f3981 128 88=7373365015084 :=
  step p3981k80 (by decide +kernel : part f3981 128 80 8=38019072)

private theorem p3981k96 : fixed f3981 128 96=7373414945324 :=
  step p3981k88 (by decide +kernel : part f3981 128 88 8=49930240)

private theorem p3981k104 : fixed f3981 128 104=7373664098671 :=
  step p3981k96 (by decide +kernel : part f3981 128 96 8=249153347)

private theorem p3981k112 : fixed f3981 128 112=7435533498793 :=
  step p3981k104 (by decide +kernel : part f3981 128 104 8=61869400122)

private theorem p3981k120 : fixed f3981 128 120=18118857667080 :=
  step p3981k112 (by decide +kernel : part f3981 128 112 8=10683324168287)

private theorem p3981k122 : fixed f3981 128 122=46970100206985 :=
  step p3981k120 (by decide +kernel : part f3981 128 120 2=28851242539905)

theorem n3981 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,122,0,1,(899/5000),0,1⟩ :=
  of_fixed p3981k122 (by decide +kernel)

end Borcea.HighDrift.Light.L299
