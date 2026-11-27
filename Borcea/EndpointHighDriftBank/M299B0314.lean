import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4060 : Frame := frame ((⟨⟨⟨(48219/50000),(173/160)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4060k8 : fixed f4060 64 8=190631252036 :=
  step (rfl : fixed f4060 64 0=0) (by decide +kernel : part f4060 64 0 8=190631252036)

private theorem p4060k16 : fixed f4060 64 16=494181768760 :=
  step p4060k8 (by decide +kernel : part f4060 64 8 8=303550516724)

private theorem p4060k24 : fixed f4060 64 24=518588470145 :=
  step p4060k16 (by decide +kernel : part f4060 64 16 8=24406701385)

private theorem p4060k32 : fixed f4060 64 32=519103995560 :=
  step p4060k24 (by decide +kernel : part f4060 64 24 8=515525415)

private theorem p4060k40 : fixed f4060 64 40=519151700680 :=
  step p4060k32 (by decide +kernel : part f4060 64 32 8=47705120)

private theorem p4060k48 : fixed f4060 64 48=519359454491 :=
  step p4060k40 (by decide +kernel : part f4060 64 40 8=207753811)

private theorem p4060k56 : fixed f4060 64 56=526218604868 :=
  step p4060k48 (by decide +kernel : part f4060 64 48 8=6859150377)

private theorem p4060k61 : fixed f4060 64 61=2643582848291 :=
  step p4060k56 (by decide +kernel : part f4060 64 56 5=2117364243423)

theorem n4060 : priced ⟨⟨⟨(48219/50000),(173/160)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(2373/10000),0,1⟩ :=
  of_fixed p4060k61 (by decide +kernel)

private def f4061 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4061k8 : fixed f4061 128 8=332048563868 :=
  step (rfl : fixed f4061 128 0=0) (by decide +kernel : part f4061 128 0 8=332048563868)

private theorem p4061k16 : fixed f4061 128 16=2762839210581 :=
  step p4061k8 (by decide +kernel : part f4061 128 8 8=2430790646713)

private theorem p4061k24 : fixed f4061 128 24=5556467967647 :=
  step p4061k16 (by decide +kernel : part f4061 128 16 8=2793628757066)

private theorem p4061k32 : fixed f4061 128 32=6682395488011 :=
  step p4061k24 (by decide +kernel : part f4061 128 24 8=1125927520364)

private theorem p4061k40 : fixed f4061 128 40=6909868778344 :=
  step p4061k32 (by decide +kernel : part f4061 128 32 8=227473290333)

private theorem p4061k48 : fixed f4061 128 48=6940390484389 :=
  step p4061k40 (by decide +kernel : part f4061 128 40 8=30521706045)

private theorem p4061k56 : fixed f4061 128 56=6944043074546 :=
  step p4061k48 (by decide +kernel : part f4061 128 48 8=3652590157)

private theorem p4061k64 : fixed f4061 128 64=6944594988235 :=
  step p4061k56 (by decide +kernel : part f4061 128 56 8=551913689)

private theorem p4061k72 : fixed f4061 128 72=6944760165046 :=
  step p4061k64 (by decide +kernel : part f4061 128 64 8=165176811)

private theorem p4061k80 : fixed f4061 128 80=6944912788308 :=
  step p4061k72 (by decide +kernel : part f4061 128 72 8=152623262)

private theorem p4061k88 : fixed f4061 128 88=6945340229952 :=
  step p4061k80 (by decide +kernel : part f4061 128 80 8=427441644)

private theorem p4061k96 : fixed f4061 128 96=6946010727785 :=
  step p4061k88 (by decide +kernel : part f4061 128 88 8=670497833)

private theorem p4061k104 : fixed f4061 128 104=6948556820858 :=
  step p4061k96 (by decide +kernel : part f4061 128 96 8=2546093073)

private theorem p4061k112 : fixed f4061 128 112=6986193799595 :=
  step p4061k104 (by decide +kernel : part f4061 128 104 8=37636978737)

private theorem p4061k120 : fixed f4061 128 120=10798541903582 :=
  step p4061k112 (by decide +kernel : part f4061 128 112 8=3812348103987)

private theorem p4061k123 : fixed f4061 128 123=45439864844342 :=
  step p4061k120 (by decide +kernel : part f4061 128 120 3=34641322940760)

theorem n4061 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,123,0,1,(417/2000),0,1⟩ :=
  of_fixed p4061k123 (by decide +kernel)

private def f4064 : Frame := frame ((⟨⟨⟨(173/160),(119813/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4064k8 : fixed f4064 128 8=318728201545 :=
  step (rfl : fixed f4064 128 0=0) (by decide +kernel : part f4064 128 0 8=318728201545)

private theorem p4064k16 : fixed f4064 128 16=2361940351620 :=
  step p4064k8 (by decide +kernel : part f4064 128 8 8=2043212150075)

private theorem p4064k24 : fixed f4064 128 24=4199000928254 :=
  step p4064k16 (by decide +kernel : part f4064 128 16 8=1837060576634)

private theorem p4064k32 : fixed f4064 128 32=4716669486703 :=
  step p4064k24 (by decide +kernel : part f4064 128 24 8=517668558449)

private theorem p4064k40 : fixed f4064 128 40=4783333448199 :=
  step p4064k32 (by decide +kernel : part f4064 128 32 8=66663961496)

private theorem p4064k48 : fixed f4064 128 48=4788710886570 :=
  step p4064k40 (by decide +kernel : part f4064 128 40 8=5377438371)

private theorem p4064k56 : fixed f4064 128 56=4789096286134 :=
  step p4064k48 (by decide +kernel : part f4064 128 48 8=385399564)

private theorem p4064k64 : fixed f4064 128 64=4789139479103 :=
  step p4064k56 (by decide +kernel : part f4064 128 56 8=43192969)

private theorem p4064k72 : fixed f4064 128 72=4789159672383 :=
  step p4064k64 (by decide +kernel : part f4064 128 64 8=20193280)

private theorem p4064k80 : fixed f4064 128 80=4789187844671 :=
  step p4064k72 (by decide +kernel : part f4064 128 72 8=28172288)

private theorem p4064k88 : fixed f4064 128 88=4789256158925 :=
  step p4064k80 (by decide +kernel : part f4064 128 80 8=68314254)

private theorem p4064k96 : fixed f4064 128 96=4789400309181 :=
  step p4064k88 (by decide +kernel : part f4064 128 88 8=144150256)

private theorem p4064k104 : fixed f4064 128 104=4789796130279 :=
  step p4064k96 (by decide +kernel : part f4064 128 96 8=395821098)

private theorem p4064k112 : fixed f4064 128 112=4797153328278 :=
  step p4064k104 (by decide +kernel : part f4064 128 104 8=7357197999)

private theorem p4064k120 : fixed f4064 128 120=6184490433903 :=
  step p4064k112 (by decide +kernel : part f4064 128 112 8=1387337105625)

private theorem p4064k123 : fixed f4064 128 123=23906675718492 :=
  step p4064k120 (by decide +kernel : part f4064 128 120 3=17722185284589)

theorem n4064 : priced ⟨⟨⟨(173/160),(119813/100000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,123,0,1,(1309/5000),0,1⟩ :=
  of_fixed p4064k123 (by decide +kernel)

private def f4065 : Frame := frame ((⟨⟨⟨(119813/100000),(263/200)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4065k8 : fixed f4065 64 8=132984376859 :=
  step (rfl : fixed f4065 64 0=0) (by decide +kernel : part f4065 64 0 8=132984376859)

private theorem p4065k16 : fixed f4065 64 16=224113187759 :=
  step p4065k8 (by decide +kernel : part f4065 64 8 8=91128810900)

private theorem p4065k24 : fixed f4065 64 24=225194849619 :=
  step p4065k16 (by decide +kernel : part f4065 64 16 8=1081661860)

private theorem p4065k32 : fixed f4065 64 32=225197572174 :=
  step p4065k24 (by decide +kernel : part f4065 64 24 8=2722555)

private theorem p4065k40 : fixed f4065 64 40=225200841581 :=
  step p4065k32 (by decide +kernel : part f4065 64 32 8=3269407)

private theorem p4065k48 : fixed f4065 64 48=225209086829 :=
  step p4065k40 (by decide +kernel : part f4065 64 40 8=8245248)

private theorem p4065k56 : fixed f4065 64 56=225322877183 :=
  step p4065k48 (by decide +kernel : part f4065 64 48 8=113790354)

private theorem p4065k62 : fixed f4065 64 62=2708535597719 :=
  step p4065k56 (by decide +kernel : part f4065 64 56 6=2483212720536)

theorem n4065 : priced ⟨⟨⟨(119813/100000),(263/200)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(2901/10000),0,1⟩ :=
  of_fixed p4065k62 (by decide +kernel)

private def f4066 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4066k8 : fixed f4066 64 8=121521089233 :=
  step (rfl : fixed f4066 64 0=0) (by decide +kernel : part f4066 64 0 8=121521089233)

private theorem p4066k16 : fixed f4066 64 16=189826665942 :=
  step p4066k8 (by decide +kernel : part f4066 64 8 8=68305576709)

private theorem p4066k24 : fixed f4066 64 24=190316923583 :=
  step p4066k16 (by decide +kernel : part f4066 64 16 8=490257641)

private theorem p4066k32 : fixed f4066 64 32=190318658930 :=
  step p4066k24 (by decide +kernel : part f4066 64 24 8=1735347)

private theorem p4066k40 : fixed f4066 64 40=190321928337 :=
  step p4066k32 (by decide +kernel : part f4066 64 32 8=3269407)

private theorem p4066k48 : fixed f4066 64 48=190330173585 :=
  step p4066k40 (by decide +kernel : part f4066 64 40 8=8245248)

private theorem p4066k56 : fixed f4066 64 56=190366101756 :=
  step p4066k48 (by decide +kernel : part f4066 64 48 8=35928171)

private theorem p4066k62 : fixed f4066 64 62=1764601705941 :=
  step p4066k56 (by decide +kernel : part f4066 64 56 6=1574235604185)

theorem n4066 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(1309/5000),0,1⟩ :=
  of_fixed p4066k62 (by decide +kernel)

private def f4069 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4069k8 : fixed f4069 16 8=8883776084 :=
  step (rfl : fixed f4069 16 0=0) (by decide +kernel : part f4069 16 0 8=8883776084)

private theorem p4069k15 : fixed f4069 16 15=11841229522 :=
  step p4069k8 (by decide +kernel : part f4069 16 8 7=2957453438)

theorem n4069 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(1059/10000),0,1⟩ :=
  of_fixed p4069k15 (by decide +kernel)

private def f4070 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4070k8 : fixed f4070 64 8=189729011279 :=
  step (rfl : fixed f4070 64 0=0) (by decide +kernel : part f4070 64 0 8=189729011279)

private theorem p4070k16 : fixed f4070 64 16=477627150477 :=
  step p4070k8 (by decide +kernel : part f4070 64 8 8=287898139198)

private theorem p4070k24 : fixed f4070 64 24=495397075181 :=
  step p4070k16 (by decide +kernel : part f4070 64 16 8=17769924704)

private theorem p4070k32 : fixed f4070 64 32=495537323057 :=
  step p4070k24 (by decide +kernel : part f4070 64 24 8=140247876)

private theorem p4070k40 : fixed f4070 64 40=495540867154 :=
  step p4070k32 (by decide +kernel : part f4070 64 32 8=3544097)

private theorem p4070k48 : fixed f4070 64 48=495550320193 :=
  step p4070k40 (by decide +kernel : part f4070 64 40 8=9453039)

private theorem p4070k56 : fixed f4070 64 56=878593336283 :=
  step p4070k48 (by decide +kernel : part f4070 64 48 8=383043016090)

private theorem p4070k58 : fixed f4070 64 58=2881940080253 :=
  step p4070k56 (by decide +kernel : part f4070 64 56 2=2003346743970)

theorem n4070 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1351/10000),0,1⟩ :=
  of_fixed p4070k58 (by decide +kernel)

end Borcea.HighDrift.Light.L299
