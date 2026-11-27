import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3919 : Frame := frame ((⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3919k8 : fixed f3919 32 8=71851944872 :=
  step (rfl : fixed f3919 32 0=0) (by decide +kernel : part f3919 32 0 8=71851944872)

private theorem p3919k16 : fixed f3919 32 16=90768604586 :=
  step p3919k8 (by decide +kernel : part f3919 32 8 8=18916659714)

private theorem p3919k24 : fixed f3919 32 24=92386124569 :=
  step p3919k16 (by decide +kernel : part f3919 32 16 8=1617519983)

private theorem p3919k30 : fixed f3919 32 30=439512331017 :=
  step p3919k24 (by decide +kernel : part f3919 32 24 6=347126206448)

theorem n3919 : priced ⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,32,30,0,(949/1000),(267/625),0,1⟩ :=
  of_fixed p3919k30 (by decide +kernel)

private def f3920 : Frame := frame ((⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3920k8 : fixed f3920 64 8=243048391044 :=
  step (rfl : fixed f3920 64 0=0) (by decide +kernel : part f3920 64 0 8=243048391044)

private theorem p3920k16 : fixed f3920 64 16=975447228643 :=
  step p3920k8 (by decide +kernel : part f3920 64 8 8=732398837599)

private theorem p3920k24 : fixed f3920 64 24=1179569275692 :=
  step p3920k16 (by decide +kernel : part f3920 64 16 8=204122047049)

private theorem p3920k32 : fixed f3920 64 32=1201681379087 :=
  step p3920k24 (by decide +kernel : part f3920 64 24 8=22112103395)

private theorem p3920k40 : fixed f3920 64 40=1208086527948 :=
  step p3920k32 (by decide +kernel : part f3920 64 32 8=6405148861)

private theorem p3920k48 : fixed f3920 64 48=1214182485780 :=
  step p3920k40 (by decide +kernel : part f3920 64 40 8=6095957832)

private theorem p3920k56 : fixed f3920 64 56=1301513869744 :=
  step p3920k48 (by decide +kernel : part f3920 64 48 8=87331383964)

private theorem p3920k60 : fixed f3920 64 60=3934857559033 :=
  step p3920k56 (by decide +kernel : part f3920 64 56 4=2633343689289)

theorem n3920 : priced ⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,64,60,0,(949/1000),(1941/10000),0,1⟩ :=
  of_fixed p3920k60 (by decide +kernel)

private def f3921 : Frame := frame ((⟨⟨⟨(81829/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3921k8 : fixed f3921 128 8=353720773594 :=
  step (rfl : fixed f3921 128 0=0) (by decide +kernel : part f3921 128 0 8=353720773594)

private theorem p3921k16 : fixed f3921 128 16=3547369901338 :=
  step p3921k8 (by decide +kernel : part f3921 128 8 8=3193649127744)

private theorem p3921k24 : fixed f3921 128 24=8954226139235 :=
  step p3921k16 (by decide +kernel : part f3921 128 16 8=5406856237897)

private theorem p3921k32 : fixed f3921 128 32=12767221832550 :=
  step p3921k24 (by decide +kernel : part f3921 128 24 8=3812995693315)

private theorem p3921k40 : fixed f3921 128 40=14316068257038 :=
  step p3921k32 (by decide +kernel : part f3921 128 32 8=1548846424488)

private theorem p3921k48 : fixed f3921 128 48=14771632586785 :=
  step p3921k40 (by decide +kernel : part f3921 128 40 8=455564329747)

private theorem p3921k56 : fixed f3921 128 56=14892758238592 :=
  step p3921k48 (by decide +kernel : part f3921 128 48 8=121125651807)

private theorem p3921k64 : fixed f3921 128 64=14929959374620 :=
  step p3921k56 (by decide +kernel : part f3921 128 56 8=37201136028)

private theorem p3921k72 : fixed f3921 128 72=14947522455587 :=
  step p3921k64 (by decide +kernel : part f3921 128 64 8=17563080967)

private theorem p3921k80 : fixed f3921 128 80=14965430573945 :=
  step p3921k72 (by decide +kernel : part f3921 128 72 8=17908118358)

private theorem p3921k88 : fixed f3921 128 88=14980872884773 :=
  step p3921k80 (by decide +kernel : part f3921 128 80 8=15442310828)

private theorem p3921k96 : fixed f3921 128 96=14995770777508 :=
  step p3921k88 (by decide +kernel : part f3921 128 88 8=14897892735)

private theorem p3921k104 : fixed f3921 128 104=15041311842019 :=
  step p3921k96 (by decide +kernel : part f3921 128 96 8=45541064511)

private theorem p3921k112 : fixed f3921 128 112=15522339275156 :=
  step p3921k104 (by decide +kernel : part f3921 128 104 8=481027433137)

private theorem p3921k120 : fixed f3921 128 120=35544332398289 :=
  step p3921k112 (by decide +kernel : part f3921 128 112 8=20021993123133)

private theorem p3921k122 : fixed f3921 128 122=80974886405864 :=
  step p3921k120 (by decide +kernel : part f3921 128 120 2=45430554007575)

theorem n3921 : priced ⟨⟨⟨(81829/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,122,0,(949/1000),(2013/10000),0,1⟩ :=
  of_fixed p3921k122 (by decide +kernel)

private def f3924 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3924k8 : fixed f3924 64 8=269580147570 :=
  step (rfl : fixed f3924 64 0=0) (by decide +kernel : part f3924 64 0 8=269580147570)

private theorem p3924k16 : fixed f3924 64 16=1358292968546 :=
  step p3924k8 (by decide +kernel : part f3924 64 8 8=1088712820976)

private theorem p3924k24 : fixed f3924 64 24=1874203039618 :=
  step p3924k16 (by decide +kernel : part f3924 64 16 8=515910071072)

private theorem p3924k32 : fixed f3924 64 32=1983747207058 :=
  step p3924k24 (by decide +kernel : part f3924 64 24 8=109544167440)

private theorem p3924k40 : fixed f3924 64 40=2034126850736 :=
  step p3924k32 (by decide +kernel : part f3924 64 32 8=50379643678)

private theorem p3924k48 : fixed f3924 64 48=2070549045494 :=
  step p3924k40 (by decide +kernel : part f3924 64 40 8=36422194758)

private theorem p3924k56 : fixed f3924 64 56=2398771421705 :=
  step p3924k48 (by decide +kernel : part f3924 64 48 8=328222376211)

private theorem p3924k59 : fixed f3924 64 59=4682565450600 :=
  step p3924k56 (by decide +kernel : part f3924 64 56 3=2283794028895)

theorem n3924 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,(471/500),(743/5000),0,1⟩ :=
  of_fixed p3924k59 (by decide +kernel)

private def f3925 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3925k8 : fixed f3925 32 8=60004848003 :=
  step (rfl : fixed f3925 32 0=0) (by decide +kernel : part f3925 32 0 8=60004848003)

private theorem p3925k16 : fixed f3925 32 16=70581319915 :=
  step p3925k8 (by decide +kernel : part f3925 32 8 8=10576471912)

private theorem p3925k24 : fixed f3925 32 24=71083903037 :=
  step p3925k16 (by decide +kernel : part f3925 32 16 8=502583122)

private theorem p3925k30 : fixed f3925 32 30=271125291402 :=
  step p3925k24 (by decide +kernel : part f3925 32 24 6=200041388365)

theorem n3925 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,(471/500),(1769/10000),0,1⟩ :=
  of_fixed p3925k30 (by decide +kernel)

private def f3928 : Frame := frame ((⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3928k8 : fixed f3928 64 8=267790107652 :=
  step (rfl : fixed f3928 64 0=0) (by decide +kernel : part f3928 64 0 8=267790107652)

private theorem p3928k16 : fixed f3928 64 16=1328713425443 :=
  step p3928k8 (by decide +kernel : part f3928 64 8 8=1060923317791)

private theorem p3928k24 : fixed f3928 64 24=1814522686738 :=
  step p3928k16 (by decide +kernel : part f3928 64 16 8=485809261295)

private theorem p3928k32 : fixed f3928 64 32=1913331520073 :=
  step p3928k24 (by decide +kernel : part f3928 64 24 8=98808833335)

private theorem p3928k40 : fixed f3928 64 40=1957440529988 :=
  step p3928k32 (by decide +kernel : part f3928 64 32 8=44109009915)

private theorem p3928k48 : fixed f3928 64 48=1988805814448 :=
  step p3928k40 (by decide +kernel : part f3928 64 40 8=31365284460)

private theorem p3928k56 : fixed f3928 64 56=2279101045645 :=
  step p3928k48 (by decide +kernel : part f3928 64 48 8=290295231197)

private theorem p3928k60 : fixed f3928 64 60=7714485646447 :=
  step p3928k56 (by decide +kernel : part f3928 64 56 4=5435384600802)

theorem n3928 : priced ⟨⟨⟨(491/800),(73063/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,64,60,0,(949/1000),(133/400),0,1⟩ :=
  of_fixed p3928k60 (by decide +kernel)

private def f3930 : Frame := frame ((⟨⟨⟨(491/800),(67219/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3930k8 : fixed f3930 128 8=366724460436 :=
  step (rfl : fixed f3930 128 0=0) (by decide +kernel : part f3930 128 0 8=366724460436)

private theorem p3930k16 : fixed f3930 128 16=4108480505779 :=
  step p3930k8 (by decide +kernel : part f3930 128 8 8=3741756045343)

private theorem p3930k24 : fixed f3930 128 24=12049386987887 :=
  step p3930k16 (by decide +kernel : part f3930 128 16 8=7940906482108)

private theorem p3930k32 : fixed f3930 128 32=19792142470330 :=
  step p3930k24 (by decide +kernel : part f3930 128 24 8=7742755482443)

private theorem p3930k40 : fixed f3930 128 40=24490465132491 :=
  step p3930k32 (by decide +kernel : part f3930 128 32 8=4698322662161)

private theorem p3930k48 : fixed f3930 128 48=26652991432453 :=
  step p3930k40 (by decide +kernel : part f3930 128 40 8=2162526299962)

private theorem p3930k56 : fixed f3930 128 56=27557103924912 :=
  step p3930k48 (by decide +kernel : part f3930 128 48 8=904112492459)

private theorem p3930k64 : fixed f3930 128 64=27972885106971 :=
  step p3930k56 (by decide +kernel : part f3930 128 56 8=415781182059)

private theorem p3930k72 : fixed f3930 128 72=28234079049112 :=
  step p3930k64 (by decide +kernel : part f3930 128 64 8=261193942141)

private theorem p3930k80 : fixed f3930 128 80=28522377632782 :=
  step p3930k72 (by decide +kernel : part f3930 128 72 8=288298583670)

private theorem p3930k88 : fixed f3930 128 88=28665437684959 :=
  step p3930k80 (by decide +kernel : part f3930 128 80 8=143060052177)

private theorem p3930k96 : fixed f3930 128 96=28771088534848 :=
  step p3930k88 (by decide +kernel : part f3930 128 88 8=105650849889)

private theorem p3930k104 : fixed f3930 128 104=29040284968079 :=
  step p3930k96 (by decide +kernel : part f3930 128 96 8=269196433231)

private theorem p3930k112 : fixed f3930 128 112=30893670950043 :=
  step p3930k104 (by decide +kernel : part f3930 128 104 8=1853385981964)

private theorem p3930k120 : fixed f3930 128 120=75747584619995 :=
  step p3930k112 (by decide +kernel : part f3930 128 112 8=44853913669952)

theorem n3930 : priced ⟨⟨⟨(491/800),(67219/100000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,128,120,0,(949/1000),(151/1000),0,1⟩ :=
  of_fixed p3930k120 (by decide +kernel)

end Borcea.HighDrift.Light.L299
