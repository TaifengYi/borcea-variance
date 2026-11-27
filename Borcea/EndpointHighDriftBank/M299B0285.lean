import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3687 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0

private theorem p3687k8 : fixed f3687 128 8=390342316602 :=
  step (rfl : fixed f3687 128 0=0) (by decide +kernel : part f3687 128 0 8=390342316602)

private theorem p3687k16 : fixed f3687 128 16=5330107500240 :=
  step p3687k8 (by decide +kernel : part f3687 128 8 8=4939765183638)

private theorem p3687k24 : fixed f3687 128 24=20946684378554 :=
  step p3687k16 (by decide +kernel : part f3687 128 16 8=15616576878314)

private theorem p3687k32 : fixed f3687 128 32=47829612628261 :=
  step p3687k24 (by decide +kernel : part f3687 128 24 8=26882928249707)

private theorem p3687k40 : fixed f3687 128 40=80667809736819 :=
  step p3687k32 (by decide +kernel : part f3687 128 32 8=32838197108558)

private theorem p3687k48 : fixed f3687 128 48=113488653835558 :=
  step p3687k40 (by decide +kernel : part f3687 128 40 8=32820844098739)

private theorem p3687k56 : fixed f3687 128 56=143374787725503 :=
  step p3687k48 (by decide +kernel : part f3687 128 48 8=29886133889945)

private theorem p3687k64 : fixed f3687 128 64=170766476159521 :=
  step p3687k56 (by decide +kernel : part f3687 128 56 8=27391688434018)

private theorem p3687k72 : fixed f3687 128 72=198770620778270 :=
  step p3687k64 (by decide +kernel : part f3687 128 64 8=28004144618749)

private theorem p3687k80 : fixed f3687 128 80=233524473190878 :=
  step p3687k72 (by decide +kernel : part f3687 128 72 8=34753852412608)

private theorem p3687k88 : fixed f3687 128 88=252377298704649 :=
  step p3687k80 (by decide +kernel : part f3687 128 80 8=18852825513771)

private theorem p3687k96 : fixed f3687 128 96=267661624089299 :=
  step p3687k88 (by decide +kernel : part f3687 128 88 8=15284325384650)

private theorem p3687k104 : fixed f3687 128 104=295281380784030 :=
  step p3687k96 (by decide +kernel : part f3687 128 96 8=27619756694731)

private theorem p3687k112 : fixed f3687 128 112=375481546437457 :=
  step p3687k104 (by decide +kernel : part f3687 128 104 8=80200165653427)

private theorem p3687k113 : fixed f3687 128 113=396106964227882 :=
  step p3687k112 (by decide +kernel : part f3687 128 112 1=20625417790425)

theorem n3687 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,128,113,0,1,(991/10000),0,1⟩ :=
  of_fixed p3687k113 (by decide +kernel)

private def f3688 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0

private theorem p3688k8 : fixed f3688 64 8=331449005193 :=
  step (rfl : fixed f3688 64 0=0) (by decide +kernel : part f3688 64 0 8=331449005193)

private theorem p3688k16 : fixed f3688 64 16=2827301901246 :=
  step p3688k8 (by decide +kernel : part f3688 64 8 8=2495852896053)

private theorem p3688k24 : fixed f3688 64 24=6294733034880 :=
  step p3688k16 (by decide +kernel : part f3688 64 16 8=3467431133634)

private theorem p3688k32 : fixed f3688 64 32=8966699630856 :=
  step p3688k24 (by decide +kernel : part f3688 64 24 8=2671966595976)

private theorem p3688k40 : fixed f3688 64 40=11698546619711 :=
  step p3688k32 (by decide +kernel : part f3688 64 32 8=2731846988855)

private theorem p3688k48 : fixed f3688 64 48=13100259693770 :=
  step p3688k40 (by decide +kernel : part f3688 64 40 8=1401713074059)

private theorem p3688k56 : fixed f3688 64 56=18059008634841 :=
  step p3688k48 (by decide +kernel : part f3688 64 48 8=4958748941071)

private theorem p3688k57 : fixed f3688 64 57=20365416972656 :=
  step p3688k56 (by decide +kernel : part f3688 64 56 1=2306408337815)

theorem n3688 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,64,57,0,1,(991/10000),0,1⟩ :=
  of_fixed p3688k57 (by decide +kernel)

private def f3690 : Frame := frame ((⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0

private theorem p3690k8 : fixed f3690 32 8=193123556559 :=
  step (rfl : fixed f3690 32 0=0) (by decide +kernel : part f3690 32 0 8=193123556559)

private theorem p3690k16 : fixed f3690 32 16=654553705945 :=
  step p3690k8 (by decide +kernel : part f3690 32 8 8=461430149386)

private theorem p3690k24 : fixed f3690 32 24=1060413793003 :=
  step p3690k16 (by decide +kernel : part f3690 32 16 8=405860087058)

private theorem p3690k27 : fixed f3690 32 27=1391319504451 :=
  step p3690k24 (by decide +kernel : part f3690 32 24 3=330905711448)

theorem n3690 : priced ⟨⟨⟨(10961/25000),(6211/12500)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.gaussian,32,27,0,1,(1027/10000),0,1⟩ :=
  of_fixed p3690k27 (by decide +kernel)

private def f3692 : Frame := frame ((⟨⟨⟨(10961/25000),(23383/50000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0

private theorem p3692k8 : fixed f3692 128 8=387540524848 :=
  step (rfl : fixed f3692 128 0=0) (by decide +kernel : part f3692 128 0 8=387540524848)

private theorem p3692k16 : fixed f3692 128 16=5170251937236 :=
  step p3692k8 (by decide +kernel : part f3692 128 8 8=4782711412388)

private theorem p3692k24 : fixed f3692 128 24=19603149030141 :=
  step p3692k16 (by decide +kernel : part f3692 128 16 8=14432897092905)

private theorem p3692k32 : fixed f3692 128 32=42857849462461 :=
  step p3692k24 (by decide +kernel : part f3692 128 24 8=23254700432320)

private theorem p3692k40 : fixed f3692 128 40=69050298822040 :=
  step p3692k32 (by decide +kernel : part f3692 128 32 8=26192449359579)

private theorem p3692k48 : fixed f3692 128 48=92987232275946 :=
  step p3692k40 (by decide +kernel : part f3692 128 40 8=23936933453906)

private theorem p3692k56 : fixed f3692 128 56=112919642893904 :=
  step p3692k48 (by decide +kernel : part f3692 128 48 8=19932410617958)

private theorem p3692k64 : fixed f3692 128 64=129805494779525 :=
  step p3692k56 (by decide +kernel : part f3692 128 56 8=16885851885621)

private theorem p3692k72 : fixed f3692 128 72=146142133761547 :=
  step p3692k64 (by decide +kernel : part f3692 128 64 8=16336638982022)

private theorem p3692k80 : fixed f3692 128 80=166127069809402 :=
  step p3692k72 (by decide +kernel : part f3692 128 72 8=19984936047855)

private theorem p3692k88 : fixed f3692 128 88=176300285627763 :=
  step p3692k80 (by decide +kernel : part f3692 128 80 8=10173215818361)

private theorem p3692k96 : fixed f3692 128 96=184297244271057 :=
  step p3692k88 (by decide +kernel : part f3692 128 88 8=7996958643294)

private theorem p3692k104 : fixed f3692 128 104=199371410250084 :=
  step p3692k96 (by decide +kernel : part f3692 128 96 8=15074165979027)

private theorem p3692k112 : fixed f3692 128 112=248079358779363 :=
  step p3692k104 (by decide +kernel : part f3692 128 104 8=48707948529279)

private theorem p3692k114 : fixed f3692 128 114=278334211741568 :=
  step p3692k112 (by decide +kernel : part f3692 128 112 2=30254852962205)

theorem n3692 : priced ⟨⟨⟨(10961/25000),(23383/50000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,128,114,0,1,(1061/10000),0,1⟩ :=
  of_fixed p3692k114 (by decide +kernel)

private def f3693 : Frame := frame ((⟨⟨⟨(23383/50000),(6211/12500)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0

private theorem p3693k8 : fixed f3693 64 8=320502177832 :=
  step (rfl : fixed f3693 64 0=0) (by decide +kernel : part f3693 64 0 8=320502177832)

private theorem p3693k16 : fixed f3693 64 16=2493841234638 :=
  step p3693k8 (by decide +kernel : part f3693 64 8 8=2173339056806)

private theorem p3693k24 : fixed f3693 64 24=5023497417051 :=
  step p3693k16 (by decide +kernel : part f3693 64 16 8=2529656182413)

private theorem p3693k32 : fixed f3693 64 32=6611923310065 :=
  step p3693k24 (by decide +kernel : part f3693 64 24 8=1588425893014)

private theorem p3693k40 : fixed f3693 64 40=8065038961208 :=
  step p3693k32 (by decide +kernel : part f3693 64 32 8=1453115651143)

private theorem p3693k48 : fixed f3693 64 48=8807442235865 :=
  step p3693k40 (by decide +kernel : part f3693 64 40 8=742403274657)

private theorem p3693k56 : fixed f3693 64 56=11863881906443 :=
  step p3693k48 (by decide +kernel : part f3693 64 48 8=3056439670578)

private theorem p3693k58 : fixed f3693 64 58=16137011240133 :=
  step p3693k56 (by decide +kernel : part f3693 64 56 2=4273129333690)

theorem n3693 : priced ⟨⟨⟨(23383/50000),(6211/12500)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,16,0⟩ ⟨.radial,64,58,0,1,(283/2500),0,1⟩ :=
  of_fixed p3693k58 (by decide +kernel)

private def f3697 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3697k8 : fixed f3697 128 8=393315277678 :=
  step (rfl : fixed f3697 128 0=0) (by decide +kernel : part f3697 128 0 8=393315277678)

private theorem p3697k16 : fixed f3697 128 16=5503171365430 :=
  step p3697k8 (by decide +kernel : part f3697 128 8 8=5109856087752)

private theorem p3697k24 : fixed f3697 128 24=22463719577531 :=
  step p3697k16 (by decide +kernel : part f3697 128 16 8=16960548212101)

private theorem p3697k32 : fixed f3697 128 32=53759937854787 :=
  step p3697k24 (by decide +kernel : part f3697 128 24 8=31296218277256)

private theorem p3697k40 : fixed f3697 128 40=95405355197992 :=
  step p3697k32 (by decide +kernel : part f3697 128 32 8=41645417343205)

private theorem p3697k48 : fixed f3697 128 48=141190281195082 :=
  step p3697k40 (by decide +kernel : part f3697 128 40 8=45784925997090)

private theorem p3697k56 : fixed f3697 128 56=187113782608625 :=
  step p3697k48 (by decide +kernel : part f3697 128 48 8=45923501413543)

private theorem p3697k64 : fixed f3697 128 64=233070339279156 :=
  step p3697k56 (by decide +kernel : part f3697 128 56 8=45956556670531)

private theorem p3697k72 : fixed f3697 128 72=283296064208233 :=
  step p3697k64 (by decide +kernel : part f3697 128 64 8=50225724929077)

private theorem p3697k80 : fixed f3697 128 80=348962759466390 :=
  step p3697k72 (by decide +kernel : part f3697 128 72 8=65666695258157)

private theorem p3697k88 : fixed f3697 128 88=398417370767867 :=
  step p3697k80 (by decide +kernel : part f3697 128 80 8=49454611301477)

private theorem p3697k96 : fixed f3697 128 96=449715254065384 :=
  step p3697k88 (by decide +kernel : part f3697 128 88 8=51297883297517)

private theorem p3697k97 : fixed f3697 128 97=457901045548759 :=
  step p3697k96 (by decide +kernel : part f3697 128 96 1=8185791483375)

theorem n3697 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,97,0,(491/500),(931/10000),0,1⟩ :=
  of_fixed p3697k97 (by decide +kernel)

private def f3698 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3698k8 : fixed f3698 32 8=199973714520 :=
  step (rfl : fixed f3698 32 0=0) (by decide +kernel : part f3698 32 0 8=199973714520)

private theorem p3698k16 : fixed f3698 32 16=720031724514 :=
  step p3698k8 (by decide +kernel : part f3698 32 8 8=520058009994)

private theorem p3698k24 : fixed f3698 32 24=1316096502157 :=
  step p3698k16 (by decide +kernel : part f3698 32 16 8=596064777643)

private theorem p3698k25 : fixed f3698 32 25=1441384316536 :=
  step p3698k24 (by decide +kernel : part f3698 32 24 1=125287814379)

theorem n3698 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,25,0,(491/500),(1041/10000),0,1⟩ :=
  of_fixed p3698k25 (by decide +kernel)

end Borcea.HighDrift.Light.L299
