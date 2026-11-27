import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2083 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (102822517623399121379) 1000000000000000000), (Rat.mk' (45326819727) 320000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2083_eq : frame ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7559/10000)=f2083 := by decide +kernel

private theorem p2083k8 : fixed f2083 64 8=343886088645 :=
  step (rfl : fixed f2083 64 0=0) (by decide +kernel : part f2083 64 0 8=343886088645)

private theorem p2083k16 : fixed f2083 64 16=3295458488931 :=
  step p2083k8 (by decide +kernel : part f2083 64 8 8=2951572400286)

private theorem p2083k24 : fixed f2083 64 24=8674376975472 :=
  step p2083k16 (by decide +kernel : part f2083 64 16 8=5378918486541)

private theorem p2083k32 : fixed f2083 64 32=14874506972433 :=
  step p2083k24 (by decide +kernel : part f2083 64 24 8=6200129996961)

private theorem p2083k40 : fixed f2083 64 40=19225936549928 :=
  step p2083k32 (by decide +kernel : part f2083 64 32 8=4351429577495)

private theorem p2083k48 : fixed f2083 64 48=20002048519073 :=
  step p2083k40 (by decide +kernel : part f2083 64 40 8=776111969145)

private theorem p2083k54 : fixed f2083 64 54=21912622983823 :=
  step p2083k48 (by decide +kernel : part f2083 64 48 6=1910574464750)

theorem n2083 : fixed (frame ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7559/10000)) 64 54=21912622983823 := f2083_eq ▸ p2083k54

private def f2084 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (544713881254263) 4882812500000), (Rat.mk' (6475259961) 40000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2084_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7559/10000)=f2084 := by decide +kernel

private theorem p2084k8 : fixed f2084 64 8=338612219896 :=
  step (rfl : fixed f2084 64 0=0) (by decide +kernel : part f2084 64 0 8=338612219896)

private theorem p2084k16 : fixed f2084 64 16=3109491715867 :=
  step p2084k8 (by decide +kernel : part f2084 64 8 8=2770879495971)

private theorem p2084k24 : fixed f2084 64 24=7786572290888 :=
  step p2084k16 (by decide +kernel : part f2084 64 16 8=4677080575021)

private theorem p2084k32 : fixed f2084 64 32=12759459339715 :=
  step p2084k24 (by decide +kernel : part f2084 64 24 8=4972887048827)

private theorem p2084k40 : fixed f2084 64 40=15972134511891 :=
  step p2084k32 (by decide +kernel : part f2084 64 32 8=3212675172176)

private theorem p2084k48 : fixed f2084 64 48=16425149890562 :=
  step p2084k40 (by decide +kernel : part f2084 64 40 8=453015378671)

private theorem p2084k54 : fixed f2084 64 54=17591647492753 :=
  step p2084k48 (by decide +kernel : part f2084 64 48 6=1166497602191)

theorem n2084 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7559/10000)) 64 54=17591647492753 := f2084_eq ▸ p2084k54

private def f2087 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (5280306632404011) 61035156250000), (Rat.mk' (58277339649) 400000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2087_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (3601/5000)=f2087 := by decide +kernel

private theorem p2087k8 : fixed f2087 32 8=202803299076 :=
  step (rfl : fixed f2087 32 0=0) (by decide +kernel : part f2087 32 0 8=202803299076)

private theorem p2087k16 : fixed f2087 32 16=570248489272 :=
  step p2087k8 (by decide +kernel : part f2087 32 8 8=367445190196)

private theorem p2087k24 : fixed f2087 32 24=698951956816 :=
  step p2087k16 (by decide +kernel : part f2087 32 16 8=128703467544)

private theorem p2087k25 : fixed f2087 32 25=791304045610 :=
  step p2087k24 (by decide +kernel : part f2087 32 24 1=92352088794)

theorem n2087 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (3601/5000)) 32 25=791304045610 := f2087_eq ▸ p2087k25

private def f2089 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (5280306632404011) 61035156250000), (Rat.mk' (407941377543) 3200000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2089_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (3601/5000)=f2089 := by decide +kernel

private theorem p2089k8 : fixed f2089 128 8=391105977440 :=
  step (rfl : fixed f2089 128 0=0) (by decide +kernel : part f2089 128 0 8=391105977440)

private theorem p2089k16 : fixed f2089 128 16=5376485266297 :=
  step p2089k8 (by decide +kernel : part f2089 128 8 8=4985379288857)

private theorem p2089k24 : fixed f2089 128 24=21417365442436 :=
  step p2089k16 (by decide +kernel : part f2089 128 16 8=16040880176139)

private theorem p2089k32 : fixed f2089 128 32=50046417641647 :=
  step p2089k24 (by decide +kernel : part f2089 128 24 8=28629052199211)

private theorem p2089k40 : fixed f2089 128 40=87427140840539 :=
  step p2089k32 (by decide +kernel : part f2089 128 32 8=37380723198892)

private theorem p2089k48 : fixed f2089 128 48=129281808189906 :=
  step p2089k40 (by decide +kernel : part f2089 128 40 8=41854667349367)

private theorem p2089k56 : fixed f2089 128 56=174992254506804 :=
  step p2089k48 (by decide +kernel : part f2089 128 48 8=45710446316898)

private theorem p2089k64 : fixed f2089 128 64=230243179420417 :=
  step p2089k56 (by decide +kernel : part f2089 128 56 8=55250924913613)

private theorem p2089k72 : fixed f2089 128 72=302132903624361 :=
  step p2089k64 (by decide +kernel : part f2089 128 64 8=71889724203944)

private theorem p2089k80 : fixed f2089 128 80=337380103701239 :=
  step p2089k72 (by decide +kernel : part f2089 128 72 8=35247200076878)

private theorem p2089k88 : fixed f2089 128 88=349718308251063 :=
  step p2089k80 (by decide +kernel : part f2089 128 80 8=12338204549824)

private theorem p2089k96 : fixed f2089 128 96=364314401797871 :=
  step p2089k88 (by decide +kernel : part f2089 128 88 8=14596093546808)

private theorem p2089k101 : fixed f2089 128 101=379391508875890 :=
  step p2089k96 (by decide +kernel : part f2089 128 96 5=15077107078019)

theorem n2089 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (3601/5000)) 128 101=379391508875890 := f2089_eq ▸ p2089k101

private def f2090 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (123619218818823) 1220703125000), (Rat.mk' (58277339649) 400000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2090_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (3601/5000)=f2090 := by decide +kernel

private theorem p2090k8 : fixed f2090 32 8=194579977300 :=
  step (rfl : fixed f2090 32 0=0) (by decide +kernel : part f2090 32 0 8=194579977300)

private theorem p2090k16 : fixed f2090 32 16=806043126470 :=
  step p2090k8 (by decide +kernel : part f2090 32 8 8=611463149170)

private theorem p2090k24 : fixed f2090 32 24=1236942476140 :=
  step p2090k16 (by decide +kernel : part f2090 32 16 8=430899349670)

private theorem p2090k25 : fixed f2090 32 25=1277552170174 :=
  step p2090k24 (by decide +kernel : part f2090 32 24 1=40609694034)

theorem n2090 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (3601/5000)) 32 25=1277552170174 := f2090_eq ▸ p2090k25

private def f2092 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (3664843299) 39062500), (Rat.mk' (45326819727) 320000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2092_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3601/5000)=f2092 := by decide +kernel

private theorem p2092k8 : fixed f2092 128 8=389508868621 :=
  step (rfl : fixed f2092 128 0=0) (by decide +kernel : part f2092 128 0 8=389508868621)

private theorem p2092k16 : fixed f2092 128 16=5284708149133 :=
  step p2092k8 (by decide +kernel : part f2092 128 8 8=4895199280512)

private theorem p2092k24 : fixed f2092 128 24=20632420967713 :=
  step p2092k16 (by decide +kernel : part f2092 128 16 8=15347712818580)

private theorem p2092k32 : fixed f2092 128 32=47054585460060 :=
  step p2092k24 (by decide +kernel : part f2092 128 24 8=26422164492347)

private theorem p2092k40 : fixed f2092 128 40=80117401875176 :=
  step p2092k32 (by decide +kernel : part f2092 128 32 8=33062816415116)

private theorem p2092k48 : fixed f2092 128 48=115547094573486 :=
  step p2092k40 (by decide +kernel : part f2092 128 40 8=35429692698310)

private theorem p2092k56 : fixed f2092 128 56=152774267783693 :=
  step p2092k48 (by decide +kernel : part f2092 128 48 8=37227173210207)

private theorem p2092k64 : fixed f2092 128 64=196660928828275 :=
  step p2092k56 (by decide +kernel : part f2092 128 56 8=43886661044582)

private theorem p2092k72 : fixed f2092 128 72=252992287792393 :=
  step p2092k64 (by decide +kernel : part f2092 128 64 8=56331358964118)

private theorem p2092k80 : fixed f2092 128 80=278298945117167 :=
  step p2092k72 (by decide +kernel : part f2092 128 72 8=25306657324774)

private theorem p2092k88 : fixed f2092 128 88=286103466378914 :=
  step p2092k80 (by decide +kernel : part f2092 128 80 8=7804521261747)

private theorem p2092k96 : fixed f2092 128 96=295141958431709 :=
  step p2092k88 (by decide +kernel : part f2092 128 88 8=9038492052795)

private theorem p2092k104 : fixed f2092 128 104=313840123503534 :=
  step p2092k96 (by decide +kernel : part f2092 128 96 8=18698165071825)

private theorem p2092k107 : fixed f2092 128 107=328538542113327 :=
  step p2092k104 (by decide +kernel : part f2092 128 104 3=14698418609793)

theorem n2092 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3601/5000)) 128 107=328538542113327 := f2092_eq ▸ p2092k107

private def f2093 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (85799007) 781250), (Rat.mk' (6475259961) 40000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2093_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3601/5000)=f2093 := by decide +kernel

private theorem p2093k8 : fixed f2093 32 8=182908219765 :=
  step (rfl : fixed f2093 32 0=0) (by decide +kernel : part f2093 32 0 8=182908219765)

private theorem p2093k16 : fixed f2093 32 16=685154281315 :=
  step p2093k8 (by decide +kernel : part f2093 32 8 8=502246061550)

private theorem p2093k24 : fixed f2093 32 24=995995533791 :=
  step p2093k16 (by decide +kernel : part f2093 32 16 8=310841252476)

private theorem p2093k27 : fixed f2093 32 27=1145907074087 :=
  step p2093k24 (by decide +kernel : part f2093 32 24 3=149911540296)

theorem n2093 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3601/5000)) 32 27=1145907074087 := f2093_eq ▸ p2093k27

private def f2098 : Frame := ⟨(Rat.mk' (521) 625), (Rat.mk' (112802551133266643571) 1000000000000000000), (Rat.mk' (1900087) 12500), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (9741) 12500)⟩

private theorem f2098_eq : frame ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7633/10000)=f2098 := by decide +kernel

private theorem p2098k8 : fixed f2098 64 8=352608682326 :=
  step (rfl : fixed f2098 64 0=0) (by decide +kernel : part f2098 64 0 8=352608682326)

private theorem p2098k16 : fixed f2098 64 16=3591588497907 :=
  step p2098k8 (by decide +kernel : part f2098 64 8 8=3238979815581)

private theorem p2098k24 : fixed f2098 64 24=9890277814803 :=
  step p2098k16 (by decide +kernel : part f2098 64 16 8=6298689316896)

private theorem p2098k32 : fixed f2098 64 32=16759586835505 :=
  step p2098k24 (by decide +kernel : part f2098 64 24 8=6869309020702)

private theorem p2098k40 : fixed f2098 64 40=20255828427633 :=
  step p2098k32 (by decide +kernel : part f2098 64 32 8=3496241592128)

private theorem p2098k48 : fixed f2098 64 48=20732214823645 :=
  step p2098k40 (by decide +kernel : part f2098 64 40 8=476386396012)

private theorem p2098k54 : fixed f2098 64 54=21473305923128 :=
  step p2098k48 (by decide +kernel : part f2098 64 48 6=741091099483)

theorem n2098 : fixed (frame ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7633/10000)) 64 54=21473305923128 := f2098_eq ▸ p2098k54

private def f2099 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (284722763122811) 2441406250000), (Rat.mk' (166635) 1024), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2099_eq : frame ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1873/2500)=f2099 := by decide +kernel

private theorem p2099k8 : fixed f2099 128 8=393641581614 :=
  step (rfl : fixed f2099 128 0=0) (by decide +kernel : part f2099 128 0 8=393641581614)

private theorem p2099k16 : fixed f2099 128 16=5521630056278 :=
  step p2099k8 (by decide +kernel : part f2099 128 8 8=5127988474664)

private theorem p2099k24 : fixed f2099 128 24=22630539087620 :=
  step p2099k16 (by decide +kernel : part f2099 128 16 8=17108909031342)

private theorem p2099k32 : fixed f2099 128 32=54451714502763 :=
  step p2099k24 (by decide +kernel : part f2099 128 24 8=31821175415143)

private theorem p2099k40 : fixed f2099 128 40=97250723561376 :=
  step p2099k32 (by decide +kernel : part f2099 128 32 8=42799009058613)

private theorem p2099k48 : fixed f2099 128 48=144818755870803 :=
  step p2099k40 (by decide +kernel : part f2099 128 40 8=47568032309427)

private theorem p2099k56 : fixed f2099 128 56=192499549299520 :=
  step p2099k48 (by decide +kernel : part f2099 128 48 8=47680793428717)

private theorem p2099k64 : fixed f2099 128 64=238143389570086 :=
  step p2099k56 (by decide +kernel : part f2099 128 56 8=45643840270566)

private theorem p2099k72 : fixed f2099 128 72=273022625147502 :=
  step p2099k64 (by decide +kernel : part f2099 128 64 8=34879235577416)

private theorem p2099k80 : fixed f2099 128 80=283148180585759 :=
  step p2099k72 (by decide +kernel : part f2099 128 72 8=10125555438257)

private theorem p2099k88 : fixed f2099 128 88=285491770883510 :=
  step p2099k80 (by decide +kernel : part f2099 128 80 8=2343590297751)

private theorem p2099k96 : fixed f2099 128 96=288206995315438 :=
  step p2099k88 (by decide +kernel : part f2099 128 88 8=2715224431928)

private theorem p2099k104 : fixed f2099 128 104=294092547202109 :=
  step p2099k96 (by decide +kernel : part f2099 128 96 8=5885551886671)

private theorem p2099k109 : fixed f2099 128 109=297182751929370 :=
  step p2099k104 (by decide +kernel : part f2099 128 104 5=3090204727261)

theorem n2099 : fixed (frame ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1873/2500)) 128 109=297182751929370 := f2099_eq ▸ p2099k109

private def f2100 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (159012330762060783) 1250000000000000), (Rat.mk' (23805) 128), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2533) 3200)⟩

private theorem f2100_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1873/2500)=f2100 := by decide +kernel

private theorem p2100k8 : fixed f2100 64 8=345753736286 :=
  step (rfl : fixed f2100 64 0=0) (by decide +kernel : part f2100 64 0 8=345753736286)

private theorem p2100k16 : fixed f2100 64 16=3335693291991 :=
  step p2100k8 (by decide +kernel : part f2100 64 8 8=2989939555705)

private theorem p2100k24 : fixed f2100 64 24=8633779985292 :=
  step p2100k16 (by decide +kernel : part f2100 64 16 8=5298086693301)

private theorem p2100k32 : fixed f2100 64 32=13909049072892 :=
  step p2100k24 (by decide +kernel : part f2100 64 24 8=5275269087600)

private theorem p2100k40 : fixed f2100 64 40=16211701213879 :=
  step p2100k32 (by decide +kernel : part f2100 64 32 8=2302652140987)

private theorem p2100k48 : fixed f2100 64 48=16439656384676 :=
  step p2100k40 (by decide +kernel : part f2100 64 40 8=227955170797)

private theorem p2100k55 : fixed f2100 64 55=16874805911227 :=
  step p2100k48 (by decide +kernel : part f2100 64 48 7=435149526551)

theorem n2100 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1873/2500)) 64 55=16874805911227 := f2100_eq ▸ p2100k55

private def f2103 : Frame := ⟨(Rat.mk' (521) 625), (Rat.mk' (4258049433305950971) 40000000000000000), (Rat.mk' (1900087) 12500), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (14802309) 15625000)⟩

private theorem f2103_eq : frame ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1483/2000)=f2103 := by decide +kernel

private theorem p2103k8 : fixed f2103 64 8=341861851917 :=
  step (rfl : fixed f2103 64 0=0) (by decide +kernel : part f2103 64 0 8=341861851917)

private theorem p2103k16 : fixed f2103 64 16=3228353354848 :=
  step p2103k8 (by decide +kernel : part f2103 64 8 8=2886491502931)

private theorem p2103k24 : fixed f2103 64 24=8396122221462 :=
  step p2103k16 (by decide +kernel : part f2103 64 16 8=5167768866614)

private theorem p2103k32 : fixed f2103 64 32=14371489874056 :=
  step p2103k24 (by decide +kernel : part f2103 64 24 8=5975367652594)

private theorem p2103k40 : fixed f2103 64 40=18451829821746 :=
  step p2103k32 (by decide +kernel : part f2103 64 32 8=4080339947690)

private theorem p2103k48 : fixed f2103 64 48=19152503097536 :=
  step p2103k40 (by decide +kernel : part f2103 64 40 8=700673275790)

private theorem p2103k54 : fixed f2103 64 54=21013640956895 :=
  step p2103k48 (by decide +kernel : part f2103 64 48 6=1861137859359)

theorem n2103 : fixed (frame ⟨⟨(80469/100000),(521/625)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1483/2000)) 64 54=21013640956895 := f2103_eq ▸ p2103k54

private def f2104 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (67061675735379) 610351562500), (Rat.mk' (166635) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2104_eq : frame ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (909/1250)=f2104 := by decide +kernel

private theorem p2104k8 : fixed f2104 128 8=390342060410 :=
  step (rfl : fixed f2104 128 0=0) (by decide +kernel : part f2104 128 0 8=390342060410)

private theorem p2104k16 : fixed f2104 128 16=5333414477609 :=
  step p2104k8 (by decide +kernel : part f2104 128 8 8=4943072417199)

private theorem p2104k24 : fixed f2104 128 24=21047920495154 :=
  step p2104k16 (by decide +kernel : part f2104 128 16 8=15714506017545)

private theorem p2104k32 : fixed f2104 128 32=48621282177709 :=
  step p2104k24 (by decide +kernel : part f2104 128 24 8=27573361682555)

private theorem p2104k40 : fixed f2104 128 40=83848313146705 :=
  step p2104k32 (by decide +kernel : part f2104 128 32 8=35227030968996)

private theorem p2104k48 : fixed f2104 128 48=122091119733512 :=
  step p2104k40 (by decide +kernel : part f2104 128 40 8=38242806586807)

private theorem p2104k56 : fixed f2104 128 56=161470772930391 :=
  step p2104k48 (by decide +kernel : part f2104 128 48 8=39379653196879)

private theorem p2104k64 : fixed f2104 128 64=203016666545075 :=
  step p2104k56 (by decide +kernel : part f2104 128 56 8=41545893614684)

private theorem p2104k72 : fixed f2104 128 72=242608597803211 :=
  step p2104k64 (by decide +kernel : part f2104 128 64 8=39591931258136)

private theorem p2104k80 : fixed f2104 128 80=256248829548447 :=
  step p2104k72 (by decide +kernel : part f2104 128 72 8=13640231745236)

private theorem p2104k88 : fixed f2104 128 88=259785198410124 :=
  step p2104k80 (by decide +kernel : part f2104 128 80 8=3536368861677)

private theorem p2104k96 : fixed f2104 128 96=263952163303261 :=
  step p2104k88 (by decide +kernel : part f2104 128 88 8=4166964893137)

private theorem p2104k104 : fixed f2104 128 104=273181846453312 :=
  step p2104k96 (by decide +kernel : part f2104 128 96 8=9229683150051)

private theorem p2104k109 : fixed f2104 128 109=288505746959374 :=
  step p2104k104 (by decide +kernel : part f2104 128 104 5=15323900506062)

theorem n2104 : fixed (frame ⟨⟨(521/625),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (909/1250)) 128 109=288505746959374 := f2104_eq ▸ p2104k109

private def f2105 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (37452689930845287) 312500000000000), (Rat.mk' (23805) 128), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3849117) 4000000)⟩

private theorem f2105_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (909/1250)=f2105 := by decide +kernel

private theorem p2105k8 : fixed f2105 64 8=334055559284 :=
  step (rfl : fixed f2105 64 0=0) (by decide +kernel : part f2105 64 0 8=334055559284)

private theorem p2105k16 : fixed f2105 64 16=2966952761346 :=
  step p2105k8 (by decide +kernel : part f2105 64 8 8=2632897202062)

private theorem p2105k24 : fixed f2105 64 24=7229778466041 :=
  step p2105k16 (by decide +kernel : part f2105 64 16 8=4262825704695)

private theorem p2105k32 : fixed f2105 64 32=11780926067872 :=
  step p2105k24 (by decide +kernel : part f2105 64 24 8=4551147601831)

private theorem p2105k40 : fixed f2105 64 40=14555708713818 :=
  step p2105k32 (by decide +kernel : part f2105 64 32 8=2774782645946)

private theorem p2105k48 : fixed f2105 64 48=14909754958873 :=
  step p2105k40 (by decide +kernel : part f2105 64 40 8=354046245055)

private theorem p2105k54 : fixed f2105 64 54=15942137687939 :=
  step p2105k48 (by decide +kernel : part f2105 64 48 6=1032382729066)

theorem n2105 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (909/1250)) 64 54=15942137687939 := f2105_eq ▸ p2105k54

private def f2107 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (1936102728339) 20000000000), (Rat.mk' (42849) 256), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2107_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)=f2107 := by decide +kernel

private theorem p2107k8 : fixed f2107 128 8=388925776496 :=
  step (rfl : fixed f2107 128 0=0) (by decide +kernel : part f2107 128 0 8=388925776496)

private theorem p2107k16 : fixed f2107 128 16=5251059001719 :=
  step p2107k8 (by decide +kernel : part f2107 128 8 8=4862133225223)

private theorem p2107k24 : fixed f2107 128 24=20349021056073 :=
  step p2107k16 (by decide +kernel : part f2107 128 16 8=15097962054354)

private theorem p2107k32 : fixed f2107 128 32=45998868828446 :=
  step p2107k24 (by decide +kernel : part f2107 128 24 8=25649847772373)

private theorem p2107k40 : fixed f2107 128 40=77606805727907 :=
  step p2107k32 (by decide +kernel : part f2107 128 32 8=31607936899461)

private theorem p2107k48 : fixed f2107 128 48=110965830783980 :=
  step p2107k40 (by decide +kernel : part f2107 128 40 8=33359025056073)

private theorem p2107k56 : fixed f2107 128 56=145591383062667 :=
  step p2107k48 (by decide +kernel : part f2107 128 48 8=34625552278687)

private theorem p2107k64 : fixed f2107 128 64=186184357104085 :=
  step p2107k56 (by decide +kernel : part f2107 128 56 8=40592974041418)

private theorem p2107k72 : fixed f2107 128 72=239470065157911 :=
  step p2107k64 (by decide +kernel : part f2107 128 64 8=53285708053826)

private theorem p2107k80 : fixed f2107 128 80=263831736692938 :=
  step p2107k72 (by decide +kernel : part f2107 128 72 8=24361671535027)

private theorem p2107k88 : fixed f2107 128 88=271686847123566 :=
  step p2107k80 (by decide +kernel : part f2107 128 80 8=7855110430628)

private theorem p2107k96 : fixed f2107 128 96=281242601316418 :=
  step p2107k88 (by decide +kernel : part f2107 128 88 8=9555754192852)

private theorem p2107k103 : fixed f2107 128 103=297604129638831 :=
  step p2107k96 (by decide +kernel : part f2107 128 96 7=16361528322413)

theorem n2107 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)) 128 103=297604129638831 := f2107_eq ▸ p2107k103

private def f2108 : Frame := ⟨(Rat.mk' (69) 80), (Rat.mk' (17424924555051) 160000000000), (Rat.mk' (23805) 128), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2108_eq : frame ⟨⟨(80469/100000),(69/80)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)=f2108 := by decide +kernel

private theorem p2108k8 : fixed f2108 64 8=326507367008 :=
  step (rfl : fixed f2108 64 0=0) (by decide +kernel : part f2108 64 0 8=326507367008)

private theorem p2108k16 : fixed f2108 64 16=2712734447533 :=
  step p2108k8 (by decide +kernel : part f2108 64 8 8=2386227080525)

private theorem p2108k24 : fixed f2108 64 24=6139366132498 :=
  step p2108k16 (by decide +kernel : part f2108 64 16 8=3426631684965)

private theorem p2108k32 : fixed f2108 64 32=9748889149799 :=
  step p2108k24 (by decide +kernel : part f2108 64 24 8=3609523017301)

private theorem p2108k40 : fixed f2108 64 40=13287451484449 :=
  step p2108k32 (by decide +kernel : part f2108 64 32 8=3538562334650)

private theorem p2108k48 : fixed f2108 64 48=13969106992448 :=
  step p2108k40 (by decide +kernel : part f2108 64 40 8=681655507999)

private theorem p2108k54 : fixed f2108 64 54=15836196428745 :=
  step p2108k48 (by decide +kernel : part f2108 64 48 6=1867089436297)

theorem n2108 : fixed (frame ⟨⟨(80469/100000),(69/80)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (1383/2000)) 64 54=15836196428745 := f2108_eq ▸ p2108k54

private def f2127 : Frame := ⟨(Rat.mk' (77579) 100000), (Rat.mk' (26315823064581531) 244140625000000), (Rat.mk' (126388526061) 800000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (1683271341) 2500000000)⟩

private theorem f2127_eq : frame ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8039/10000)=f2127 := by decide +kernel

private theorem p2127k8 : fixed f2127 64 8=354391640947 :=
  step (rfl : fixed f2127 64 0=0) (by decide +kernel : part f2127 64 0 8=354391640947)

private theorem p2127k16 : fixed f2127 64 16=3626137502465 :=
  step p2127k8 (by decide +kernel : part f2127 64 8 8=3271745861518)

private theorem p2127k24 : fixed f2127 64 24=9870130994338 :=
  step p2127k16 (by decide +kernel : part f2127 64 16 8=6243993491873)

private theorem p2127k32 : fixed f2127 64 32=15935405356199 :=
  step p2127k24 (by decide +kernel : part f2127 64 24 8=6065274361861)

private theorem p2127k40 : fixed f2127 64 40=19209356447395 :=
  step p2127k32 (by decide +kernel : part f2127 64 32 8=3273951091196)

private theorem p2127k48 : fixed f2127 64 48=19713790858625 :=
  step p2127k40 (by decide +kernel : part f2127 64 40 8=504434411230)

private theorem p2127k54 : fixed f2127 64 54=20082039348360 :=
  step p2127k48 (by decide +kernel : part f2127 64 48 6=368248489735)

theorem n2127 : fixed (frame ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8039/10000)) 64 54=20082039348360 := f2127_eq ▸ p2127k54

private def f2128 : Frame := ⟨(Rat.mk' (77579) 100000), (Rat.mk' (25536042139708971) 244140625000000), (Rat.mk' (126388526061) 800000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3018843) 4000000)⟩

private theorem f2128_eq : frame ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7919/10000)=f2128 := by decide +kernel

private theorem p2128k8 : fixed f2128 64 8=349073376441 :=
  step (rfl : fixed f2128 64 0=0) (by decide +kernel : part f2128 64 0 8=349073376441)

private theorem p2128k16 : fixed f2128 64 16=3441974416445 :=
  step p2128k8 (by decide +kernel : part f2128 64 8 8=3092901040004)

private theorem p2128k24 : fixed f2128 64 24=9110857110004 :=
  step p2128k16 (by decide +kernel : part f2128 64 16 8=5668882693559)

private theorem p2128k32 : fixed f2128 64 32=14769595281532 :=
  step p2128k24 (by decide +kernel : part f2128 64 24 8=5658738171528)

private theorem p2128k40 : fixed f2128 64 40=18291782376530 :=
  step p2128k32 (by decide +kernel : part f2128 64 32 8=3522187094998)

private theorem p2128k48 : fixed f2128 64 48=18907733578503 :=
  step p2128k40 (by decide +kernel : part f2128 64 40 8=615951201973)

private theorem p2128k54 : fixed f2128 64 54=19615731246651 :=
  step p2128k48 (by decide +kernel : part f2128 64 48 6=707997668148)

theorem n2128 : fixed (frame ⟨⟨(2334/3125),(77579/100000)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7919/10000)) 64 54=19615731246651 := f2128_eq ▸ p2128k54

private def f2129 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (1799531871059) 16000000000), (Rat.mk' (135980459181) 800000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3067973) 4000000)⟩

private theorem f2129_eq : frame ⟨⟨(77579/100000),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (486/625)=f2129 := by decide +kernel

private theorem p2129k8 : fixed f2129 128 8=394156921468 :=
  step (rfl : fixed f2129 128 0=0) (by decide +kernel : part f2129 128 0 8=394156921468)

private theorem p2129k16 : fixed f2129 128 16=5551742176919 :=
  step p2129k8 (by decide +kernel : part f2129 128 8 8=5157585255451)

private theorem p2129k24 : fixed f2129 128 24=22885368430387 :=
  step p2129k16 (by decide +kernel : part f2129 128 16 8=17333626253468)

private theorem p2129k32 : fixed f2129 128 32=55381290234230 :=
  step p2129k24 (by decide +kernel : part f2129 128 24 8=32495921803843)

private theorem p2129k40 : fixed f2129 128 40=99305577629882 :=
  step p2129k32 (by decide +kernel : part f2129 128 32 8=43924287395652)

private theorem p2129k48 : fixed f2129 128 48=148011233094154 :=
  step p2129k40 (by decide +kernel : part f2129 128 40 8=48705655464272)

private theorem p2129k56 : fixed f2129 128 56=196172535484332 :=
  step p2129k48 (by decide +kernel : part f2129 128 48 8=48161302390178)

private theorem p2129k64 : fixed f2129 128 64=241037788428602 :=
  step p2129k56 (by decide +kernel : part f2129 128 56 8=44865252944270)

private theorem p2129k72 : fixed f2129 128 72=276367323094683 :=
  step p2129k64 (by decide +kernel : part f2129 128 64 8=35329534666081)

private theorem p2129k80 : fixed f2129 128 80=287295841779498 :=
  step p2129k72 (by decide +kernel : part f2129 128 72 8=10928518684815)

private theorem p2129k88 : fixed f2129 128 88=289728412821444 :=
  step p2129k80 (by decide +kernel : part f2129 128 80 8=2432571041946)

private theorem p2129k96 : fixed f2129 128 96=292391057655705 :=
  step p2129k88 (by decide +kernel : part f2129 128 88 8=2662644834261)

private theorem p2129k104 : fixed f2129 128 104=297575089285504 :=
  step p2129k96 (by decide +kernel : part f2129 128 96 8=5184031629799)

private theorem p2129k108 : fixed f2129 128 108=299381318962894 :=
  step p2129k104 (by decide +kernel : part f2129 128 104 4=1806229677390)

theorem n2129 : fixed (frame ⟨⟨(77579/100000),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (486/625)) 128 108=299381318962894 := f2129_eq ▸ p2129k108

private def f2130 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (407204811) 3906250), (Rat.mk' (135980459181) 800000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4662055677) 5000000000)⟩

private theorem f2130_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7559/10000)=f2130 := by decide +kernel

private theorem p2130k8 : fixed f2130 128 8=391279349767 :=
  step (rfl : fixed f2130 128 0=0) (by decide +kernel : part f2130 128 0 8=391279349767)

private theorem p2130k16 : fixed f2130 128 16=5386646900646 :=
  step p2130k8 (by decide +kernel : part f2130 128 8 8=4995367550879)

private theorem p2130k24 : fixed f2130 128 24=21487789668086 :=
  step p2130k16 (by decide +kernel : part f2130 128 16 8=16101142767440)

private theorem p2130k32 : fixed f2130 128 32=50205412347361 :=
  step p2130k24 (by decide +kernel : part f2130 128 24 8=28717622679275)

private theorem p2130k40 : fixed f2130 128 40=87402842481394 :=
  step p2130k32 (by decide +kernel : part f2130 128 32 8=37197430134033)

private theorem p2130k48 : fixed f2130 128 48=127986849868552 :=
  step p2130k40 (by decide +kernel : part f2130 128 40 8=40584007387158)

private theorem p2130k56 : fixed f2130 128 56=169383993265274 :=
  step p2130k48 (by decide +kernel : part f2130 128 48 8=41397143396722)

private theorem p2130k64 : fixed f2130 128 64=211891929278119 :=
  step p2130k56 (by decide +kernel : part f2130 128 56 8=42507936012845)

private theorem p2130k72 : fixed f2130 128 72=253358834786138 :=
  step p2130k64 (by decide +kernel : part f2130 128 64 8=41466905508019)

private theorem p2130k80 : fixed f2130 128 80=269169847333972 :=
  step p2130k72 (by decide +kernel : part f2130 128 72 8=15811012547834)

private theorem p2130k88 : fixed f2130 128 88=273235446936887 :=
  step p2130k80 (by decide +kernel : part f2130 128 80 8=4065599602915)

private theorem p2130k96 : fixed f2130 128 96=277799437918442 :=
  step p2130k88 (by decide +kernel : part f2130 128 88 8=4563990981555)

private theorem p2130k104 : fixed f2130 128 104=287612703168933 :=
  step p2130k96 (by decide +kernel : part f2130 128 96 8=9813265250491)

private theorem p2130k108 : fixed f2130 128 108=298618449982282 :=
  step p2130k104 (by decide +kernel : part f2130 128 104 4=11005746813349)

theorem n2130 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7559/10000)) 128 108=298618449982282 := f2130_eq ▸ p2130k108

private def f2132 : Frame := ⟨(Rat.mk' (80469) 100000), (Rat.mk' (9533223) 78125), (Rat.mk' (19425779883) 100000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3067973) 4000000)⟩

private theorem f2132_eq : frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (486/625)=f2132 := by decide +kernel

private theorem p2132k8 : fixed f2132 128 8=392796651091 :=
  step (rfl : fixed f2132 128 0=0) (by decide +kernel : part f2132 128 0 8=392796651091)

private theorem p2132k16 : fixed f2132 128 16=5470894885835 :=
  step p2132k8 (by decide +kernel : part f2132 128 8 8=5078098234744)

private theorem p2132k24 : fixed f2132 128 24=22158529599699 :=
  step p2132k16 (by decide +kernel : part f2132 128 16 8=16687634713864)

private theorem p2132k32 : fixed f2132 128 32=52454876527029 :=
  step p2132k24 (by decide +kernel : part f2132 128 24 8=30296346927330)

private theorem p2132k40 : fixed f2132 128 40=91809787487363 :=
  step p2132k32 (by decide +kernel : part f2132 128 32 8=39354910960334)

private theorem p2132k48 : fixed f2132 128 48=133539562105721 :=
  step p2132k40 (by decide +kernel : part f2132 128 40 8=41729774618358)

private theorem p2132k56 : fixed f2132 128 56=172913549318961 :=
  step p2132k48 (by decide +kernel : part f2132 128 48 8=39373987213240)

private theorem p2132k64 : fixed f2132 128 64=207916773194868 :=
  step p2132k56 (by decide +kernel : part f2132 128 56 8=35003223875907)

private theorem p2132k72 : fixed f2132 128 72=234039161107690 :=
  step p2132k64 (by decide +kernel : part f2132 128 64 8=26122387912822)

private theorem p2132k80 : fixed f2132 128 80=241169912250971 :=
  step p2132k72 (by decide +kernel : part f2132 128 72 8=7130751143281)

private theorem p2132k88 : fixed f2132 128 88=242511094089456 :=
  step p2132k80 (by decide +kernel : part f2132 128 80 8=1341181838485)

private theorem p2132k96 : fixed f2132 128 96=243935561584921 :=
  step p2132k88 (by decide +kernel : part f2132 128 88 8=1424467495465)

private theorem p2132k104 : fixed f2132 128 104=246775761032816 :=
  step p2132k96 (by decide +kernel : part f2132 128 96 8=2840199447895)

private theorem p2132k108 : fixed f2132 128 108=247713779422094 :=
  step p2132k104 (by decide +kernel : part f2132 128 104 4=938018389278)

theorem n2132 : fixed (frame ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (486/625)) 128 108=247713779422094 := f2132_eq ▸ p2132k108

end Borcea.HighDrift.Light.Remaining299
