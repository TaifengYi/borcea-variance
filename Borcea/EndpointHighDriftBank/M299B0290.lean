import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3756 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3756k8 : fixed f3756 128 8=388144433463 :=
  step (rfl : fixed f3756 128 0=0) (by decide +kernel : part f3756 128 0 8=388144433463)

private theorem p3756k16 : fixed f3756 128 16=5203803849705 :=
  step p3756k8 (by decide +kernel : part f3756 128 8 8=4815659416242)

private theorem p3756k24 : fixed f3756 128 24=19879805928042 :=
  step p3756k16 (by decide +kernel : part f3756 128 16 8=14676002078337)

private theorem p3756k32 : fixed f3756 128 32=43861960942722 :=
  step p3756k24 (by decide +kernel : part f3756 128 24 8=23982155014680)

private theorem p3756k40 : fixed f3756 128 40=71351119170178 :=
  step p3756k32 (by decide +kernel : part f3756 128 32 8=27489158227456)

private theorem p3756k48 : fixed f3756 128 48=96974330102897 :=
  step p3756k40 (by decide +kernel : part f3756 128 40 8=25623210932719)

private theorem p3756k56 : fixed f3756 128 56=118752298200931 :=
  step p3756k48 (by decide +kernel : part f3756 128 48 8=21777968098034)

private theorem p3756k64 : fixed f3756 128 64=137561127539550 :=
  step p3756k56 (by decide +kernel : part f3756 128 56 8=18808829338619)

private theorem p3756k72 : fixed f3756 128 72=156048991816619 :=
  step p3756k64 (by decide +kernel : part f3756 128 64 8=18487864277069)

private theorem p3756k80 : fixed f3756 128 80=179157098860699 :=
  step p3756k72 (by decide +kernel : part f3756 128 72 8=23108107044080)

private theorem p3756k88 : fixed f3756 128 88=192797287237571 :=
  step p3756k80 (by decide +kernel : part f3756 128 80 8=13640188376872)

private theorem p3756k96 : fixed f3756 128 96=204883819738876 :=
  step p3756k88 (by decide +kernel : part f3756 128 88 8=12086532501305)

private theorem p3756k104 : fixed f3756 128 104=227454583970886 :=
  step p3756k96 (by decide +kernel : part f3756 128 96 8=22570764232010)

private theorem p3756k112 : fixed f3756 128 112=297411085841142 :=
  step p3756k104 (by decide +kernel : part f3756 128 104 8=69956501870256)

private theorem p3756k116 : fixed f3756 128 116=406078518039919 :=
  step p3756k112 (by decide +kernel : part f3756 128 112 4=108667432198777)

theorem n3756 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,116,0,(949/1000),(533/2000),(17/50),(21/50)⟩ :=
  of_fixed p3756k116 (by decide +kernel)

private def f3757 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3757k8 : fixed f3757 64 8=323801084154 :=
  step (rfl : fixed f3757 64 0=0) (by decide +kernel : part f3757 64 0 8=323801084154)

private theorem p3757k16 : fixed f3757 64 16=2589828401577 :=
  step p3757k8 (by decide +kernel : part f3757 64 8 8=2266027317423)

private theorem p3757k24 : fixed f3757 64 24=5373933797217 :=
  step p3757k16 (by decide +kernel : part f3757 64 16 8=2784105395640)

private theorem p3757k32 : fixed f3757 64 32=7240602909142 :=
  step p3757k24 (by decide +kernel : part f3757 64 24 8=1866669111925)

private theorem p3757k40 : fixed f3757 64 40=9040317098447 :=
  step p3757k32 (by decide +kernel : part f3757 64 32 8=1799714189305)

private theorem p3757k48 : fixed f3757 64 48=10221141980052 :=
  step p3757k40 (by decide +kernel : part f3757 64 40 8=1180824881605)

private theorem p3757k56 : fixed f3757 64 56=15070150469931 :=
  step p3757k48 (by decide +kernel : part f3757 64 48 8=4849008489879)

private theorem p3757k58 : fixed f3757 64 58=21345870435971 :=
  step p3757k56 (by decide +kernel : part f3757 64 56 2=6275719966040)

theorem n3757 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.radial,64,58,0,(949/1000),(1413/5000),0,1⟩ :=
  of_fixed p3757k58 (by decide +kernel)

private def f3758 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3758k8 : fixed f3758 64 8=320426645846 :=
  step (rfl : fixed f3758 64 0=0) (by decide +kernel : part f3758 64 0 8=320426645846)

private theorem p3758k16 : fixed f3758 64 16=2491221261356 :=
  step p3758k8 (by decide +kernel : part f3758 64 8 8=2170794615510)

private theorem p3758k24 : fixed f3758 64 24=5015246293058 :=
  step p3758k16 (by decide +kernel : part f3758 64 16 8=2524025031702)

private theorem p3758k32 : fixed f3758 64 32=6601458593635 :=
  step p3758k24 (by decide +kernel : part f3758 64 24 8=1586212300577)

private theorem p3758k40 : fixed f3758 64 40=8069035108012 :=
  step p3758k32 (by decide +kernel : part f3758 64 32 8=1467576514377)

private theorem p3758k48 : fixed f3758 64 48=8987190315089 :=
  step p3758k40 (by decide +kernel : part f3758 64 40 8=918155207077)

private theorem p3758k56 : fixed f3758 64 56=12896904461877 :=
  step p3758k48 (by decide +kernel : part f3758 64 48 8=3909714146788)

private theorem p3758k58 : fixed f3758 64 58=18220128377122 :=
  step p3758k56 (by decide +kernel : part f3758 64 56 2=5323223915245)

theorem n3758 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.radial,64,58,0,(949/1000),(107/400),0,1⟩ :=
  of_fixed p3758k58 (by decide +kernel)

private def f3760 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3760k8 : fixed f3760 128 8=382084787075 :=
  step (rfl : fixed f3760 128 0=0) (by decide +kernel : part f3760 128 0 8=382084787075)

private theorem p3760k16 : fixed f3760 128 16=4866533369378 :=
  step p3760k8 (by decide +kernel : part f3760 128 8 8=4484448582303)

private theorem p3760k24 : fixed f3760 128 24=17152238810169 :=
  step p3760k16 (by decide +kernel : part f3760 128 16 8=12285705440791)

private theorem p3760k32 : fixed f3760 128 32=34242370262846 :=
  step p3760k24 (by decide +kernel : part f3760 128 24 8=17090131452677)

private theorem p3760k40 : fixed f3760 128 40=50017988713402 :=
  step p3760k32 (by decide +kernel : part f3760 128 32 8=15775618450556)

private theorem p3760k48 : fixed f3760 128 48=61211117627295 :=
  step p3760k40 (by decide +kernel : part f3760 128 40 8=11193128913893)

private theorem p3760k56 : fixed f3760 128 56=68048632050672 :=
  step p3760k48 (by decide +kernel : part f3760 128 48 8=6837514423377)

private theorem p3760k64 : fixed f3760 128 64=72050732203295 :=
  step p3760k56 (by decide +kernel : part f3760 128 56 8=4002100152623)

private theorem p3760k72 : fixed f3760 128 72=74560109183051 :=
  step p3760k64 (by decide +kernel : part f3760 128 64 8=2509376979756)

private theorem p3760k80 : fixed f3760 128 80=76463973606377 :=
  step p3760k72 (by decide +kernel : part f3760 128 72 8=1903864423326)

private theorem p3760k88 : fixed f3760 128 88=78466192601909 :=
  step p3760k80 (by decide +kernel : part f3760 128 80 8=2002218995532)

private theorem p3760k96 : fixed f3760 128 96=81867330910392 :=
  step p3760k88 (by decide +kernel : part f3760 128 88 8=3401138308483)

private theorem p3760k104 : fixed f3760 128 104=92953764576143 :=
  step p3760k96 (by decide +kernel : part f3760 128 96 8=11086433665751)

private theorem p3760k112 : fixed f3760 128 112=164571569557926 :=
  step p3760k104 (by decide +kernel : part f3760 128 104 8=71617804981783)

private theorem p3760k116 : fixed f3760 128 116=285786123064501 :=
  step p3760k112 (by decide +kernel : part f3760 128 112 4=121214553506575)

theorem n3760 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,128,116,0,1,(2417/10000),(3/10),(207/500)⟩ :=
  of_fixed p3760k116 (by decide +kernel)

private def f3761 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3761k8 : fixed f3761 32 8=138826687916 :=
  step (rfl : fixed f3761 32 0=0) (by decide +kernel : part f3761 32 0 8=138826687916)

private theorem p3761k16 : fixed f3761 32 16=268061068960 :=
  step p3761k8 (by decide +kernel : part f3761 32 8 8=129234381044)

private theorem p3761k24 : fixed f3761 32 24=283824236587 :=
  step p3761k16 (by decide +kernel : part f3761 32 16 8=15763167627)

private theorem p3761k29 : fixed f3761 32 29=459165538808 :=
  step p3761k24 (by decide +kernel : part f3761 32 24 5=175341302221)

theorem n3761 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(49219/50000),1⟩,⟨(1/2),(11/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.split,32,29,0,1,(2169/10000),(27/100),(413/1000)⟩ :=
  of_fixed p3761k29 (by decide +kernel)

private def f3765 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3765k8 : fixed f3765 128 8=388144433463 :=
  step (rfl : fixed f3765 128 0=0) (by decide +kernel : part f3765 128 0 8=388144433463)

private theorem p3765k16 : fixed f3765 128 16=5203803849705 :=
  step p3765k8 (by decide +kernel : part f3765 128 8 8=4815659416242)

private theorem p3765k24 : fixed f3765 128 24=19879805928042 :=
  step p3765k16 (by decide +kernel : part f3765 128 16 8=14676002078337)

private theorem p3765k32 : fixed f3765 128 32=43861960942722 :=
  step p3765k24 (by decide +kernel : part f3765 128 24 8=23982155014680)

private theorem p3765k40 : fixed f3765 128 40=71351119170178 :=
  step p3765k32 (by decide +kernel : part f3765 128 32 8=27489158227456)

private theorem p3765k48 : fixed f3765 128 48=96974330102897 :=
  step p3765k40 (by decide +kernel : part f3765 128 40 8=25623210932719)

private theorem p3765k56 : fixed f3765 128 56=118752298200931 :=
  step p3765k48 (by decide +kernel : part f3765 128 48 8=21777968098034)

private theorem p3765k64 : fixed f3765 128 64=137561127539550 :=
  step p3765k56 (by decide +kernel : part f3765 128 56 8=18808829338619)

private theorem p3765k72 : fixed f3765 128 72=156048991816619 :=
  step p3765k64 (by decide +kernel : part f3765 128 64 8=18487864277069)

private theorem p3765k80 : fixed f3765 128 80=179157098860699 :=
  step p3765k72 (by decide +kernel : part f3765 128 72 8=23108107044080)

private theorem p3765k88 : fixed f3765 128 88=192797287237571 :=
  step p3765k80 (by decide +kernel : part f3765 128 80 8=13640188376872)

private theorem p3765k96 : fixed f3765 128 96=204883819738876 :=
  step p3765k88 (by decide +kernel : part f3765 128 88 8=12086532501305)

private theorem p3765k104 : fixed f3765 128 104=227454583970886 :=
  step p3765k96 (by decide +kernel : part f3765 128 96 8=22570764232010)

private theorem p3765k112 : fixed f3765 128 112=297411085841142 :=
  step p3765k104 (by decide +kernel : part f3765 128 104 8=69956501870256)

private theorem p3765k116 : fixed f3765 128 116=406078518039919 :=
  step p3765k112 (by decide +kernel : part f3765 128 112 4=108667432198777)

theorem n3765 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,2,4⟩ ⟨.split,128,116,0,1,(1051/5000),(27/100),(203/500)⟩ :=
  of_fixed p3765k116 (by decide +kernel)

end Borcea.HighDrift.Light.L299
