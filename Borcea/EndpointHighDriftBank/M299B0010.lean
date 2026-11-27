import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f150 : Frame := frame ((⟨⟨⟨(19/50),(39461/100000)⟩,⟨(95313/100000),(31/32)⟩,⟨(2/5),(9/20)⟩,⟨299,325⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p150k8 : fixed f150 64 8=357462227543 :=
  step (rfl : fixed f150 64 0=0) (by decide +kernel : part f150 64 0 8=357462227543)

private theorem p150k16 : fixed f150 64 16=3765251071810 :=
  step p150k8 (by decide +kernel : part f150 64 8 8=3407788844267)

private theorem p150k24 : fixed f150 64 24=10672109795616 :=
  step p150k16 (by decide +kernel : part f150 64 16 8=6906858723806)

private theorem p150k32 : fixed f150 64 32=18442739616669 :=
  step p150k24 (by decide +kernel : part f150 64 24 8=7770629821053)

private theorem p150k40 : fixed f150 64 40=27199993285034 :=
  step p150k32 (by decide +kernel : part f150 64 32 8=8757253668365)

private theorem p150k48 : fixed f150 64 48=39904439257998 :=
  step p150k40 (by decide +kernel : part f150 64 40 8=12704445972964)

private theorem p150k50 : fixed f150 64 50=44640663842386 :=
  step p150k48 (by decide +kernel : part f150 64 48 2=4736224584388)

theorem n150 : priced ⟨⟨⟨(19/50),(39461/100000)⟩,⟨(95313/100000),(31/32)⟩,⟨(2/5),(9/20)⟩,⟨299,325⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,64,50,0,(467/500),(519/2500),0,1⟩ :=
  of_fixed p150k50 (by decide +kernel)

private def f151 : Frame := frame ((⟨⟨⟨(39461/100000),(20461/50000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p151k8 : fixed f151 128 8=396446762450 :=
  step (rfl : fixed f151 128 0=0) (by decide +kernel : part f151 128 0 8=396446762450)

private theorem p151k16 : fixed f151 128 16=5693169298212 :=
  step p151k8 (by decide +kernel : part f151 128 8 8=5296722535762)

private theorem p151k24 : fixed f151 128 24=24209748733824 :=
  step p151k16 (by decide +kernel : part f151 128 16 8=18516579435612)

private theorem p151k32 : fixed f151 128 32=60983342063681 :=
  step p151k24 (by decide +kernel : part f151 128 24 8=36773593329857)

private theorem p151k40 : fixed f151 128 40=114502953906897 :=
  step p151k32 (by decide +kernel : part f151 128 32 8=53519611843216)

private theorem p151k48 : fixed f151 128 48=179390757832420 :=
  step p151k40 (by decide +kernel : part f151 128 40 8=64887803925523)

private theorem p151k56 : fixed f151 128 56=251043172830114 :=
  step p151k48 (by decide +kernel : part f151 128 48 8=71652414997694)

private theorem p151k64 : fixed f151 128 64=328883682493885 :=
  step p151k56 (by decide +kernel : part f151 128 56 8=77840509663771)

private theorem p151k72 : fixed f151 128 72=418609751041059 :=
  step p151k64 (by decide +kernel : part f151 128 64 8=89726068547174)

private theorem p151k80 : fixed f151 128 80=534485933005538 :=
  step p151k72 (by decide +kernel : part f151 128 72 8=115876181964479)

private theorem p151k88 : fixed f151 128 88=614629989501997 :=
  step p151k80 (by decide +kernel : part f151 128 80 8=80144056496459)

private theorem p151k96 : fixed f151 128 96=689946697136397 :=
  step p151k88 (by decide +kernel : part f151 128 88 8=75316707634400)

private theorem p151k104 : fixed f151 128 104=813939830124945 :=
  step p151k96 (by decide +kernel : part f151 128 96 8=123993132988548)

theorem n151 : priced ⟨⟨⟨(39461/100000),(20461/50000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,104,0,(467/500),(1079/5000),0,1⟩ :=
  of_fixed p151k104 (by decide +kernel)

private def f153 : Frame := frame ((⟨⟨⟨(19/50),(39461/100000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p153k8 : fixed f153 64 8=360025614658 :=
  step (rfl : fixed f153 64 0=0) (by decide +kernel : part f153 64 0 8=360025614658)

private theorem p153k16 : fixed f153 64 16=3886511591388 :=
  step p153k8 (by decide +kernel : part f153 64 8 8=3526485976730)

private theorem p153k24 : fixed f153 64 24=11493466008695 :=
  step p153k16 (by decide +kernel : part f153 64 16 8=7606954417307)

private theorem p153k32 : fixed f153 64 32=21162917565516 :=
  step p153k24 (by decide +kernel : part f153 64 24 8=9669451556821)

private theorem p153k40 : fixed f153 64 40=34554416142358 :=
  step p153k32 (by decide +kernel : part f153 64 32 8=13391498576842)

private theorem p153k48 : fixed f153 64 48=44950393514638 :=
  step p153k40 (by decide +kernel : part f153 64 40 8=10395977372280)

private theorem p153k52 : fixed f153 64 52=53412191244649 :=
  step p153k48 (by decide +kernel : part f153 64 48 4=8461797730011)

theorem n153 : priced ⟨⟨⟨(19/50),(39461/100000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,64,52,0,(467/500),(2081/10000),0,1⟩ :=
  of_fixed p153k52 (by decide +kernel)

private def f154 : Frame := frame ((⟨⟨⟨(39461/100000),(20461/50000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p154k8 : fixed f154 64 8=356371101322 :=
  step (rfl : fixed f154 64 0=0) (by decide +kernel : part f154 64 0 8=356371101322)

private theorem p154k16 : fixed f154 64 16=3734143604081 :=
  step p154k8 (by decide +kernel : part f154 64 8 8=3377772502759)

private theorem p154k24 : fixed f154 64 24=10633372477690 :=
  step p154k16 (by decide +kernel : part f154 64 16 8=6899228873609)

private theorem p154k32 : fixed f154 64 32=18885524711992 :=
  step p154k24 (by decide +kernel : part f154 64 24 8=8252152234302)

private theorem p154k40 : fixed f154 64 40=29928321832605 :=
  step p154k32 (by decide +kernel : part f154 64 32 8=11042797120613)

private theorem p154k48 : fixed f154 64 48=38188212272812 :=
  step p154k40 (by decide +kernel : part f154 64 40 8=8259890440207)

private theorem p154k51 : fixed f154 64 51=42830189767328 :=
  step p154k48 (by decide +kernel : part f154 64 48 3=4641977494516)

theorem n154 : priced ⟨⟨⟨(39461/100000),(20461/50000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,64,51,0,(467/500),(541/2500),0,1⟩ :=
  of_fixed p154k51 (by decide +kernel)

private def f155 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p155k8 : fixed f155 128 8=395539253623 :=
  step (rfl : fixed f155 128 0=0) (by decide +kernel : part f155 128 0 8=395539253623)

private theorem p155k16 : fixed f155 128 16=5638012553620 :=
  step p155k8 (by decide +kernel : part f155 128 8 8=5242473299997)

private theorem p155k24 : fixed f155 128 24=23694788382951 :=
  step p155k16 (by decide +kernel : part f155 128 16 8=18056775829331)

private theorem p155k32 : fixed f155 128 32=58806529936065 :=
  step p155k24 (by decide +kernel : part f155 128 24 8=35111741553114)

private theorem p155k40 : fixed f155 128 40=108603588243603 :=
  step p155k32 (by decide +kernel : part f155 128 32 8=49797058307538)

private theorem p155k48 : fixed f155 128 48=167281725102729 :=
  step p155k40 (by decide +kernel : part f155 128 40 8=58678136859126)

private theorem p155k56 : fixed f155 128 56=230258808579954 :=
  step p155k48 (by decide +kernel : part f155 128 48 8=62977083477225)

private theorem p155k64 : fixed f155 128 64=296976744663935 :=
  step p155k56 (by decide +kernel : part f155 128 56 8=66717936083981)

private theorem p155k72 : fixed f155 128 72=372520868546654 :=
  step p155k64 (by decide +kernel : part f155 128 64 8=75544123882719)

private theorem p155k80 : fixed f155 128 80=469352857327154 :=
  step p155k72 (by decide +kernel : part f155 128 72 8=96831988780500)

private theorem p155k88 : fixed f155 128 88=533408639960032 :=
  step p155k80 (by decide +kernel : part f155 128 80 8=64055782632878)

private theorem p155k96 : fixed f155 128 96=591898004887064 :=
  step p155k88 (by decide +kernel : part f155 128 88 8=58489364927032)

private theorem p155k103 : fixed f155 128 103=673277446189932 :=
  step p155k96 (by decide +kernel : part f155 128 96 7=81379441302868)

theorem n155 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,128,103,0,(467/500),(1043/5000),0,1⟩ :=
  of_fixed p155k103 (by decide +kernel)

private def f158 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p158k8 : fixed f158 64 8=357861928113 :=
  step (rfl : fixed f158 64 0=0) (by decide +kernel : part f158 64 0 8=357861928113)

private theorem p158k16 : fixed f158 64 16=3795149244294 :=
  step p158k8 (by decide +kernel : part f158 64 8 8=3437287316181)

private theorem p158k24 : fixed f158 64 24=10975093449560 :=
  step p158k16 (by decide +kernel : part f158 64 16 8=7179944205266)

private theorem p158k32 : fixed f158 64 32=19791267788464 :=
  step p158k24 (by decide +kernel : part f158 64 24 8=8816174338904)

private theorem p158k40 : fixed f158 64 40=31868469592078 :=
  step p158k32 (by decide +kernel : part f158 64 32 8=12077201803614)

private theorem p158k48 : fixed f158 64 48=41728020479564 :=
  step p158k40 (by decide +kernel : part f158 64 40 8=9859550887486)

private theorem p158k49 : fixed f158 64 49=43343509739699 :=
  step p158k48 (by decide +kernel : part f158 64 48 1=1615489260135)

theorem n158 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,64,49,0,(927/1000),(227/1000),0,1⟩ :=
  of_fixed p158k49 (by decide +kernel)

private def f161 : Frame := frame ((⟨⟨⟨(20461/50000),(42383/100000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p161k8 : fixed f161 128 8=395455460906 :=
  step (rfl : fixed f161 128 0=0) (by decide +kernel : part f161 128 0 8=395455460906)

private theorem p161k16 : fixed f161 128 16=5632644989713 :=
  step p161k8 (by decide +kernel : part f161 128 8 8=5237189528807)

private theorem p161k24 : fixed f161 128 24=23645026694424 :=
  step p161k16 (by decide +kernel : part f161 128 16 8=18012381704711)

private theorem p161k32 : fixed f161 128 32=58598689632093 :=
  step p161k24 (by decide +kernel : part f161 128 24 8=34953662937669)

private theorem p161k40 : fixed f161 128 40=108049482252744 :=
  step p161k32 (by decide +kernel : part f161 128 32 8=49450792620651)

private theorem p161k48 : fixed f161 128 48=166166946910651 :=
  step p161k40 (by decide +kernel : part f161 128 40 8=58117464657907)

private theorem p161k56 : fixed f161 128 56=228388611553707 :=
  step p161k48 (by decide +kernel : part f161 128 48 8=62221664643056)

private theorem p161k64 : fixed f161 128 64=294180653886960 :=
  step p161k56 (by decide +kernel : part f161 128 56 8=65792042333253)

private theorem p161k72 : fixed f161 128 72=368611747586435 :=
  step p161k64 (by decide +kernel : part f161 128 64 8=74431093699475)

private theorem p161k80 : fixed f161 128 80=464431604813004 :=
  step p161k72 (by decide +kernel : part f161 128 72 8=95819857226569)

private theorem p161k88 : fixed f161 128 88=528783400519291 :=
  step p161k80 (by decide +kernel : part f161 128 80 8=64351795706287)

private theorem p161k96 : fixed f161 128 96=588585334182333 :=
  step p161k88 (by decide +kernel : part f161 128 88 8=59801933663042)

private theorem p161k103 : fixed f161 128 103=671930172875939 :=
  step p161k96 (by decide +kernel : part f161 128 96 7=83344838693606)

theorem n161 : priced ⟨⟨⟨(20461/50000),(42383/100000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,128,103,0,(467/500),(2241/10000),0,1⟩ :=
  of_fixed p161k103 (by decide +kernel)

end Borcea.HighDrift.Light.L299
