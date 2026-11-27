import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f162 : Frame := frame ((⟨⟨⟨(42383/100000),(10961/25000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p162k8 : fixed f162 64 8=353393296081 :=
  step (rfl : fixed f162 64 0=0) (by decide +kernel : part f162 64 0 8=353393296081)

private theorem p162k16 : fixed f162 64 16=3613583985249 :=
  step p162k8 (by decide +kernel : part f162 64 8 8=3260190689168)

private theorem p162k24 : fixed f162 64 24=9981049475658 :=
  step p162k16 (by decide +kernel : part f162 64 16 8=6367465490409)

private theorem p162k32 : fixed f162 64 32=17229136645462 :=
  step p162k24 (by decide +kernel : part f162 64 24 8=7248087169804)

private theorem p162k40 : fixed f162 64 40=26703894818222 :=
  step p162k32 (by decide +kernel : part f162 64 32 8=9474758172760)

private theorem p162k48 : fixed f162 64 48=33863981733106 :=
  step p162k40 (by decide +kernel : part f162 64 40 8=7160086914884)

private theorem p162k52 : fixed f162 64 52=39891180616529 :=
  step p162k48 (by decide +kernel : part f162 64 48 4=6027198883423)

theorem n162 : priced ⟨⟨⟨(42383/100000),(10961/25000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,64,52,0,(467/500),(2323/10000),0,1⟩ :=
  of_fixed p162k52 (by decide +kernel)

private def f163 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p163k8 : fixed f163 64 8=352683438667 :=
  step (rfl : fixed f163 64 0=0) (by decide +kernel : part f163 64 0 8=352683438667)

private theorem p163k16 : fixed f163 64 16=3585426052898 :=
  step p163k8 (by decide +kernel : part f163 64 8 8=3232742614231)

private theorem p163k24 : fixed f163 64 24=9831805861417 :=
  step p163k16 (by decide +kernel : part f163 64 16 8=6246379808519)

private theorem p163k32 : fixed f163 64 32=16856187524164 :=
  step p163k24 (by decide +kernel : part f163 64 24 8=7024381662747)

private theorem p163k40 : fixed f163 64 40=25969558478781 :=
  step p163k32 (by decide +kernel : part f163 64 32 8=9113370954617)

private theorem p163k48 : fixed f163 64 48=32772118899226 :=
  step p163k40 (by decide +kernel : part f163 64 40 8=6802560420445)

private theorem p163k52 : fixed f163 64 52=38501198489324 :=
  step p163k48 (by decide +kernel : part f163 64 48 4=5729079590098)

theorem n163 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,64,52,0,(467/500),(1123/5000),0,1⟩ :=
  of_fixed p163k52 (by decide +kernel)

private def f164 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p164k8 : fixed f164 64 8=349497803902 :=
  step (rfl : fixed f164 64 0=0) (by decide +kernel : part f164 64 0 8=349497803902)

private theorem p164k16 : fixed f164 64 16=3461526162278 :=
  step p164k8 (by decide +kernel : part f164 64 8 8=3112028358376)

private theorem p164k24 : fixed f164 64 24=9190585714220 :=
  step p164k16 (by decide +kernel : part f164 64 16 8=5729059551942)

private theorem p164k32 : fixed f164 64 32=15289307134893 :=
  step p164k24 (by decide +kernel : part f164 64 24 8=6098721420673)

private theorem p164k40 : fixed f164 64 40=22936266703670 :=
  step p164k32 (by decide +kernel : part f164 64 32 8=7646959568777)

private theorem p164k48 : fixed f164 64 48=28336451018150 :=
  step p164k40 (by decide +kernel : part f164 64 40 8=5400184314480)

private theorem p164k52 : fixed f164 64 52=32893807008030 :=
  step p164k48 (by decide +kernel : part f164 64 48 4=4557355989880)

theorem n164 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,64,52,0,(467/500),(2251/10000),0,1⟩ :=
  of_fixed p164k52 (by decide +kernel)

private def f166 : Frame := frame ((⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p166k8 : fixed f166 64 8=350201208381 :=
  step (rfl : fixed f166 64 0=0) (by decide +kernel : part f166 64 0 8=350201208381)

private theorem p166k16 : fixed f166 64 16=3488945427315 :=
  step p166k8 (by decide +kernel : part f166 64 8 8=3138744218934)

private theorem p166k24 : fixed f166 64 24=9328996536305 :=
  step p166k16 (by decide +kernel : part f166 64 16 8=5840051108990)

private theorem p166k32 : fixed f166 64 32=15615157311715 :=
  step p166k24 (by decide +kernel : part f166 64 24 8=6286160775410)

private theorem p166k40 : fixed f166 64 40=23490743603200 :=
  step p166k32 (by decide +kernel : part f166 64 32 8=7875586291485)

private theorem p166k48 : fixed f166 64 48=28750349249721 :=
  step p166k40 (by decide +kernel : part f166 64 40 8=5259605646521)

private theorem p166k51 : fixed f166 64 51=31690653586493 :=
  step p166k48 (by decide +kernel : part f166 64 48 3=2940304336772)

theorem n166 : priced ⟨⟨⟨(19/50),(20461/50000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,64,51,0,(467/500),(2093/10000),0,1⟩ :=
  of_fixed p166k51 (by decide +kernel)

private def f167 : Frame := frame ((⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p167k8 : fixed f167 32 8=211739187424 :=
  step (rfl : fixed f167 32 0=0) (by decide +kernel : part f167 32 0 8=211739187424)

private theorem p167k16 : fixed f167 32 16=840080910999 :=
  step p167k8 (by decide +kernel : part f167 32 8 8=628341723575)

private theorem p167k24 : fixed f167 32 24=1482827001893 :=
  step p167k16 (by decide +kernel : part f167 32 16 8=642746090894)

private theorem p167k26 : fixed f167 32 26=1724698120632 :=
  step p167k24 (by decide +kernel : part f167 32 24 2=241871118739)

theorem n167 : priced ⟨⟨⟨(20461/50000),(10961/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩,1,2⟩ ⟨.gaussian,32,26,0,(467/500),(1129/5000),0,1⟩ :=
  of_fixed p167k26 (by decide +kernel)

private def f176 : Frame := frame ((⟨⟨⟨(19/50),(39461/100000)⟩,⟨(31/32),(97657/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p176k8 : fixed f176 128 8=397170089984 :=
  step (rfl : fixed f176 128 0=0) (by decide +kernel : part f176 128 0 8=397170089984)

private theorem p176k16 : fixed f176 128 16=5732552599309 :=
  step p176k8 (by decide +kernel : part f176 128 8 8=5335382509325)

private theorem p176k24 : fixed f176 128 24=24502474633035 :=
  step p176k16 (by decide +kernel : part f176 128 16 8=18769922033726)

private theorem p176k32 : fixed f176 128 32=61766599556053 :=
  step p176k24 (by decide +kernel : part f176 128 24 8=37264124923018)

private theorem p176k40 : fixed f176 128 40=115017514427030 :=
  step p176k32 (by decide +kernel : part f176 128 32 8=53250914870977)

private theorem p176k48 : fixed f176 128 48=176411683325498 :=
  step p176k40 (by decide +kernel : part f176 128 40 8=61394168898468)

private theorem p176k56 : fixed f176 128 56=237865727808468 :=
  step p176k48 (by decide +kernel : part f176 128 48 8=61454044482970)

private theorem p176k64 : fixed f176 128 64=294626911054826 :=
  step p176k56 (by decide +kernel : part f176 128 56 8=56761183246358)

private theorem p176k72 : fixed f176 128 72=346052855720554 :=
  step p176k64 (by decide +kernel : part f176 128 64 8=51425944665728)

private theorem p176k80 : fixed f176 128 80=395038478869940 :=
  step p176k72 (by decide +kernel : part f176 128 72 8=48985623149386)

private theorem p176k88 : fixed f176 128 88=448449008719609 :=
  step p176k80 (by decide +kernel : part f176 128 80 8=53410529849669)

private theorem p176k96 : fixed f176 128 96=522819263070254 :=
  step p176k88 (by decide +kernel : part f176 128 88 8=74370254350645)

private theorem p176k104 : fixed f176 128 104=665090219091174 :=
  step p176k96 (by decide +kernel : part f176 128 96 8=142270956020920)

private theorem p176k106 : fixed f176 128 106=719978787024504 :=
  step p176k104 (by decide +kernel : part f176 128 104 2=54888567933330)

theorem n176 : priced ⟨⟨⟨(19/50),(39461/100000)⟩,⟨(31/32),(97657/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ ⟨.gaussian,128,106,0,(469/500),(2063/10000),0,1⟩ :=
  of_fixed p176k106 (by decide +kernel)

end Borcea.HighDrift.Light.L299
