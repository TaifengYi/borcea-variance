import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4047 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4047k8 : fixed f4047 32 8=28091564482 :=
  step (rfl : fixed f4047 32 0=0) (by decide +kernel : part f4047 32 0 8=28091564482)

private theorem p4047k16 : fixed f4047 32 16=28817483213 :=
  step p4047k8 (by decide +kernel : part f4047 32 8 8=725918731)

private theorem p4047k24 : fixed f4047 32 24=28832868436 :=
  step p4047k16 (by decide +kernel : part f4047 32 16 8=15385223)

private theorem p4047k30 : fixed f4047 32 30=76653979639 :=
  step p4047k24 (by decide +kernel : part f4047 32 24 6=47821111203)

theorem n4047 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(1267/5000),0,1⟩ :=
  of_fixed p4047k30 (by decide +kernel)

private def f4051 : Frame := frame ((⟨⟨⟨(339/400),(48219/50000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4051k8 : fixed f4051 128 8=350948535157 :=
  step (rfl : fixed f4051 128 0=0) (by decide +kernel : part f4051 128 0 8=350948535157)

private theorem p4051k16 : fixed f4051 128 16=3436611392338 :=
  step p4051k8 (by decide +kernel : part f4051 128 8 8=3085662857181)

private theorem p4051k24 : fixed f4051 128 24=8410922772408 :=
  step p4051k16 (by decide +kernel : part f4051 128 16 8=4974311380070)

private theorem p4051k32 : fixed f4051 128 32=11680754418210 :=
  step p4051k24 (by decide +kernel : part f4051 128 24 8=3269831645802)

private theorem p4051k40 : fixed f4051 128 40=12898253628458 :=
  step p4051k32 (by decide +kernel : part f4051 128 32 8=1217499210248)

private theorem p4051k48 : fixed f4051 128 48=13223328587022 :=
  step p4051k40 (by decide +kernel : part f4051 128 40 8=325074958564)

private theorem p4051k56 : fixed f4051 128 56=13301773573708 :=
  step p4051k48 (by decide +kernel : part f4051 128 48 8=78444986686)

private theorem p4051k64 : fixed f4051 128 64=13323914969953 :=
  step p4051k56 (by decide +kernel : part f4051 128 56 8=22141396245)

private theorem p4051k72 : fixed f4051 128 72=13333799488436 :=
  step p4051k64 (by decide +kernel : part f4051 128 64 8=9884518483)

private theorem p4051k80 : fixed f4051 128 80=13343826690599 :=
  step p4051k72 (by decide +kernel : part f4051 128 72 8=10027202163)

private theorem p4051k88 : fixed f4051 128 88=13358689202518 :=
  step p4051k80 (by decide +kernel : part f4051 128 80 8=14862511919)

private theorem p4051k96 : fixed f4051 128 96=13377036252370 :=
  step p4051k88 (by decide +kernel : part f4051 128 88 8=18347049852)

private theorem p4051k104 : fixed f4051 128 104=13435908513115 :=
  step p4051k96 (by decide +kernel : part f4051 128 96 8=58872260745)

private theorem p4051k112 : fixed f4051 128 112=14010046005223 :=
  step p4051k104 (by decide +kernel : part f4051 128 104 8=574137492108)

private theorem p4051k120 : fixed f4051 128 120=34939845174259 :=
  step p4051k112 (by decide +kernel : part f4051 128 112 8=20929799169036)

private theorem p4051k121 : fixed f4051 128 121=51240504980737 :=
  step p4051k120 (by decide +kernel : part f4051 128 120 1=16300659806478)

theorem n4051 : priced ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,121,0,1,(513/2500),0,1⟩ :=
  of_fixed p4051k121 (by decide +kernel)

private def f4052 : Frame := frame ((⟨⟨⟨(48219/50000),(173/160)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4052k8 : fixed f4052 64 8=192844617437 :=
  step (rfl : fixed f4052 64 0=0) (by decide +kernel : part f4052 64 0 8=192844617437)

private theorem p4052k16 : fixed f4052 64 16=508904293407 :=
  step p4052k8 (by decide +kernel : part f4052 64 8 8=316059675970)

private theorem p4052k24 : fixed f4052 64 24=535875722520 :=
  step p4052k16 (by decide +kernel : part f4052 64 16 8=26971429113)

private theorem p4052k32 : fixed f4052 64 32=536492679542 :=
  step p4052k24 (by decide +kernel : part f4052 64 24 8=616957022)

private theorem p4052k40 : fixed f4052 64 40=536552597097 :=
  step p4052k32 (by decide +kernel : part f4052 64 32 8=59917555)

private theorem p4052k48 : fixed f4052 64 48=536814717809 :=
  step p4052k40 (by decide +kernel : part f4052 64 40 8=262120712)

private theorem p4052k56 : fixed f4052 64 56=545050899071 :=
  step p4052k48 (by decide +kernel : part f4052 64 48 8=8236181262)

private theorem p4052k61 : fixed f4052 64 61=2857378892867 :=
  step p4052k56 (by decide +kernel : part f4052 64 56 5=2312327993796)

theorem n4052 : priced ⟨⟨⟨(48219/50000),(173/160)⟩,⟨(31/32),(49219/50000)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,61,0,1,(467/2000),0,1⟩ :=
  of_fixed p4052k61 (by decide +kernel)

private def f4057 : Frame := frame ((⟨⟨⟨(339/400),(45297/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4057k8 : fixed f4057 128 8=350008854780 :=
  step (rfl : fixed f4057 128 0=0) (by decide +kernel : part f4057 128 0 8=350008854780)

private theorem p4057k16 : fixed f4057 128 16=3400233175788 :=
  step p4057k8 (by decide +kernel : part f4057 128 8 8=3050224321008)

private theorem p4057k24 : fixed f4057 128 24=8237434610127 :=
  step p4057k16 (by decide +kernel : part f4057 128 16 8=4837201434339)

private theorem p4057k32 : fixed f4057 128 32=11342577081633 :=
  step p4057k24 (by decide +kernel : part f4057 128 24 8=3105142471506)

private theorem p4057k40 : fixed f4057 128 40=12464808813642 :=
  step p4057k32 (by decide +kernel : part f4057 128 32 8=1122231732009)

private theorem p4057k48 : fixed f4057 128 48=12754446589244 :=
  step p4057k40 (by decide +kernel : part f4057 128 40 8=289637775602)

private theorem p4057k56 : fixed f4057 128 56=12821902458500 :=
  step p4057k48 (by decide +kernel : part f4057 128 48 8=67455869256)

private theorem p4057k64 : fixed f4057 128 64=12840311630268 :=
  step p4057k56 (by decide +kernel : part f4057 128 56 8=18409171768)

private theorem p4057k72 : fixed f4057 128 72=12848304938073 :=
  step p4057k64 (by decide +kernel : part f4057 128 64 8=7993307805)

private theorem p4057k80 : fixed f4057 128 80=12856288008334 :=
  step p4057k72 (by decide +kernel : part f4057 128 72 8=7983070261)

private theorem p4057k88 : fixed f4057 128 88=12865141635703 :=
  step p4057k80 (by decide +kernel : part f4057 128 80 8=8853627369)

private theorem p4057k96 : fixed f4057 128 96=12874735907030 :=
  step p4057k88 (by decide +kernel : part f4057 128 88 8=9594271327)

private theorem p4057k104 : fixed f4057 128 104=12905711819833 :=
  step p4057k96 (by decide +kernel : part f4057 128 96 8=30975912803)

private theorem p4057k112 : fixed f4057 128 112=13261511420787 :=
  step p4057k104 (by decide +kernel : part f4057 128 104 8=355799600954)

private theorem p4057k120 : fixed f4057 128 120=28953582988491 :=
  step p4057k112 (by decide +kernel : part f4057 128 112 8=15692071567704)

private theorem p4057k122 : fixed f4057 128 122=66964468795764 :=
  step p4057k120 (by decide +kernel : part f4057 128 120 2=38010885807273)

theorem n4057 : priced ⟨⟨⟨(339/400),(45297/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,122,0,1,(417/2000),0,1⟩ :=
  of_fixed p4057k122 (by decide +kernel)

private def f4058 : Frame := frame ((⟨⟨⟨(45297/50000),(48219/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4058k8 : fixed f4058 64 8=207508378076 :=
  step (rfl : fixed f4058 64 0=0) (by decide +kernel : part f4058 64 0 8=207508378076)

private theorem p4058k16 : fixed f4058 64 16=617349390302 :=
  step p4058k8 (by decide +kernel : part f4058 64 8 8=409841012226)

private theorem p4058k24 : fixed f4058 64 24=668291896312 :=
  step p4058k16 (by decide +kernel : part f4058 64 16 8=50942506010)

private theorem p4058k32 : fixed f4058 64 32=670210744903 :=
  step p4058k24 (by decide +kernel : part f4058 64 24 8=1918848591)

private theorem p4058k40 : fixed f4058 64 40=670472320919 :=
  step p4058k32 (by decide +kernel : part f4058 64 32 8=261576016)

private theorem p4058k48 : fixed f4058 64 48=670998459714 :=
  step p4058k40 (by decide +kernel : part f4058 64 40 8=526138795)

private theorem p4058k56 : fixed f4058 64 56=685377787533 :=
  step p4058k48 (by decide +kernel : part f4058 64 48 8=14379327819)

private theorem p4058k61 : fixed f4058 64 61=3726530313630 :=
  step p4058k56 (by decide +kernel : part f4058 64 56 5=3041152526097)

theorem n4058 : priced ⟨⟨⟨(45297/50000),(48219/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(2229/10000),0,1⟩ :=
  of_fixed p4058k61 (by decide +kernel)

private def f4059 : Frame := frame ((⟨⟨⟨(339/400),(48219/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4059k8 : fixed f4059 64 8=204235663654 :=
  step (rfl : fixed f4059 64 0=0) (by decide +kernel : part f4059 64 0 8=204235663654)

private theorem p4059k16 : fixed f4059 64 16=591457758267 :=
  step p4059k8 (by decide +kernel : part f4059 64 8 8=387222094613)

private theorem p4059k24 : fixed f4059 64 24=635824201085 :=
  step p4059k16 (by decide +kernel : part f4059 64 16 8=44366442818)

private theorem p4059k32 : fixed f4059 64 32=637323231134 :=
  step p4059k24 (by decide +kernel : part f4059 64 24 8=1499030049)

private theorem p4059k40 : fixed f4059 64 40=637511179690 :=
  step p4059k32 (by decide +kernel : part f4059 64 32 8=187948556)

private theorem p4059k48 : fixed f4059 64 48=637889992651 :=
  step p4059k40 (by decide +kernel : part f4059 64 40 8=378812961)

private theorem p4059k56 : fixed f4059 64 56=648935911583 :=
  step p4059k48 (by decide +kernel : part f4059 64 48 8=11045918932)

private theorem p4059k61 : fixed f4059 64 61=3325895981636 :=
  step p4059k56 (by decide +kernel : part f4059 64 56 5=2676960070053)

theorem n4059 : priced ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(49219/50000),1⟩,⟨(7/20),(11/20)⟩,⟨350,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(417/2000),0,1⟩ :=
  of_fixed p4059k61 (by decide +kernel)

end Borcea.HighDrift.Light.L299
