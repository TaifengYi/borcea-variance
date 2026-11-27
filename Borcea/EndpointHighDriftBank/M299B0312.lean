import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4035 : Frame := frame ((⟨⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4035k8 : fixed f4035 128 8=378556498705 :=
  step (rfl : fixed f4035 128 0=0) (by decide +kernel : part f4035 128 0 8=378556498705)

private theorem p4035k16 : fixed f4035 128 16=4682757644706 :=
  step p4035k8 (by decide +kernel : part f4035 128 8 8=4304201146001)

private theorem p4035k24 : fixed f4035 128 24=15843702173847 :=
  step p4035k16 (by decide +kernel : part f4035 128 16 8=11160944529141)

private theorem p4035k32 : fixed f4035 128 32=30342308022850 :=
  step p4035k24 (by decide +kernel : part f4035 128 24 8=14498605849003)

private theorem p4035k40 : fixed f4035 128 40=42895788274491 :=
  step p4035k32 (by decide +kernel : part f4035 128 32 8=12553480251641)

private theorem p4035k48 : fixed f4035 128 48=51498719976268 :=
  step p4035k40 (by decide +kernel : part f4035 128 40 8=8602931701777)

private theorem p4035k56 : fixed f4035 128 56=56897726526643 :=
  step p4035k48 (by decide +kernel : part f4035 128 48 8=5399006550375)

private theorem p4035k64 : fixed f4035 128 64=60495169960601 :=
  step p4035k56 (by decide +kernel : part f4035 128 56 8=3597443433958)

private theorem p4035k72 : fixed f4035 128 72=63488840514645 :=
  step p4035k64 (by decide +kernel : part f4035 128 64 8=2993670554044)

private theorem p4035k80 : fixed f4035 128 80=67230897306976 :=
  step p4035k72 (by decide +kernel : part f4035 128 72 8=3742056792331)

private theorem p4035k88 : fixed f4035 128 88=72837513856394 :=
  step p4035k80 (by decide +kernel : part f4035 128 80 8=5606616549418)

private theorem p4035k96 : fixed f4035 128 96=80551344662687 :=
  step p4035k88 (by decide +kernel : part f4035 128 88 8=7713830806293)

private theorem p4035k104 : fixed f4035 128 104=97925471556913 :=
  step p4035k96 (by decide +kernel : part f4035 128 96 8=17374126894226)

private theorem p4035k111 : fixed f4035 128 111=149420460890216 :=
  step p4035k104 (by decide +kernel : part f4035 128 104 7=51494989333303)

theorem n4035 : priced ⟨⟨⟨(339/400),(48219/50000)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,111,0,(909/1000),(1059/10000),0,1⟩ :=
  of_fixed p4035k111 (by decide +kernel)

private def f4036 : Frame := frame ((⟨⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4036k8 : fixed f4036 64 8=276027298176 :=
  step (rfl : fixed f4036 64 0=0) (by decide +kernel : part f4036 64 0 8=276027298176)

private theorem p4036k16 : fixed f4036 64 16=1468601191014 :=
  step p4036k8 (by decide +kernel : part f4036 64 8 8=1192573892838)

private theorem p4036k24 : fixed f4036 64 24=2108004422549 :=
  step p4036k16 (by decide +kernel : part f4036 64 16 8=639403231535)

private theorem p4036k32 : fixed f4036 64 32=2268856665654 :=
  step p4036k24 (by decide +kernel : part f4036 64 24 8=160852243105)

private theorem p4036k40 : fixed f4036 64 40=2356963836849 :=
  step p4036k32 (by decide +kernel : part f4036 64 32 8=88107171195)

private theorem p4036k48 : fixed f4036 64 48=2656979422258 :=
  step p4036k40 (by decide +kernel : part f4036 64 40 8=300015585409)

private theorem p4036k56 : fixed f4036 64 56=4945819070123 :=
  step p4036k48 (by decide +kernel : part f4036 64 48 8=2288839647865)

private theorem p4036k57 : fixed f4036 64 57=6276385401893 :=
  step p4036k56 (by decide +kernel : part f4036 64 56 1=1330566331770)

theorem n4036 : priced ⟨⟨⟨(48219/50000),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,57,0,(909/1000),(241/2000),0,1⟩ :=
  of_fixed p4036k57 (by decide +kernel)

private def f4037 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4037k8 : fixed f4037 64 8=250252074951 :=
  step (rfl : fixed f4037 64 0=0) (by decide +kernel : part f4037 64 0 8=250252074951)

private theorem p4037k16 : fixed f4037 64 16=1066972090175 :=
  step p4037k8 (by decide +kernel : part f4037 64 8 8=816720015224)

private theorem p4037k24 : fixed f4037 64 24=1331948502614 :=
  step p4037k16 (by decide +kernel : part f4037 64 16 8=264976412439)

private theorem p4037k32 : fixed f4037 64 32=1367678156850 :=
  step p4037k24 (by decide +kernel : part f4037 64 24 8=35729654236)

private theorem p4037k40 : fixed f4037 64 40=1381042842646 :=
  step p4037k32 (by decide +kernel : part f4037 64 32 8=13364685796)

private theorem p4037k48 : fixed f4037 64 48=1495446861985 :=
  step p4037k40 (by decide +kernel : part f4037 64 40 8=114404019339)

private theorem p4037k56 : fixed f4037 64 56=2528557376182 :=
  step p4037k48 (by decide +kernel : part f4037 64 48 8=1033110514197)

private theorem p4037k58 : fixed f4037 64 58=4531904120152 :=
  step p4037k56 (by decide +kernel : part f4037 64 56 2=2003346743970)

theorem n4037 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,(909/1000),(1351/10000),0,1⟩ :=
  of_fixed p4037k58 (by decide +kernel)

private def f4040 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4040k8 : fixed f4040 64 8=259368265356 :=
  step (rfl : fixed f4040 64 0=0) (by decide +kernel : part f4040 64 0 8=259368265356)

private theorem p4040k16 : fixed f4040 64 16=1196203922717 :=
  step p4040k8 (by decide +kernel : part f4040 64 8 8=936835657361)

private theorem p4040k24 : fixed f4040 64 24=1560798138531 :=
  step p4040k16 (by decide +kernel : part f4040 64 16 8=364594215814)

private theorem p4040k32 : fixed f4040 64 32=1622084560475 :=
  step p4040k24 (by decide +kernel : part f4040 64 24 8=61286421944)

private theorem p4040k40 : fixed f4040 64 40=1647488710172 :=
  step p4040k32 (by decide +kernel : part f4040 64 32 8=25404149697)

private theorem p4040k48 : fixed f4040 64 48=1738086593595 :=
  step p4040k40 (by decide +kernel : part f4040 64 40 8=90597883423)

private theorem p4040k56 : fixed f4040 64 56=2604154275635 :=
  step p4040k48 (by decide +kernel : part f4040 64 48 8=866067682040)

private theorem p4040k57 : fixed f4040 64 57=3199374255485 :=
  step p4040k56 (by decide +kernel : part f4040 64 56 1=595219979850)

theorem n4040 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,57,0,(491/500),(1589/10000),0,1⟩ :=
  of_fixed p4040k57 (by decide +kernel)

private def f4041 : Frame := frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4041k8 : fixed f4041 32 8=41459917175 :=
  step (rfl : fixed f4041 32 0=0) (by decide +kernel : part f4041 32 0 8=41459917175)

private theorem p4041k16 : fixed f4041 32 16=44517489984 :=
  step p4041k8 (by decide +kernel : part f4041 32 8 8=3057572809)

private theorem p4041k24 : fixed f4041 32 24=44807251368 :=
  step p4041k16 (by decide +kernel : part f4041 32 16 8=289761384)

private theorem p4041k29 : fixed f4041 32 29=71264129079 :=
  step p4041k24 (by decide +kernel : part f4041 32 24 5=26456877711)

theorem n4041 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,29,0,(491/500),(2027/10000),0,1⟩ :=
  of_fixed p4041k29 (by decide +kernel)

private def f4043 : Frame := frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4043k8 : fixed f4043 128 8=356645243641 :=
  step (rfl : fixed f4043 128 0=0) (by decide +kernel : part f4043 128 0 8=356645243641)

private theorem p4043k16 : fixed f4043 128 16=3664730617152 :=
  step p4043k8 (by decide +kernel : part f4043 128 8 8=3308085373511)

private theorem p4043k24 : fixed f4043 128 24=9552248190701 :=
  step p4043k16 (by decide +kernel : part f4043 128 16 8=5887517573549)

private theorem p4043k32 : fixed f4043 128 32=14017405767565 :=
  step p4043k24 (by decide +kernel : part f4043 128 24 8=4465157576864)

private theorem p4043k40 : fixed f4043 128 40=16007057924166 :=
  step p4043k32 (by decide +kernel : part f4043 128 32 8=1989652156601)

private theorem p4043k48 : fixed f4043 128 48=16658982819996 :=
  step p4043k40 (by decide +kernel : part f4043 128 40 8=651924895830)

private theorem p4043k56 : fixed f4043 128 56=16853940054780 :=
  step p4043k48 (by decide +kernel : part f4043 128 48 8=194957234784)

private theorem p4043k64 : fixed f4043 128 64=16921478494875 :=
  step p4043k56 (by decide +kernel : part f4043 128 56 8=67538440095)

private theorem p4043k72 : fixed f4043 128 72=16957279115053 :=
  step p4043k64 (by decide +kernel : part f4043 128 64 8=35800620178)

private theorem p4043k80 : fixed f4043 128 80=16997843564722 :=
  step p4043k72 (by decide +kernel : part f4043 128 72 8=40564449669)

private theorem p4043k88 : fixed f4043 128 88=17145470717452 :=
  step p4043k80 (by decide +kernel : part f4043 128 80 8=147627152730)

private theorem p4043k96 : fixed f4043 128 96=17635306846487 :=
  step p4043k88 (by decide +kernel : part f4043 128 88 8=489836129035)

private theorem p4043k104 : fixed f4043 128 104=18713111120582 :=
  step p4043k96 (by decide +kernel : part f4043 128 96 8=1077804274095)

private theorem p4043k112 : fixed f4043 128 112=24334993153019 :=
  step p4043k104 (by decide +kernel : part f4043 128 104 8=5621882032437)

private theorem p4043k116 : fixed f4043 128 116=39377376031136 :=
  step p4043k112 (by decide +kernel : part f4043 128 112 4=15042382878117)

theorem n4043 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,116,0,1,(1853/10000),0,1⟩ :=
  of_fixed p4043k116 (by decide +kernel)

private def f4046 : Frame := frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p4046k8 : fixed f4046 64 8=231868671997 :=
  step (rfl : fixed f4046 64 0=0) (by decide +kernel : part f4046 64 0 8=231868671997)

private theorem p4046k16 : fixed f4046 64 16=845703775569 :=
  step p4046k8 (by decide +kernel : part f4046 64 8 8=613835103572)

private theorem p4046k24 : fixed f4046 64 24=980323684253 :=
  step p4046k16 (by decide +kernel : part f4046 64 16 8=134619908684)

private theorem p4046k32 : fixed f4046 64 32=991119388792 :=
  step p4046k24 (by decide +kernel : part f4046 64 24 8=10795704539)

private theorem p4046k40 : fixed f4046 64 40=993752248034 :=
  step p4046k32 (by decide +kernel : part f4046 64 32 8=2632859242)

private theorem p4046k48 : fixed f4046 64 48=1003949267580 :=
  step p4046k40 (by decide +kernel : part f4046 64 40 8=10197019546)

private theorem p4046k56 : fixed f4046 64 56=1153996397230 :=
  step p4046k48 (by decide +kernel : part f4046 64 48 8=150047129650)

private theorem p4046k59 : fixed f4046 64 59=2367413482105 :=
  step p4046k56 (by decide +kernel : part f4046 64 56 3=1213417084875)

theorem n4046 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,1,(993/5000),0,1⟩ :=
  of_fixed p4046k59 (by decide +kernel)

end Borcea.HighDrift.Light.L299
