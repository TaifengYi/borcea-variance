import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3731 : Frame := frame ((⟨⟨⟨(51149/100000),(5261/10000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3731k8 : fixed f3731 128 8=387048802180 :=
  step (rfl : fixed f3731 128 0=0) (by decide +kernel : part f3731 128 0 8=387048802180)

private theorem p3731k16 : fixed f3731 128 16=5142177104102 :=
  step p3731k8 (by decide +kernel : part f3731 128 8 8=4755128301922)

private theorem p3731k24 : fixed f3731 128 24=19372380446617 :=
  step p3731k16 (by decide +kernel : part f3731 128 16 8=14230203342515)

private theorem p3731k32 : fixed f3731 128 32=42031018810775 :=
  step p3731k24 (by decide +kernel : part f3731 128 24 8=22658638364158)

private theorem p3731k40 : fixed f3731 128 40=67189515019107 :=
  step p3731k32 (by decide +kernel : part f3731 128 32 8=25158496208332)

private theorem p3731k48 : fixed f3731 128 48=89828772927726 :=
  step p3731k40 (by decide +kernel : part f3731 128 40 8=22639257908619)

private theorem p3731k56 : fixed f3731 128 56=108402904866222 :=
  step p3731k48 (by decide +kernel : part f3731 128 48 8=18574131938496)

private theorem p3731k64 : fixed f3731 128 64=123949796635203 :=
  step p3731k56 (by decide +kernel : part f3731 128 56 8=15546891768981)

private theorem p3731k72 : fixed f3731 128 72=138893080249434 :=
  step p3731k64 (by decide +kernel : part f3731 128 64 8=14943283614231)

private theorem p3731k80 : fixed f3731 128 80=157420034818962 :=
  step p3731k72 (by decide +kernel : part f3731 128 72 8=18526954569528)

private theorem p3731k88 : fixed f3731 128 88=167921989652235 :=
  step p3731k80 (by decide +kernel : part f3731 128 80 8=10501954833273)

private theorem p3731k96 : fixed f3731 128 96=176975184255012 :=
  step p3731k88 (by decide +kernel : part f3731 128 88 8=9053194602777)

private theorem p3731k104 : fixed f3731 128 104=194154774421113 :=
  step p3731k96 (by decide +kernel : part f3731 128 96 8=17179590166101)

private theorem p3731k112 : fixed f3731 128 112=249770248567544 :=
  step p3731k104 (by decide +kernel : part f3731 128 104 8=55615474146431)

private theorem p3731k115 : fixed f3731 128 115=308713489948028 :=
  step p3731k112 (by decide +kernel : part f3731 128 112 3=58943241380484)

theorem n3731 : priced ⟨⟨⟨(51149/100000),(5261/10000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,115,0,(471/500),(78/625),0,1⟩ :=
  of_fixed p3731k115 (by decide +kernel)

private def f3732 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3732k8 : fixed f3732 64 8=326634733339 :=
  step (rfl : fixed f3732 64 0=0) (by decide +kernel : part f3732 64 0 8=326634733339)

private theorem p3732k16 : fixed f3732 64 16=2675586824008 :=
  step p3732k8 (by decide +kernel : part f3732 64 8 8=2348952090669)

private theorem p3732k24 : fixed f3732 64 24=5697019397983 :=
  step p3732k16 (by decide +kernel : part f3732 64 16 8=3021432573975)

private theorem p3732k32 : fixed f3732 64 32=7832186233689 :=
  step p3732k24 (by decide +kernel : part f3732 64 24 8=2135166835706)

private theorem p3732k40 : fixed f3732 64 40=9953327620084 :=
  step p3732k32 (by decide +kernel : part f3732 64 32 8=2121141386395)

private theorem p3732k48 : fixed f3732 64 48=11268506401243 :=
  step p3732k40 (by decide +kernel : part f3732 64 40 8=1315178781159)

private theorem p3732k56 : fixed f3732 64 56=16428945739245 :=
  step p3732k48 (by decide +kernel : part f3732 64 48 8=5160439338002)

private theorem p3732k58 : fixed f3732 64 58=22904332374265 :=
  step p3732k56 (by decide +kernel : part f3732 64 56 2=6475386635020)

theorem n3732 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,(471/500),(1213/10000),0,1⟩ :=
  of_fixed p3732k58 (by decide +kernel)

private def f3733 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3733k8 : fixed f3733 64 8=312943370291 :=
  step (rfl : fixed f3733 64 0=0) (by decide +kernel : part f3733 64 0 8=312943370291)

private theorem p3733k16 : fixed f3733 64 16=2259438065311 :=
  step p3733k8 (by decide +kernel : part f3733 64 8 8=1946494695020)

private theorem p3733k24 : fixed f3733 64 24=4114368651786 :=
  step p3733k16 (by decide +kernel : part f3733 64 16 8=1854930586475)

private theorem p3733k32 : fixed f3733 64 32=4891982275157 :=
  step p3733k24 (by decide +kernel : part f3733 64 24 8=777613623371)

private theorem p3733k40 : fixed f3733 64 40=5222149054021 :=
  step p3733k32 (by decide +kernel : part f3733 64 32 8=330166778864)

private theorem p3733k48 : fixed f3733 64 48=5638931964521 :=
  step p3733k40 (by decide +kernel : part f3733 64 40 8=416782910500)

private theorem p3733k56 : fixed f3733 64 56=11782542919265 :=
  step p3733k48 (by decide +kernel : part f3733 64 48 8=6143610954744)

private theorem p3733k58 : fixed f3733 64 58=20460263703365 :=
  step p3733k56 (by decide +kernel : part f3733 64 56 2=8677720784100)

theorem n3733 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1213/10000),0,1⟩ :=
  of_fixed p3733k58 (by decide +kernel)

private def f3736 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(31/32),(97657/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3736k8 : fixed f3736 64 8=325023740122 :=
  step (rfl : fixed f3736 64 0=0) (by decide +kernel : part f3736 64 0 8=325023740122)

private theorem p3736k16 : fixed f3736 64 16=2626422485464 :=
  step p3736k8 (by decide +kernel : part f3736 64 8 8=2301398745342)

private theorem p3736k24 : fixed f3736 64 24=5510730776373 :=
  step p3736k16 (by decide +kernel : part f3736 64 16 8=2884308290909)

private theorem p3736k32 : fixed f3736 64 32=7490105854044 :=
  step p3736k24 (by decide +kernel : part f3736 64 24 8=1979375077671)

private theorem p3736k40 : fixed f3736 64 40=9426861718867 :=
  step p3736k32 (by decide +kernel : part f3736 64 32 8=1936755864823)

private theorem p3736k48 : fixed f3736 64 48=10719608280559 :=
  step p3736k40 (by decide +kernel : part f3736 64 40 8=1292746561692)

private theorem p3736k56 : fixed f3736 64 56=15959658508803 :=
  step p3736k48 (by decide +kernel : part f3736 64 48 8=5240050228244)

theorem n3736 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(31/32),(97657/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,56,0,(469/500),(637/5000),0,1⟩ :=
  of_fixed p3736k56 (by decide +kernel)

private def f3738 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3738k8 : fixed f3738 128 8=385784183489 :=
  step (rfl : fixed f3738 128 0=0) (by decide +kernel : part f3738 128 0 8=385784183489)

private theorem p3738k16 : fixed f3738 128 16=5071618585893 :=
  step p3738k8 (by decide +kernel : part f3738 128 8 8=4685834402404)

private theorem p3738k24 : fixed f3738 128 24=18801329633181 :=
  step p3738k16 (by decide +kernel : part f3738 128 16 8=13729711047288)

private theorem p3738k32 : fixed f3738 128 32=40016269198807 :=
  step p3738k24 (by decide +kernel : part f3738 128 24 8=21214939565626)

private theorem p3738k40 : fixed f3738 128 40=62720418071604 :=
  step p3738k32 (by decide +kernel : part f3738 128 32 8=22704148872797)

private theorem p3738k48 : fixed f3738 128 48=82339345154730 :=
  step p3738k40 (by decide +kernel : part f3738 128 40 8=19618927083126)

private theorem p3738k56 : fixed f3738 128 56=97798910500291 :=
  step p3738k48 (by decide +kernel : part f3738 128 48 8=15459565345561)

private theorem p3738k64 : fixed f3738 128 64=110290833955786 :=
  step p3738k56 (by decide +kernel : part f3738 128 56 8=12491923455495)

private theorem p3738k72 : fixed f3738 128 72=122011686267923 :=
  step p3738k64 (by decide +kernel : part f3738 128 64 8=11720852312137)

private theorem p3738k80 : fixed f3738 128 80=136541835191031 :=
  step p3738k72 (by decide +kernel : part f3738 128 72 8=14530148923108)

private theorem p3738k88 : fixed f3738 128 88=144942663446679 :=
  step p3738k80 (by decide +kernel : part f3738 128 80 8=8400828255648)

private theorem p3738k96 : fixed f3738 128 96=152324870917541 :=
  step p3738k88 (by decide +kernel : part f3738 128 88 8=7382207470862)

private theorem p3738k104 : fixed f3738 128 104=166596897596201 :=
  step p3738k96 (by decide +kernel : part f3738 128 96 8=14272026678660)

private theorem p3738k112 : fixed f3738 128 112=214778496182686 :=
  step p3738k104 (by decide +kernel : part f3738 128 104 8=48181598586485)

private theorem p3738k116 : fixed f3738 128 116=296347208464070 :=
  step p3738k112 (by decide +kernel : part f3738 128 112 4=81568712281384)

theorem n3738 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,116,0,(471/500),(321/2500),0,1⟩ :=
  of_fixed p3738k116 (by decide +kernel)

private def f3739 : Frame := frame ((⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3739k8 : fixed f3739 64 8=317842073099 :=
  step (rfl : fixed f3739 64 0=0) (by decide +kernel : part f3739 64 0 8=317842073099)

private theorem p3739k16 : fixed f3739 64 16=2417947306033 :=
  step p3739k8 (by decide +kernel : part f3739 64 8 8=2100105232934)

private theorem p3739k24 : fixed f3739 64 24=4758032991362 :=
  step p3739k16 (by decide +kernel : part f3739 64 16 8=2340085685329)

private theorem p3739k32 : fixed f3739 64 32=6156700704381 :=
  step p3739k24 (by decide +kernel : part f3739 64 24 8=1398667713019)

private theorem p3739k40 : fixed f3739 64 40=7409902141915 :=
  step p3739k32 (by decide +kernel : part f3739 64 32 8=1253201437534)

private theorem p3739k48 : fixed f3739 64 48=8165708365013 :=
  step p3739k40 (by decide +kernel : part f3739 64 40 8=755806223098)

private theorem p3739k56 : fixed f3739 64 56=11476202403370 :=
  step p3739k48 (by decide +kernel : part f3739 64 48 8=3310494038357)

private theorem p3739k58 : fixed f3739 64 58=16162802232015 :=
  step p3739k56 (by decide +kernel : part f3739 64 56 2=4686599828645)

theorem n3739 : priced ⟨⟨⟨(5261/10000),(13883/25000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,(471/500),(321/2500),0,1⟩ :=
  of_fixed p3739k58 (by decide +kernel)

end Borcea.HighDrift.Light.L299
