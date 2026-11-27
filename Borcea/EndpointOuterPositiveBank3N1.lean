import Borcea.EndpointOuterPositiveData

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerPositive3N9 : Covered ⟨⟨3,4⟩,⟨35,(13925/256)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N12 : Covered ⟨⟨3,4⟩,⟨(13925/256),(32815/512)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N14 : Covered ⟨⟨3,4⟩,⟨(32815/512),(70595/1024)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N16 : Covered ⟨⟨3,(7/2)⟩,⟨(70595/1024),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N18 : Covered ⟨⟨(7/2),(15/4)⟩,⟨(70595/1024),(9445/128)⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N20 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(8/25),(85901/10000),(40001/2500)⟩ (by decide +kernel)

theorem outerPositive3N23 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(85901/10000),(197713/10000)⟩ (by decide +kernel)

theorem outerPositive3N25 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(146155/2048)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(9/25),(42239/5000),(111367/5000)⟩ (by decide +kernel)

theorem outerPositive3N26 : Covered ⟨⟨(15/4),4⟩,⟨(146155/2048),(9445/128)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(17/50),(85901/10000),(2303/100)⟩ (by decide +kernel)

theorem outerPositive3N27 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/800),(17/400)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N30 : Covered ⟨⟨3,4⟩,⟨(13925/256),(32815/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N33 : Covered ⟨⟨3,(7/2)⟩,⟨(32815/512),(9445/128)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N35 : Covered ⟨⟨(7/2),4⟩,⟨(32815/512),(70595/1024)⟩,⟨(17/400),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(2/5),(83031/10000),(251153/10000)⟩ (by decide +kernel)

theorem outerPositive3N38 : Covered ⟨⟨(7/2),(15/4)⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(2/5),(85901/10000),(122891/5000)⟩ (by decide +kernel)

theorem outerPositive3N39 : Covered ⟨⟨(15/4),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(17/400),(153/3200)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(7/20),(85901/10000),(9813/400)⟩ (by decide +kernel)

theorem outerPositive3N40 : Covered ⟨⟨(7/2),4⟩,⟨(70595/1024),(9445/128)⟩,⟨(153/3200),(17/320)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N41 : Covered ⟨⟨3,4⟩,⟨(32815/512),(9445/128)⟩,⟨(17/320),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N42 : Covered ⟨⟨3,4⟩,⟨(13925/256),(9445/128)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N49 : Covered ⟨⟨3,4⟩,⟨(9445/128),(23855/256)⟩,⟨0,(17/1600)⟩,⟨0,(23/400)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N51 : Covered ⟨⟨3,4⟩,⟨(9445/128),(42745/512)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(8/25),(91371/10000),(202399/10000)⟩ (by decide +kernel)

theorem outerPositive3N52 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(31/100),(24133/2500),(225909/10000)⟩ (by decide +kernel)

theorem outerPositive3N54 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/1600)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(29/100),(106103/10000),(169161/10000)⟩ (by decide +kernel)

theorem outerPositive3N55 : Covered ⟨⟨3,4⟩,⟨(23855/256),(7205/64)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/400)⟩⟩ :=
  single _ ⟨(3/10),(106103/10000),(272927/10000)⟩ (by decide +kernel)

theorem outerPositive3N56 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨(23/400),(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N57 : Covered ⟨⟨3,4⟩,⟨(9445/128),(7205/64)⟩,⟨0,(17/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N63 : Covered ⟨⟨3,4⟩,⟨(9445/128),(80525/1024)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(44339/5000),(117787/5000)⟩ (by decide +kernel)

theorem outerPositive3N64 : Covered ⟨⟨3,4⟩,⟨(80525/1024),(42745/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(8/25),(91371/10000),(250099/10000)⟩ (by decide +kernel)

theorem outerPositive3N67 : Covered ⟨⟨3,(7/2)⟩,⟨(9445/128),(80525/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N68 : Covered ⟨⟨(7/2),4⟩,⟨(9445/128),(80525/1024)⟩,⟨(51/1600),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(44339/5000),(15878/625)⟩ (by decide +kernel)

theorem outerPositive3N70 : Covered ⟨⟨3,4⟩,⟨(80525/1024),(42745/512)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(91371/10000),(10853/400)⟩ (by decide +kernel)

theorem outerPositive3N71 : Covered ⟨⟨3,4⟩,⟨(80525/1024),(42745/512)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(91371/10000),(145661/5000)⟩ (by decide +kernel)

theorem outerPositive3N73 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(8/25),(24133/2500),(279149/10000)⟩ (by decide +kernel)

theorem outerPositive3N75 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(8/25),(24133/2500),(7571/250)⟩ (by decide +kernel)

theorem outerPositive3N76 : Covered ⟨⟨3,4⟩,⟨(42745/512),(23855/256)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(33/100),(24133/2500),(8129/250)⟩ (by decide +kernel)

theorem outerPositive3N79 : Covered ⟨⟨3,4⟩,⟨(23855/256),(52675/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(31/100),(101431/10000),(308199/10000)⟩ (by decide +kernel)

end Borcea.OuterPositive
