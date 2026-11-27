import Borcea.EndpointOuterPositiveData

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerPositive2N8 : Covered ⟨⟨2,3⟩,⟨35,(9445/128)⟩,⟨0,(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N12 : Covered ⟨⟨2,3⟩,⟨(9445/128),(23855/256)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N14 : Covered ⟨⟨2,(5/2)⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N17 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(29/100),(106103/10000),(181831/10000)⟩ (by decide +kernel)

theorem outerPositive2N18 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(7205/64)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(3/10),(106103/10000),(10401/400)⟩ (by decide +kernel)

theorem outerPositive2N19 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(7205/64)⟩,⟨0,(17/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N22 : Covered ⟨⟨2,3⟩,⟨(9445/128),(42745/512)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N24 : Covered ⟨⟨2,3⟩,⟨(42745/512),(23855/256)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N27 : Covered ⟨⟨2,3⟩,⟨(42745/512),(90455/1024)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N29 : Covered ⟨⟨2,(5/2)⟩,⟨(90455/1024),(23855/256)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N30 : Covered ⟨⟨(5/2),3⟩,⟨(90455/1024),(23855/256)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(33/100),(24133/2500),(144691/5000)⟩ (by decide +kernel)

theorem outerPositive2N31 : Covered ⟨⟨2,3⟩,⟨(42745/512),(23855/256)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N36 : Covered ⟨⟨2,(5/2)⟩,⟨(23855/256),(52675/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N37 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(52675/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(8/25),(101431/10000),(294217/10000)⟩ (by decide +kernel)

theorem outerPositive2N39 : Covered ⟨⟨2,3⟩,⟨(52675/512),(7205/64)⟩,⟨(17/800),(17/640)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(31/100),(106103/10000),(163407/5000)⟩ (by decide +kernel)

theorem outerPositive2N40 : Covered ⟨⟨2,3⟩,⟨(52675/512),(7205/64)⟩,⟨(17/640),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(31/100),(106103/10000),(7199/200)⟩ (by decide +kernel)

theorem outerPositive2N41 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨(17/800),(51/1600)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N45 : Covered ⟨⟨2,(5/2)⟩,⟨(23855/256),(52675/512)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N46 : Covered ⟨⟨(5/2),3⟩,⟨(23855/256),(52675/512)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(33/100),(101431/10000),(319497/10000)⟩ (by decide +kernel)

theorem outerPositive2N47 : Covered ⟨⟨2,3⟩,⟨(23855/256),(52675/512)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N49 : Covered ⟨⟨2,3⟩,⟨(52675/512),(7205/64)⟩,⟨(51/1600),(119/3200)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(8/25),(106103/10000),(195439/5000)⟩ (by decide +kernel)

theorem outerPositive2N50 : Covered ⟨⟨2,3⟩,⟨(52675/512),(7205/64)⟩,⟨(119/3200),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N54 : Covered ⟨⟨2,3⟩,⟨(9445/128),(42745/512)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N55 : Covered ⟨⟨2,3⟩,⟨(42745/512),(23855/256)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N56 : Covered ⟨⟨2,3⟩,⟨(23855/256),(7205/64)⟩,⟨(17/400),(51/800)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N57 : Covered ⟨⟨2,3⟩,⟨(9445/128),(7205/64)⟩,⟨(51/800),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N64 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨0,(17/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/25),(1436/125),(47663/2000)⟩ (by decide +kernel)

theorem outerPositive2N65 : Covered ⟨⟨2,3⟩,⟨(7205/64),(33785/256)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(29/100),(1436/125),(852/25)⟩ (by decide +kernel)

theorem outerPositive2N67 : Covered ⟨⟨2,3⟩,⟨(33785/256),(19375/128)⟩,⟨0,(17/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(13/50),(15379/1250),(136669/5000)⟩ (by decide +kernel)

theorem outerPositive2N68 : Covered ⟨⟨2,3⟩,⟨(33785/256),(19375/128)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(7/25),(15379/1250),(390883/10000)⟩ (by decide +kernel)

theorem outerPositive2N69 : Covered ⟨⟨2,3⟩,⟨(7205/64),(19375/128)⟩,⟨0,(17/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N72 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(1/4),(68949/5000),(343383/10000)⟩ (by decide +kernel)

theorem outerPositive2N73 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨(17/1600),(17/800)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(27/100),(68949/5000),(9821/200)⟩ (by decide +kernel)

theorem outerPositive2N74 : Covered ⟨⟨2,3⟩,⟨(19375/128),(6085/32)⟩,⟨0,(17/800)⟩,⟨(23/200),(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive2N80 : Covered ⟨⟨2,3⟩,⟨(7205/64),(62605/512)⟩,⟨(17/800),(51/1600)⟩,⟨0,(23/200)⟩⟩ :=
  single _ ⟨(3/10),(110579/10000),(78191/2000)⟩ (by decide +kernel)

end Borcea.OuterPositive
