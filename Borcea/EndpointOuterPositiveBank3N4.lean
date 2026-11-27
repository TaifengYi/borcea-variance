import Borcea.EndpointOuterPositiveData

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerPositive3N214 : Covered ⟨⟨3,4⟩,⟨(15455/16),(5105/4)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(357247/10000),(4252083/10000)⟩ (by decide +kernel)

theorem outerPositive3N215 : Covered ⟨⟨3,4⟩,⟨(5245/8),(5105/4)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(357247/10000),(3006677/5000)⟩ (by decide +kernel)

theorem outerPositive3N219 : Covered ⟨⟨3,4⟩,⟨(5105/4),(15175/8)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(108883/2500),(1832771/5000)⟩ (by decide +kernel)

theorem outerPositive3N220 : Covered ⟨⟨3,4⟩,⟨(15175/8),(5035/2)⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(501747/10000),(422283/1000)⟩ (by decide +kernel)

theorem outerPositive3N221 : Covered ⟨⟨3,4⟩,⟨(5105/4),(5035/2)⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(501747/10000),(373249/625)⟩ (by decide +kernel)

theorem outerPositive3N222 : Covered ⟨⟨3,4⟩,⟨(5105/4),(5035/2)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N225 : Covered ⟨⟨3,4⟩,⟨(5035/2),5000⟩,⟨0,(17/800)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(707107/10000),(5951191/10000)⟩ (by decide +kernel)

theorem outerPositive3N226 : Covered ⟨⟨3,4⟩,⟨(5035/2),5000⟩,⟨(17/800),(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive3N227 : Covered ⟨⟨3,4⟩,⟨(5035/2),5000⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

end Borcea.OuterPositive
