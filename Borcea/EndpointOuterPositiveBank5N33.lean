import Borcea.EndpointOuterPositiveData

namespace Borcea.OuterPositive

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem outerPositive5N2242 : Covered ⟨⟨5,6⟩,⟨(5105/4),(5035/2)⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

theorem outerPositive5N2244 : Covered ⟨⟨5,6⟩,⟨(5035/2),5000⟩,⟨0,(17/400)⟩,⟨0,(23/100)⟩⟩ :=
  single _ ⟨(1/4),(707107/10000),(6519203/10000)⟩ (by decide +kernel)

theorem outerPositive5N2245 : Covered ⟨⟨5,6⟩,⟨(5035/2),5000⟩,⟨(17/400),(17/200)⟩,⟨0,(23/100)⟩⟩ :=
  empty _ (by decide +kernel)

end Borcea.OuterPositive
