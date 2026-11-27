import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band1 : Covered ⟨⟨(21/200),(11/100)⟩,⟨(3/5),(9/10)⟩,⟨(21763/1000),(847/20)⟩⟩ (987/1000) (15/4) (861/1000) :=
  single ⟨⟨(21/200),(11/100)⟩,⟨(3/5),(9/10)⟩,⟨(21763/1000),(847/20)⟩⟩ (987/1000) (15/4) (861/1000) 32 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
