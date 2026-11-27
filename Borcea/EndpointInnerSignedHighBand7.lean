import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band7 : Covered ⟨⟨(27/200),(3/20)⟩,⟨(3/5),(9/10)⟩,⟨(35611/1000),(315/4)⟩⟩ (977/1000) (15/4) (821/1000) :=
  single ⟨⟨(27/200),(3/20)⟩,⟨(3/5),(9/10)⟩,⟨(35611/1000),(315/4)⟩⟩ (977/1000) (15/4) (821/1000) 32 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
