import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band13 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(3/5),(9/10)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (15/4) (731/1000) :=
  single ⟨⟨(1/5),(6/25)⟩,⟨(3/5),(9/10)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (15/4) (731/1000) 32 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
