import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem stage1500Band11 : Covered ⟨⟨(17/100),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(5202/125),80⟩⟩ (24/25) (17/5) (773/1000) :=
  single ⟨⟨(17/100),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(5202/125),80⟩⟩ (24/25) (17/5) (773/1000) 128 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High

