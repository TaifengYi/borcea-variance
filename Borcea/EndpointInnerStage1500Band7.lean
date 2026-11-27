import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem stage1500Band7 : Covered ⟨⟨(7/50),(3/20)⟩,⟨(1/2),(9/10)⟩,⟨(28723/1000),45⟩⟩ (977/1000) (17/5) (407/500) :=
  single ⟨⟨(7/50),(3/20)⟩,⟨(1/2),(9/10)⟩,⟨(28723/1000),45⟩⟩ (977/1000) (17/5) (407/500) 128 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High

