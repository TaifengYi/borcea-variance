import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem stage1500Band5 : Covered ⟨⟨(13/100),(7/50)⟩,⟨(1/2),(9/10)⟩,⟨(24843/1000),(196/5)⟩⟩ (49/50) (17/5) (411/500) :=
  cutMass _ _ _ (64043/2000) _ _ _ _
    (single ⟨⟨(13/100),(7/50)⟩,⟨(1/2),(9/10)⟩,⟨(24843/1000),(64043/2000)⟩⟩ (49/50) (17/5) (411/500) 64 (by decide +kernel))
    (single ⟨⟨(13/100),(7/50)⟩,⟨(1/2),(9/10)⟩,⟨(64043/2000),(196/5)⟩⟩ (49/50) (17/5) (411/500) 32 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High

