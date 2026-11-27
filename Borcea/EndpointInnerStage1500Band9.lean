import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem stage1500Band9 : Covered ⟨⟨(3/20),(17/100)⟩,⟨(1/2),(9/10)⟩,⟨(32771/1000),(57801/1000)⟩⟩ (971/1000) (17/5) (797/1000) :=
  single ⟨⟨(3/20),(17/100)⟩,⟨(1/2),(9/10)⟩,⟨(32771/1000),(57801/1000)⟩⟩ (971/1000) (17/5) (797/1000) 256 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High

