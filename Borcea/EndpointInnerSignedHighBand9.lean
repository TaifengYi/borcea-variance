import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band9 : Covered ⟨⟨(3/20),(17/100)⟩,⟨(3/5),(9/10)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (15/4) (4/5) :=
  single ⟨⟨(3/20),(17/100)⟩,⟨(3/5),(9/10)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (15/4) (4/5) 32 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
