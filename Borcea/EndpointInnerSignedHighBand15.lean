import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band15 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(3/5),(9/10)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (15/4) (691/1000) :=
  single ⟨⟨(6/25),(7/25)⟩,⟨(3/5),(9/10)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (15/4) (691/1000) 64 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
