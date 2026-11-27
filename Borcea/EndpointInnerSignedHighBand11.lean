import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band11 : Covered ⟨⟨(17/100),(1/5)⟩,⟨(3/5),(9/10)⟩,⟨(6936/125),140⟩⟩ (24/25) (15/4) (771/1000) :=
  single ⟨⟨(17/100),(1/5)⟩,⟨(3/5),(9/10)⟩,⟨(6936/125),140⟩⟩ (24/25) (15/4) (771/1000) 32 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
