import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band17 : Covered ⟨⟨(7/25),(33/100)⟩,⟨(3/5),(9/10)⟩,⟨(57859/500),(381151/1000)⟩⟩ (369/500) (15/4) (16/25) :=
  single ⟨⟨(7/25),(33/100)⟩,⟨(3/5),(9/10)⟩,⟨(57859/500),(381151/1000)⟩⟩ (369/500) (15/4) (16/25) 128 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
