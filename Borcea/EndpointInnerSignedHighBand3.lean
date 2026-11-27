import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band3 : Covered ⟨⟨(11/100),(3/25)⟩,⟨(3/5),(9/10)⟩,⟨(23837/1000),(252/5)⟩⟩ (197/200) (15/4) (851/1000) :=
  single ⟨⟨(11/100),(3/25)⟩,⟨(3/5),(9/10)⟩,⟨(23837/1000),(252/5)⟩⟩ (197/200) (15/4) (851/1000) 64 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
