import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band5 : Covered ⟨⟨(3/25),(27/200)⟩,⟨(3/5),(9/10)⟩,⟨(7063/250),(15947/250)⟩⟩ (981/1000) (15/4) (209/250) :=
  single ⟨⟨(3/25),(27/200)⟩,⟨(3/5),(9/10)⟩,⟨(7063/250),(15947/250)⟩⟩ (981/1000) (15/4) (209/250) 32 (by decide +kernel)

end Borcea.InnerSignedAnnulus.High
