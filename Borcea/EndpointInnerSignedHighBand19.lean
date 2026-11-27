import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band19 : Covered ⟨⟨(33/100),(19/50)⟩,⟨(3/5),(9/10)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (15/4) (591/1000) :=
  cutMass _ _ _ (666137/2000) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(3/5),(9/10)⟩,⟨(20092/125),(666137/2000)⟩⟩ (369/500) (15/4) (591/1000) 128 (by decide +kernel))
    (single ⟨⟨(33/100),(19/50)⟩,⟨(3/5),(9/10)⟩,⟨(666137/2000),(505401/1000)⟩⟩ (369/500) (15/4) (591/1000) 64 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High
