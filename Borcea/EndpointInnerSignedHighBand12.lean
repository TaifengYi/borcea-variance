import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band12 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(3/5)⟩,⟨(1884/25),(1008/5)⟩⟩ (471/500) (15/4) (177/200) :=
  cutRatio _ _ _ (383333/1000000) _ _ _ _
    (cutMass _ _ _ (3462/25) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(383333/1000000)⟩,⟨(1884/25),(3462/25)⟩⟩ (471/500) (15/4) (177/200) 64 (by decide +kernel))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(383333/1000000)⟩,⟨(3462/25),(1008/5)⟩⟩ (471/500) (15/4) (177/200) 16 (by decide +kernel)))
    (cutMass _ _ _ (3462/25) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(383333/1000000),(3/5)⟩,⟨(1884/25),(3462/25)⟩⟩ (471/500) (15/4) (177/200) 64 (by decide +kernel))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(383333/1000000),(3/5)⟩,⟨(3462/25),(1008/5)⟩⟩ (471/500) (15/4) (177/200) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High
