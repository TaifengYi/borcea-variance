import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band14 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(3/5)⟩,⟨(85017/1000),(274401/1000)⟩⟩ (369/500) (15/4) (177/200) :=
  cutRatio _ _ _ (383333/1000000) _ _ _ _
    (cutMass _ _ _ (179709/1000) _ _ _ _
    (cutMass _ _ _ (132363/1000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(383333/1000000)⟩,⟨(85017/1000),(132363/1000)⟩⟩ (369/500) (15/4) (177/200) 256 (by decide +kernel))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(383333/1000000)⟩,⟨(132363/1000),(179709/1000)⟩⟩ (369/500) (15/4) (177/200) 32 (by decide +kernel)))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(383333/1000000)⟩,⟨(179709/1000),(274401/1000)⟩⟩ (369/500) (15/4) (177/200) 32 (by decide +kernel)))
    (cutMass _ _ _ (179709/1000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(383333/1000000),(3/5)⟩,⟨(85017/1000),(179709/1000)⟩⟩ (369/500) (15/4) (177/200) 128 (by decide +kernel))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(383333/1000000),(3/5)⟩,⟨(179709/1000),(274401/1000)⟩⟩ (369/500) (15/4) (177/200) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High
