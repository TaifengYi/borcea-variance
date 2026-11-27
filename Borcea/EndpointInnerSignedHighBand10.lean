import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band10 : Covered ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(3/5)⟩,⟨(6936/125),140⟩⟩ (24/25) (15/4) (177/200) :=
  cutRatio _ _ _ (383333/1000000) _ _ _ _
    (cutMass _ _ _ (12218/125) _ _ _ _
    (cutMass _ _ _ (9577/125) _ _ _ _
    (single ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(383333/1000000)⟩,⟨(6936/125),(9577/125)⟩⟩ (24/25) (15/4) (177/200) 64 (by decide +kernel))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(383333/1000000)⟩,⟨(9577/125),(12218/125)⟩⟩ (24/25) (15/4) (177/200) 16 (by decide +kernel)))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(383333/1000000)⟩,⟨(12218/125),140⟩⟩ (24/25) (15/4) (177/200) 16 (by decide +kernel)))
    (cutMass _ _ _ (12218/125) _ _ _ _
    (single ⟨⟨(17/100),(1/5)⟩,⟨(383333/1000000),(3/5)⟩,⟨(6936/125),(12218/125)⟩⟩ (24/25) (15/4) (177/200) 64 (by decide +kernel))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(383333/1000000),(3/5)⟩,⟨(12218/125),140⟩⟩ (24/25) (15/4) (177/200) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High
