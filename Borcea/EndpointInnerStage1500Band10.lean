import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem stage1500Band10 : Covered ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(1/2)⟩,⟨(5202/125),80⟩⟩ (24/25) (17/5) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (7601/125) _ _ _ _
    (cutMass _ _ _ (12803/250) _ _ _ _
    (single ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(333333/1000000)⟩,⟨(5202/125),(12803/250)⟩⟩ (24/25) (17/5) (933/1000) 32 (by decide +kernel))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(333333/1000000)⟩,⟨(12803/250),(7601/125)⟩⟩ (24/25) (17/5) (933/1000) 16 (by decide +kernel)))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(1/6),(333333/1000000)⟩,⟨(7601/125),80⟩⟩ (24/25) (17/5) (933/1000) 16 (by decide +kernel)))
    (cutMass _ _ _ (7601/125) _ _ _ _
    (cutMass _ _ _ (12803/250) _ _ _ _
    (single ⟨⟨(17/100),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(5202/125),(12803/250)⟩⟩ (24/25) (17/5) (933/1000) 128 (by decide +kernel))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(12803/250),(7601/125)⟩⟩ (24/25) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(17/100),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(7601/125),80⟩⟩ (24/25) (17/5) (933/1000) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High

