import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem stage1500Band12 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(1/2)⟩,⟨(56519/1000),(576/5)⟩⟩ (471/500) (17/5) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (171719/2000) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(56519/1000),(171719/2000)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(171719/2000),(576/5)⟩⟩ (471/500) (17/5) (933/1000) 16 (by decide +kernel)))
    (cutMass _ _ _ (171719/2000) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(56519/1000),(171719/2000)⟩⟩ (471/500) (17/5) (933/1000) 64 (by decide +kernel))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(56519/1000),(171719/2000)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(171719/2000),(576/5)⟩⟩ (471/500) (17/5) (933/1000) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High

