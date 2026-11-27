import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem band18 : Covered ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(3/5)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (11/2) (177/200) :=
  cutRatio _ _ _ (383333/1000000) _ _ _ _
    (cutRatio _ _ _ (11/40) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(11/40)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (11/2) (177/200) 64 (by decide +kernel))
    (cutRatio _ _ _ (329167/1000000) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(11/40),(329167/1000000)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (11/2) (177/200) 64 (by decide +kernel))
    (single ⟨⟨(33/100),(19/50)⟩,⟨(329167/1000000),(383333/1000000)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (11/2) (177/200) 128 (by decide +kernel))))
    (single ⟨⟨(33/100),(19/50)⟩,⟨(383333/1000000),(3/5)⟩,⟨(20092/125),(505401/1000)⟩⟩ (369/500) (11/2) (177/200) 128 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High
