import Borcea.EndpointInnerSignedHighGrid

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

theorem band8 : Covered ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(3/5)⟩,⟨(8739/200),(2023/20)⟩⟩ (971/1000) (15/4) (177/200) :=
  cutRatio _ _ _ (383333/1000000) _ _ _ _
    (cutMass _ _ _ (28969/400) _ _ _ _
    (cutMass _ _ _ (46447/800) _ _ _ _
    (cutRatio _ _ _ (11/40) _ _ _ _
    (single ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(11/40)⟩,⟨(8739/200),(46447/800)⟩⟩ (971/1000) (15/4) (177/200) 32 (by decide +kernel))
    (single ⟨⟨(3/20),(17/100)⟩,⟨(11/40),(383333/1000000)⟩,⟨(8739/200),(46447/800)⟩⟩ (971/1000) (15/4) (177/200) 16 (by decide +kernel)))
    (single ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(383333/1000000)⟩,⟨(46447/800),(28969/400)⟩⟩ (971/1000) (15/4) (177/200) 32 (by decide +kernel)))
    (single ⟨⟨(3/20),(17/100)⟩,⟨(1/6),(383333/1000000)⟩,⟨(28969/400),(2023/20)⟩⟩ (971/1000) (15/4) (177/200) 16 (by decide +kernel)))
    (cutMass _ _ _ (28969/400) _ _ _ _
    (single ⟨⟨(3/20),(17/100)⟩,⟨(383333/1000000),(3/5)⟩,⟨(8739/200),(28969/400)⟩⟩ (971/1000) (15/4) (177/200) 64 (by decide +kernel))
    (single ⟨⟨(3/20),(17/100)⟩,⟨(383333/1000000),(3/5)⟩,⟨(28969/400),(2023/20)⟩⟩ (971/1000) (15/4) (177/200) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High
