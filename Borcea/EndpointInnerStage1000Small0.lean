import Borcea.EndpointInnerStageOrdinaryCover

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem stage1000Small0 : OrdinaryCovered ⟨⟨0.105,0.11⟩,⟨(1/6),0.9⟩,⟨11.025,18.15⟩⟩ 0.987 (17/5) 1000 :=
  (ordinaryMass _ _ _ 14.5875 _ _ _ _
    (ordinaryMass _ _ _ 12.80625 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.9⟩,⟨11.025,12.80625⟩⟩ 0.987 (17/5) 1000 ⟨16,5,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.9⟩,⟨12.80625,14.5875⟩⟩ 0.987 (17/5) 1000 ⟨24,10,0.075⟩ (by decide +kernel)))
    (ordinaryMass _ _ _ 16.36875 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨14.5875,16.36875⟩⟩ 0.987 (17/5) 1000 ⟨96,44,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.35,0.533333⟩,⟨14.5875,16.36875⟩⟩ 0.987 (17/5) 1000 ⟨16,8,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.533333,0.9⟩,⟨14.5875,16.36875⟩⟩ 0.987 (17/5) 1000 ⟨16,9,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 17.25937 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨16.36875,17.25937⟩⟩ 0.987 (17/5) 1000 ⟨48,24,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨17.25937,18.15⟩⟩ 0.987 (17/5) 1000 ⟨64,34,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.35,0.533333⟩,⟨16.36875,18.15⟩⟩ 0.987 (17/5) 1000 ⟨16,8,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.533333,0.9⟩,⟨16.36875,18.15⟩⟩ 0.987 (17/5) 1000 ⟨16,10,0.06⟩ (by decide +kernel)))))

end Borcea.InnerSignedAnnulus
