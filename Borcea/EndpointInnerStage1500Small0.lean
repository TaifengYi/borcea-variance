import Borcea.EndpointInnerStageOrdinaryCover

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem stage1500Small0 : OrdinaryCovered ⟨⟨0.105,0.11⟩,⟨(1/6),0.9⟩,⟨16.537,24.2⟩⟩ 0.987 (17/5) 1500 :=
  (ordinaryMass _ _ _ 20.3685 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 18.45275 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 17.49488 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨16.537,17.49488⟩⟩ 0.987 (17/5) 1500 ⟨32,16,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨17.49488,18.45275⟩⟩ 0.987 (17/5) 1500 ⟨64,34,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.35,0.533333⟩,⟨16.537,18.45275⟩⟩ 0.987 (17/5) 1500 ⟨16,8,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 19.41063 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨18.45275,19.41063⟩⟩ 0.987 (17/5) 1500 ⟨128,72,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨19.41063,20.3685⟩⟩ 0.987 (17/5) 1500 ⟨192,113,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.35,0.533333⟩,⟨18.45275,20.3685⟩⟩ 0.987 (17/5) 1500 ⟨16,9,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.533333,0.9⟩,⟨16.537,20.3685⟩⟩ 0.987 (17/5) 1500 ⟨16,10,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 22.28425 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 21.32638 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨20.3685,21.32638⟩⟩ 0.987 (17/5) 1500 ⟨192,118,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.35⟩,⟨21.32638,22.28425⟩⟩ 0.987 (17/5) 1500 ⟨128,81,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.35,0.533333⟩,⟨20.3685,22.28425⟩⟩ 0.987 (17/5) 1500 ⟨16,10,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨(1/6),0.258333⟩,⟨22.28425,24.2⟩⟩ 0.987 (17/5) 1500 ⟨96,68,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.258333,0.35⟩,⟨22.28425,24.2⟩⟩ 0.987 (17/5) 1500 ⟨24,16,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.35,0.533333⟩,⟨22.28425,24.2⟩⟩ 0.987 (17/5) 1500 ⟨16,10,0.05⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.105,0.11⟩,⟨0.533333,0.9⟩,⟨20.3685,24.2⟩⟩ 0.987 (17/5) 1500 ⟨16,11,0.05⟩ (by decide +kernel))))

end Borcea.InnerSignedAnnulus
