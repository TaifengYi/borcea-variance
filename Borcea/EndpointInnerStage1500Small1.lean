import Borcea.EndpointInnerStageOrdinaryCover

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem stage1500Small1 : OrdinaryCovered ⟨⟨0.11,0.12⟩,⟨(1/6),0.9⟩,⟨18.15,28.8⟩⟩ 0.985 (17/5) 1500 :=
  (ordinaryMass _ _ _ 23.475 _ _ _ _
    (ordinaryMass _ _ _ 20.8125 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 19.48125 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨18.15,19.48125⟩⟩ 0.985 (17/5) 1500 ⟨192,107,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨18.15,19.48125⟩⟩ 0.985 (17/5) 1500 ⟨24,13,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 20.14688 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨19.48125,20.14688⟩⟩ 0.985 (17/5) 1500 ⟨64,38,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨20.14688,20.8125⟩⟩ 0.985 (17/5) 1500 ⟨64,40,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨19.48125,20.8125⟩⟩ 0.985 (17/5) 1500 ⟨24,14,0.075⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨18.15,20.8125⟩⟩ 0.985 (17/5) 1500 ⟨24,14,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨18.15,20.8125⟩⟩ 0.985 (17/5) 1500 ⟨16,11,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 22.14375 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨20.8125,22.14375⟩⟩ 0.985 (17/5) 1500 ⟨256,171,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨20.8125,22.14375⟩⟩ 0.985 (17/5) 1500 ⟨24,15,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨22.14375,23.475⟩⟩ 0.985 (17/5) 1500 ⟨96,69,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨22.14375,23.475⟩⟩ 0.985 (17/5) 1500 ⟨24,16,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨20.8125,23.475⟩⟩ 0.985 (17/5) 1500 ⟨24,16,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨20.8125,23.475⟩⟩ 0.985 (17/5) 1500 ⟨16,11,0.05⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 26.1375 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 24.80625 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨23.475,24.80625⟩⟩ 0.985 (17/5) 1500 ⟨48,37,0.06⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨24.80625,26.1375⟩⟩ 0.985 (17/5) 1500 ⟨32,26,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨23.475,26.1375⟩⟩ 0.985 (17/5) 1500 ⟨32,23,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨23.475,26.1375⟩⟩ 0.985 (17/5) 1500 ⟨24,16,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨23.475,26.1375⟩⟩ 0.985 (17/5) 1500 ⟨16,12,0.04⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨26.1375,28.8⟩⟩ 0.985 (17/5) 1500 ⟨48,41,0.06⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨26.1375,28.8⟩⟩ 0.985 (17/5) 1500 ⟨24,18,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨26.1375,28.8⟩⟩ 0.985 (17/5) 1500 ⟨16,11,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨26.1375,28.8⟩⟩ 0.985 (17/5) 1500 ⟨16,12,0.04⟩ (by decide +kernel)))))

end Borcea.InnerSignedAnnulus
