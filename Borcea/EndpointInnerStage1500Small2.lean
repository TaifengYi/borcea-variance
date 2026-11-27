import Borcea.EndpointInnerStageOrdinaryCover

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem stage1500Small2 : OrdinaryCovered ⟨⟨0.12,0.13⟩,⟨(1/6),0.9⟩,⟨21.6,33.8⟩⟩ 0.983 (17/5) 1500 :=
  (ordinaryMass _ _ _ 27.7 _ _ _ _
    (ordinaryMass _ _ _ 24.65 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 23.125 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 22.3625 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨21.6,22.3625⟩⟩ 0.983 (17/5) 1500 ⟨96,67,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨22.3625,23.125⟩⟩ 0.983 (17/5) 1500 ⟨64,47,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨21.6,23.125⟩⟩ 0.983 (17/5) 1500 ⟨32,21,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨23.125,24.65⟩⟩ 0.983 (17/5) 1500 ⟨128,99,0.06⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨23.125,24.65⟩⟩ 0.983 (17/5) 1500 ⟨24,17,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨21.6,24.65⟩⟩ 0.983 (17/5) 1500 ⟨32,22,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨21.6,24.65⟩⟩ 0.983 (17/5) 1500 ⟨16,12,0.05⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 26.175 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨24.65,26.175⟩⟩ 0.983 (17/5) 1500 ⟨64,53,0.06⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨26.175,27.7⟩⟩ 0.983 (17/5) 1500 ⟨32,28,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨24.65,27.7⟩⟩ 0.983 (17/5) 1500 ⟨48,36,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨24.65,27.7⟩⟩ 0.983 (17/5) 1500 ⟨24,17,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨24.65,27.7⟩⟩ 0.983 (17/5) 1500 ⟨16,12,0.04⟩ (by decide +kernel))))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 30.75 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨27.7,30.75⟩⟩ 0.983 (17/5) 1500 ⟨48,43,0.05⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨27.7,30.75⟩⟩ 0.983 (17/5) 1500 ⟨24,19,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.35⟩,⟨30.75,33.8⟩⟩ 0.983 (17/5) 1500 ⟨48,40,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨27.7,33.8⟩⟩ 0.983 (17/5) 1500 ⟨48,37,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨27.7,33.8⟩⟩ 0.983 (17/5) 1500 ⟨16,13,0.04⟩ (by decide +kernel))))

end Borcea.InnerSignedAnnulus
