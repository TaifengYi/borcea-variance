import Borcea.EndpointInnerStageOrdinaryCover
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨16.85,18.0375⟩⟩

private theorem stageReceipt8Part0 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 12 = 4771 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=4771) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 24 = 18273 :=
  section_step (off:=12) (len:=12) (v:=4771) (w:=13502) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 36 = 39346 :=
  section_step (off:=24) (len:=12) (v:=18273) (w:=21073) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 48 = 66882 :=
  section_step (off:=36) (len:=12) (v:=39346) (w:=27536) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 60 = 99831 :=
  section_step (off:=48) (len:=12) (v:=66882) (w:=32949) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 72 = 137207 :=
  section_step (off:=60) (len:=12) (v:=99831) (w:=37376) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8Part6 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 84 = 178087 :=
  section_step (off:=72) (len:=12) (v:=137207) (w:=40880) stageReceipt8Part5 (by decide +kernel)

private theorem stageReceipt8Part7 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 96 = 221621 :=
  section_step (off:=84) (len:=12) (v:=178087) (w:=43534) stageReceipt8Part6 (by decide +kernel)

private theorem stageReceipt8Part8 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 108 = 267026 :=
  section_step (off:=96) (len:=12) (v:=221621) (w:=45405) stageReceipt8Part7 (by decide +kernel)

private theorem stageReceipt8Part9 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 120 = 313594 :=
  section_step (off:=108) (len:=12) (v:=267026) (w:=46568) stageReceipt8Part8 (by decide +kernel)

private theorem stageReceipt8Part10 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 132 = 360687 :=
  section_step (off:=120) (len:=12) (v:=313594) (w:=47093) stageReceipt8Part9 (by decide +kernel)

private theorem stageReceipt8Part11 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 144 = 407741 :=
  section_step (off:=132) (len:=12) (v:=360687) (w:=47054) stageReceipt8Part10 (by decide +kernel)

private theorem stageReceipt8Part12 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 156 = 454259 :=
  section_step (off:=144) (len:=12) (v:=407741) (w:=46518) stageReceipt8Part11 (by decide +kernel)

private theorem stageReceipt8Part13 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 168 = 499811 :=
  section_step (off:=156) (len:=12) (v:=454259) (w:=45552) stageReceipt8Part12 (by decide +kernel)

private theorem stageReceipt8Part14 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 180 = 544041 :=
  section_step (off:=168) (len:=12) (v:=499811) (w:=44230) stageReceipt8Part13 (by decide +kernel)

private theorem stageReceipt8Part15 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 192 = 586645 :=
  section_step (off:=180) (len:=12) (v:=544041) (w:=42604) stageReceipt8Part14 (by decide +kernel)

private theorem stageReceipt8Part16 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 204 = 627384 :=
  section_step (off:=192) (len:=12) (v:=586645) (w:=40739) stageReceipt8Part15 (by decide +kernel)

private theorem stageReceipt8Part17 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 216 = 666070 :=
  section_step (off:=204) (len:=12) (v:=627384) (w:=38686) stageReceipt8Part16 (by decide +kernel)

private theorem stageReceipt8Part18 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 228 = 702568 :=
  section_step (off:=216) (len:=12) (v:=666070) (w:=36498) stageReceipt8Part17 (by decide +kernel)

private theorem stageReceipt8Part19 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 240 = 736790 :=
  section_step (off:=228) (len:=12) (v:=702568) (w:=34222) stageReceipt8Part18 (by decide +kernel)

private theorem stageReceipt8Part20 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 252 = 768683 :=
  section_step (off:=240) (len:=12) (v:=736790) (w:=31893) stageReceipt8Part19 (by decide +kernel)

private theorem stageReceipt8Part21 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 264 = 798476 :=
  section_step (off:=252) (len:=12) (v:=768683) (w:=29793) stageReceipt8Part20 (by decide +kernel)

private theorem stageReceipt8Part22 : prefixAmount (massRow stageRow8 0.985) 0.985 (17/5) 512 274 = 822279 :=
  section_step (off:=264) (len:=10) (v:=798476) (w:=23803) stageReceipt8Part21 (by decide +kernel)

private theorem stageReceipt8 : 0<stageRow8.mass.lo ∧ 0<stageRow8.ratio.lo ∧ ordinaryGood stageRow8 0.985 (17/5) 1000 ⟨512,274,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt8Part22]
  decide +kernel

private abbrev stageRow19 : Borcea.InnerRatioGrid.Row := ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨20.4125,21.6⟩⟩

private theorem stageReceipt19Part0 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 12 = 21563 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=21563) (by rfl) (by decide +kernel)

private theorem stageReceipt19Part1 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 24 = 77457 :=
  section_step (off:=12) (len:=12) (v:=21563) (w:=55894) stageReceipt19Part0 (by decide +kernel)

private theorem stageReceipt19Part2 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 36 = 155873 :=
  section_step (off:=24) (len:=12) (v:=77457) (w:=78416) stageReceipt19Part1 (by decide +kernel)

private theorem stageReceipt19Part3 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 48 = 246912 :=
  section_step (off:=36) (len:=12) (v:=155873) (w:=91039) stageReceipt19Part2 (by decide +kernel)

private theorem stageReceipt19Part4 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 60 = 342610 :=
  section_step (off:=48) (len:=12) (v:=246912) (w:=95698) stageReceipt19Part3 (by decide +kernel)

private theorem stageReceipt19Part5 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 72 = 436886 :=
  section_step (off:=60) (len:=12) (v:=342610) (w:=94276) stageReceipt19Part4 (by decide +kernel)

private theorem stageReceipt19Part6 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 84 = 525391 :=
  section_step (off:=72) (len:=12) (v:=436886) (w:=88505) stageReceipt19Part5 (by decide +kernel)

private theorem stageReceipt19Part7 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 96 = 605311 :=
  section_step (off:=84) (len:=12) (v:=525391) (w:=79920) stageReceipt19Part6 (by decide +kernel)

private theorem stageReceipt19Part8 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 108 = 675119 :=
  section_step (off:=96) (len:=12) (v:=605311) (w:=69808) stageReceipt19Part7 (by decide +kernel)

private theorem stageReceipt19Part9 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 120 = 734315 :=
  section_step (off:=108) (len:=12) (v:=675119) (w:=59196) stageReceipt19Part8 (by decide +kernel)

private theorem stageReceipt19Part10 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 132 = 783360 :=
  section_step (off:=120) (len:=12) (v:=734315) (w:=49045) stageReceipt19Part9 (by decide +kernel)

private theorem stageReceipt19Part11 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 144 = 825705 :=
  section_step (off:=132) (len:=12) (v:=783360) (w:=42345) stageReceipt19Part10 (by decide +kernel)

private theorem stageReceipt19Part12 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 156 = 862697 :=
  section_step (off:=144) (len:=12) (v:=825705) (w:=36992) stageReceipt19Part11 (by decide +kernel)

private theorem stageReceipt19Part13 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 168 = 894771 :=
  section_step (off:=156) (len:=12) (v:=862697) (w:=32074) stageReceipt19Part12 (by decide +kernel)

private theorem stageReceipt19Part14 : prefixAmount (massRow stageRow19 0.985) 0.985 (17/5) 256 169 = 897236 :=
  section_step (off:=168) (len:=1) (v:=894771) (w:=2465) stageReceipt19Part13 (by decide +kernel)

private theorem stageReceipt19 : 0<stageRow19.mass.lo ∧ 0<stageRow19.ratio.lo ∧ ordinaryGood stageRow19 0.985 (17/5) 1000 ⟨256,169,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt19Part14]
  decide +kernel

theorem stage1000Small1 : OrdinaryCovered ⟨⟨0.11,0.12⟩,⟨(1/6),0.9⟩,⟨12.1,21.6⟩⟩ 0.985 (17/5) 1000 :=
  (ordinaryMass _ _ _ 16.85 _ _ _ _
    (ordinaryMass _ _ _ 14.475 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.9⟩,⟨12.1,14.475⟩⟩ 0.985 (17/5) 1000 ⟨48,19,0.09⟩ (by decide +kernel))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 15.6625 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.35⟩,⟨14.475,15.6625⟩⟩ 0.985 (17/5) 1000 ⟨48,22,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨14.475,15.6625⟩⟩ 0.985 (17/5) 1000 ⟨16,8,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨15.6625,16.85⟩⟩ 0.985 (17/5) 1000 ⟨64,31,0.1⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨15.6625,16.85⟩⟩ 0.985 (17/5) 1000 ⟨16,8,0.09⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨15.6625,16.85⟩⟩ 0.985 (17/5) 1000 ⟨16,8,0.075⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨14.475,16.85⟩⟩ 0.985 (17/5) 1000 ⟨16,10,0.075⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 19.225 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 18.0375 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨16.85,18.0375⟩⟩ 0.985 (17/5) 1000 ⟨512,274,0.09⟩ stageReceipt8)
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨16.85,18.0375⟩⟩ 0.985 (17/5) 1000 ⟨24,13,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨16.85,18.0375⟩⟩ 0.985 (17/5) 1000 ⟨16,9,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 18.63125 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨18.0375,18.63125⟩⟩ 0.985 (17/5) 1000 ⟨64,36,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨18.63125,19.225⟩⟩ 0.985 (17/5) 1000 ⟨64,37,0.09⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨18.0375,19.225⟩⟩ 0.985 (17/5) 1000 ⟨24,14,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨18.0375,19.225⟩⟩ 0.985 (17/5) 1000 ⟨16,9,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨16.85,19.225⟩⟩ 0.985 (17/5) 1000 ⟨16,10,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 20.4125 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 19.81875 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨19.225,19.81875⟩⟩ 0.985 (17/5) 1000 ⟨64,38,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨19.81875,20.4125⟩⟩ 0.985 (17/5) 1000 ⟨64,40,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨19.225,20.4125⟩⟩ 0.985 (17/5) 1000 ⟨24,14,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨(1/6),0.258333⟩,⟨20.4125,21.6⟩⟩ 0.985 (17/5) 1000 ⟨256,169,0.075⟩ stageReceipt19)
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.258333,0.35⟩,⟨20.4125,21.6⟩⟩ 0.985 (17/5) 1000 ⟨24,15,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.35,0.533333⟩,⟨19.225,21.6⟩⟩ 0.985 (17/5) 1000 ⟨24,15,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.11,0.12⟩,⟨0.533333,0.9⟩,⟨19.225,21.6⟩⟩ 0.985 (17/5) 1000 ⟨16,11,0.05⟩ (by decide +kernel)))))

end Borcea.InnerSignedAnnulus
