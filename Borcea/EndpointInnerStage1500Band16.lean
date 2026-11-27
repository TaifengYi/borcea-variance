import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(333333/1000000)⟩,⟨(21697/250),(76147/500)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (9/2) 64 12 = 607175 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=607175) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (9/2) 64 24 = 741038 :=
  section_step (off:=12) (len:=12) (v:=607175) (w:=133863) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (9/2) 64 36 = 747822 :=
  section_step (off:=24) (len:=12) (v:=741038) (w:=6784) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (9/2) 64 48 = 749039 :=
  section_step (off:=36) (len:=12) (v:=747822) (w:=1217) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (9/2) 64 60 = 760642 :=
  section_step (off:=48) (len:=12) (v:=749039) (w:=11603) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (9/2) 64 64 = 828246 :=
  section_step (off:=60) (len:=4) (v:=760642) (w:=67604) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(33/100)⟩,⟨(333333/1000000),(1/2)⟩,⟨(21697/250),(76147/500)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (369/500) (9/2) 128 12 = 166692 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=166692) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (369/500) (9/2) 128 24 = 235599 :=
  section_step (off:=12) (len:=12) (v:=166692) (w:=68907) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (369/500) (9/2) 128 36 = 253206 :=
  section_step (off:=24) (len:=12) (v:=235599) (w:=17607) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (369/500) (9/2) 128 48 = 258487 :=
  section_step (off:=36) (len:=12) (v:=253206) (w:=5281) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (369/500) (9/2) 128 60 = 260506 :=
  section_step (off:=48) (len:=12) (v:=258487) (w:=2019) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (369/500) (9/2) 128 72 = 262126 :=
  section_step (off:=60) (len:=12) (v:=260506) (w:=1620) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3Part6 : prefixAmount stageRow3 (369/500) (9/2) 128 84 = 268844 :=
  section_step (off:=72) (len:=12) (v:=262126) (w:=6718) stageReceipt3Part5 (by decide +kernel)

private theorem stageReceipt3Part7 : prefixAmount stageRow3 (369/500) (9/2) 128 96 = 328506 :=
  section_step (off:=84) (len:=12) (v:=268844) (w:=59662) stageReceipt3Part6 (by decide +kernel)

private theorem stageReceipt3Part8 : prefixAmount stageRow3 (369/500) (9/2) 128 108 = 483647 :=
  section_step (off:=96) (len:=12) (v:=328506) (w:=155141) stageReceipt3Part7 (by decide +kernel)

private theorem stageReceipt3Part9 : prefixAmount stageRow3 (369/500) (9/2) 128 120 = 702983 :=
  section_step (off:=108) (len:=12) (v:=483647) (w:=219336) stageReceipt3Part8 (by decide +kernel)

private theorem stageReceipt3Part10 : prefixAmount stageRow3 (369/500) (9/2) 128 128 = 871540 :=
  section_step (off:=120) (len:=8) (v:=702983) (w:=168557) stageReceipt3Part9 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (369/500) (9/2) (933/1000) 128 :=
  of_section stageReceipt3Part10 (by decide +kernel)

theorem stage1500Band16 : Covered ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(1/2)⟩,⟨(21697/250),(1089/5)⟩⟩ (369/500) (9/2) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (76147/500) _ _ _ _
    (single ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(333333/1000000)⟩,⟨(21697/250),(76147/500)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt1)
    (single ⟨⟨(7/25),(33/100)⟩,⟨(1/6),(333333/1000000)⟩,⟨(76147/500),(1089/5)⟩⟩ (369/500) (9/2) (933/1000) 16 (by decide +kernel)))
    (cutMass _ _ _ (76147/500) _ _ _ _
    (single ⟨⟨(7/25),(33/100)⟩,⟨(333333/1000000),(1/2)⟩,⟨(21697/250),(76147/500)⟩⟩ (369/500) (9/2) (933/1000) 128 stageReceipt3)
    (single ⟨⟨(7/25),(33/100)⟩,⟨(333333/1000000),(1/2)⟩,⟨(76147/500),(1089/5)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))

end Borcea.InnerSignedAnnulus.High

