import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(57859/1000),(609813/8000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 64 12 = 135584 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=135584) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 64 24 = 155268 :=
  section_step (off:=12) (len:=12) (v:=135584) (w:=19684) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 64 36 = 170547 :=
  section_step (off:=24) (len:=12) (v:=155268) (w:=15279) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 64 48 = 216964 :=
  section_step (off:=36) (len:=12) (v:=170547) (w:=46417) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 64 60 = 431862 :=
  section_step (off:=48) (len:=12) (v:=216964) (w:=214898) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 64 64 = 641473 :=
  section_step (off:=60) (len:=4) (v:=431862) (w:=209611) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (677/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(378377/4000),(262659/2000)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (369/500) (17/5) 64 12 = 98931 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=98931) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (369/500) (17/5) 64 24 = 100287 :=
  section_step (off:=12) (len:=12) (v:=98931) (w:=1356) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (369/500) (17/5) 64 36 = 100835 :=
  section_step (off:=24) (len:=12) (v:=100287) (w:=548) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (369/500) (17/5) 64 48 = 106921 :=
  section_step (off:=36) (len:=12) (v:=100835) (w:=6086) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (369/500) (17/5) 64 60 = 236388 :=
  section_step (off:=48) (len:=12) (v:=106921) (w:=129467) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (369/500) (17/5) 64 64 = 536828 :=
  section_step (off:=60) (len:=4) (v:=236388) (w:=300440) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (369/500) (17/5) (677/1000) 64 :=
  of_section stageReceipt3Part5 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(262659/2000),(1024/5)⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (369/500) (17/5) 64 12 = 89968 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=89968) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (369/500) (17/5) 64 24 = 90072 :=
  section_step (off:=12) (len:=12) (v:=89968) (w:=104) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (369/500) (17/5) 64 36 = 90095 :=
  section_step (off:=24) (len:=12) (v:=90072) (w:=23) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (369/500) (17/5) 64 48 = 90889 :=
  section_step (off:=36) (len:=12) (v:=90095) (w:=794) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (369/500) (17/5) 64 60 = 172250 :=
  section_step (off:=48) (len:=12) (v:=90889) (w:=81361) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (369/500) (17/5) 64 64 = 572357 :=
  section_step (off:=60) (len:=4) (v:=172250) (w:=400107) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (369/500) (17/5) (677/1000) 64 :=
  of_section stageReceipt4Part5 (by decide +kernel)

theorem stage1000Band13 : Covered ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(57859/1000),(1024/5)⟩⟩ (369/500) (17/5) (677/1000) :=
  cutMass _ _ _ (262659/2000) _ _ _ _
    (cutMass _ _ _ (378377/4000) _ _ _ _
    (cutMass _ _ _ (609813/8000) _ _ _ _
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(57859/1000),(609813/8000)⟩⟩ (369/500) (17/5) (677/1000) 64 stageReceipt1)
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(609813/8000),(378377/4000)⟩⟩ (369/500) (17/5) (677/1000) 32 (by decide +kernel)))
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(378377/4000),(262659/2000)⟩⟩ (369/500) (17/5) (677/1000) 64 stageReceipt3))
    (single ⟨⟨(7/25),(8/25)⟩,⟨(1/2),(9/10)⟩,⟨(262659/2000),(1024/5)⟩⟩ (369/500) (17/5) (677/1000) 64 stageReceipt4)

end Borcea.InnerSignedAnnulus.High

