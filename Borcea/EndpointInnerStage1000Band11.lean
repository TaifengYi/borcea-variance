import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(10627/250),(113589/2000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 64 12 = 164925 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=164925) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 64 24 = 222611 :=
  section_step (off:=12) (len:=12) (v:=164925) (w:=57686) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 64 36 = 268633 :=
  section_step (off:=24) (len:=12) (v:=222611) (w:=46022) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 64 48 = 341479 :=
  section_step (off:=36) (len:=12) (v:=268633) (w:=72846) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 64 60 = 544545 :=
  section_step (off:=48) (len:=12) (v:=341479) (w:=203066) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 64 64 = 698521 :=
  section_step (off:=60) (len:=4) (v:=544545) (w:=153976) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (71/100) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

theorem stage1000Band11 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(10627/250),(784/5)⟩⟩ (369/500) (17/5) (71/100) :=
  cutMass _ _ _ (49827/500) _ _ _ _
    (cutMass _ _ _ (71081/1000) _ _ _ _
    (cutMass _ _ _ (113589/2000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(10627/250),(113589/2000)⟩⟩ (369/500) (17/5) (71/100) 64 stageReceipt1)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(113589/2000),(71081/1000)⟩⟩ (369/500) (17/5) (71/100) 32 (by decide +kernel)))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(71081/1000),(49827/500)⟩⟩ (369/500) (17/5) (71/100) 32 (by decide +kernel)))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(49827/500),(784/5)⟩⟩ (369/500) (17/5) (71/100) 32 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High

