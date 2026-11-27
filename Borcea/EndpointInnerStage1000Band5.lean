import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(4951/200),(47617/1600)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (967/1000) (17/5) 64 12 = 169431 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=169431) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (967/1000) (17/5) 64 24 = 316294 :=
  section_step (off:=12) (len:=12) (v:=169431) (w:=146863) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (967/1000) (17/5) 64 36 = 419598 :=
  section_step (off:=24) (len:=12) (v:=316294) (w:=103304) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (967/1000) (17/5) 64 48 = 521394 :=
  section_step (off:=36) (len:=12) (v:=419598) (w:=101796) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (967/1000) (17/5) 64 60 = 671453 :=
  section_step (off:=48) (len:=12) (v:=521394) (w:=150059) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (967/1000) (17/5) 64 64 = 747759 :=
  section_step (off:=60) (len:=4) (v:=671453) (w:=76306) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (967/1000) (17/5) (789/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

theorem stage1000Band5 : Covered ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(4951/200),(324/5)⟩⟩ (967/1000) (17/5) (789/1000) :=
  cutMass _ _ _ (17911/400) _ _ _ _
    (cutMass _ _ _ (27813/800) _ _ _ _
    (cutMass _ _ _ (47617/1600) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(4951/200),(47617/1600)⟩⟩ (967/1000) (17/5) (789/1000) 64 stageReceipt1)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(47617/1600),(27813/800)⟩⟩ (967/1000) (17/5) (789/1000) 32 (by decide +kernel)))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(27813/800),(17911/400)⟩⟩ (967/1000) (17/5) (789/1000) 32 (by decide +kernel)))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/2),(9/10)⟩,⟨(17911/400),(324/5)⟩⟩ (967/1000) (17/5) (789/1000) 32 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High

