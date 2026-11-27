import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(63763/1000),(220563/2000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 64 12 = 165361 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=165361) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 64 24 = 181640 :=
  section_step (off:=12) (len:=12) (v:=165361) (w:=16279) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 64 36 = 191095 :=
  section_step (off:=24) (len:=12) (v:=181640) (w:=9455) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 64 48 = 217533 :=
  section_step (off:=36) (len:=12) (v:=191095) (w:=26438) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 64 60 = 403403 :=
  section_step (off:=48) (len:=12) (v:=217533) (w:=185870) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 64 64 = 665349 :=
  section_step (off:=60) (len:=4) (v:=403403) (w:=261946) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (71/100) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

theorem stage1500Band15 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(63763/1000),(784/5)⟩⟩ (369/500) (17/5) (71/100) :=
  cutMass _ _ _ (220563/2000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(63763/1000),(220563/2000)⟩⟩ (369/500) (17/5) (71/100) 64 stageReceipt1)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/2),(9/10)⟩,⟨(220563/2000),(784/5)⟩⟩ (369/500) (17/5) (71/100) 32 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High

