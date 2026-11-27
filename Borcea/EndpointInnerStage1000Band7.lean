import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(3888/125),(5416/125)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (24/25) (17/5) 64 12 = 190832 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=190832) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (24/25) (17/5) 64 24 = 311750 :=
  section_step (off:=12) (len:=12) (v:=190832) (w:=120918) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (24/25) (17/5) 64 36 = 393267 :=
  section_step (off:=24) (len:=12) (v:=311750) (w:=81517) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (24/25) (17/5) 64 48 = 482731 :=
  section_step (off:=36) (len:=12) (v:=393267) (w:=89464) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (24/25) (17/5) 64 60 = 655347 :=
  section_step (off:=48) (len:=12) (v:=482731) (w:=172616) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (24/25) (17/5) 64 64 = 764198 :=
  section_step (off:=60) (len:=4) (v:=655347) (w:=108851) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (24/25) (17/5) (773/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

theorem stage1000Band7 : Covered ⟨⟨(9/50),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(3888/125),80⟩⟩ (24/25) (17/5) (773/1000) :=
  cutMass _ _ _ (6944/125) _ _ _ _
    (cutMass _ _ _ (5416/125) _ _ _ _
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(3888/125),(5416/125)⟩⟩ (24/25) (17/5) (773/1000) 64 stageReceipt1)
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(5416/125),(6944/125)⟩⟩ (24/25) (17/5) (773/1000) 32 (by decide +kernel)))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/2),(9/10)⟩,⟨(6944/125),80⟩⟩ (24/25) (17/5) (773/1000) 32 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High

