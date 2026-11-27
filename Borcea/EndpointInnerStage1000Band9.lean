import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(942/25),(2853/50)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (471/500) (17/5) 128 12 = 98087 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=98087) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (471/500) (17/5) 128 24 = 184073 :=
  section_step (off:=12) (len:=12) (v:=98087) (w:=85986) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (471/500) (17/5) 128 36 = 234233 :=
  section_step (off:=24) (len:=12) (v:=184073) (w:=50160) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (471/500) (17/5) 128 48 = 269455 :=
  section_step (off:=36) (len:=12) (v:=234233) (w:=35222) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (471/500) (17/5) 128 60 = 300265 :=
  section_step (off:=48) (len:=12) (v:=269455) (w:=30810) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (471/500) (17/5) 128 72 = 329068 :=
  section_step (off:=60) (len:=12) (v:=300265) (w:=28803) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (471/500) (17/5) 128 84 = 361407 :=
  section_step (off:=72) (len:=12) (v:=329068) (w:=32339) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (471/500) (17/5) 128 96 = 404534 :=
  section_step (off:=84) (len:=12) (v:=361407) (w:=43127) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (471/500) (17/5) 128 108 = 471473 :=
  section_step (off:=96) (len:=12) (v:=404534) (w:=66939) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (471/500) (17/5) 128 120 = 589734 :=
  section_step (off:=108) (len:=12) (v:=471473) (w:=118261) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (471/500) (17/5) 128 128 = 725423 :=
  section_step (off:=120) (len:=8) (v:=589734) (w:=135689) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (471/500) (17/5) (371/500) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

theorem stage1000Band9 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(942/25),(576/5)⟩⟩ (471/500) (17/5) (371/500) :=
  cutMass _ _ _ (1911/25) _ _ _ _
    (cutMass _ _ _ (2853/50) _ _ _ _
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(942/25),(2853/50)⟩⟩ (471/500) (17/5) (371/500) 128 stageReceipt1)
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(2853/50),(1911/25)⟩⟩ (471/500) (17/5) (371/500) 32 (by decide +kernel)))
    (single ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(1911/25),(576/5)⟩⟩ (471/500) (17/5) (371/500) 32 (by decide +kernel))

end Borcea.InnerSignedAnnulus.High

