import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(56519/1000),(576/5)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (471/500) (17/5) 128 12 = 130508 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=130508) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (471/500) (17/5) 128 24 = 191122 :=
  section_step (off:=12) (len:=12) (v:=130508) (w:=60614) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (471/500) (17/5) 128 36 = 211364 :=
  section_step (off:=24) (len:=12) (v:=191122) (w:=20242) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (471/500) (17/5) 128 48 = 221169 :=
  section_step (off:=36) (len:=12) (v:=211364) (w:=9805) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (471/500) (17/5) 128 60 = 229046 :=
  section_step (off:=48) (len:=12) (v:=221169) (w:=7877) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (471/500) (17/5) 128 72 = 237200 :=
  section_step (off:=60) (len:=12) (v:=229046) (w:=8154) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (471/500) (17/5) 128 84 = 247893 :=
  section_step (off:=72) (len:=12) (v:=237200) (w:=10693) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (471/500) (17/5) 128 96 = 266866 :=
  section_step (off:=84) (len:=12) (v:=247893) (w:=18973) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (471/500) (17/5) 128 108 = 310897 :=
  section_step (off:=96) (len:=12) (v:=266866) (w:=44031) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (471/500) (17/5) 128 120 = 439758 :=
  section_step (off:=108) (len:=12) (v:=310897) (w:=128861) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (471/500) (17/5) 128 128 = 673836 :=
  section_step (off:=120) (len:=8) (v:=439758) (w:=234078) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (471/500) (17/5) (371/500) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

theorem stage1500Band13 : Covered ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(56519/1000),(576/5)⟩⟩ (471/500) (17/5) (371/500) :=
  single ⟨⟨(1/5),(6/25)⟩,⟨(1/2),(9/10)⟩,⟨(56519/1000),(576/5)⟩⟩ (471/500) (17/5) (371/500) 128 stageReceipt1

end Borcea.InnerSignedAnnulus.High

