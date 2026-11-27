import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(33/100)⟩,⟨(1/2),(9/10)⟩,⟨(21697/250),(76147/500)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 128 12 = 96863 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=96863) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 128 24 = 112950 :=
  section_step (off:=12) (len:=12) (v:=96863) (w:=16087) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 128 36 = 115170 :=
  section_step (off:=24) (len:=12) (v:=112950) (w:=2220) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 128 48 = 115803 :=
  section_step (off:=36) (len:=12) (v:=115170) (w:=633) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 128 60 = 116262 :=
  section_step (off:=48) (len:=12) (v:=115803) (w:=459) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 128 72 = 117280 :=
  section_step (off:=60) (len:=12) (v:=116262) (w:=1018) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (17/5) 128 84 = 120589 :=
  section_step (off:=72) (len:=12) (v:=117280) (w:=3309) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (17/5) 128 96 = 129967 :=
  section_step (off:=84) (len:=12) (v:=120589) (w:=9378) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (17/5) 128 108 = 164506 :=
  section_step (off:=96) (len:=12) (v:=129967) (w:=34539) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (17/5) 128 120 = 313703 :=
  section_step (off:=108) (len:=12) (v:=164506) (w:=149197) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (17/5) 128 128 = 648660 :=
  section_step (off:=120) (len:=8) (v:=313703) (w:=334957) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (669/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/25),(33/100)⟩,⟨(1/2),(9/10)⟩,⟨(76147/500),(1089/5)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (369/500) (17/5) 64 12 = 76855 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=76855) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (369/500) (17/5) 64 24 = 76881 :=
  section_step (off:=12) (len:=12) (v:=76855) (w:=26) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (369/500) (17/5) 64 36 = 76893 :=
  section_step (off:=24) (len:=12) (v:=76881) (w:=12) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (369/500) (17/5) 64 48 = 77188 :=
  section_step (off:=36) (len:=12) (v:=76893) (w:=295) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (369/500) (17/5) 64 60 = 140715 :=
  section_step (off:=48) (len:=12) (v:=77188) (w:=63527) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (369/500) (17/5) 64 64 = 551044 :=
  section_step (off:=60) (len:=4) (v:=140715) (w:=410329) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (369/500) (17/5) (669/1000) 64 :=
  of_section stageReceipt2Part5 (by decide +kernel)

theorem stage1500Band17 : Covered ⟨⟨(7/25),(33/100)⟩,⟨(1/2),(9/10)⟩,⟨(21697/250),(1089/5)⟩⟩ (369/500) (17/5) (669/1000) :=
  cutMass _ _ _ (76147/500) _ _ _ _
    (single ⟨⟨(7/25),(33/100)⟩,⟨(1/2),(9/10)⟩,⟨(21697/250),(76147/500)⟩⟩ (369/500) (17/5) (669/1000) 128 stageReceipt1)
    (single ⟨⟨(7/25),(33/100)⟩,⟨(1/2),(9/10)⟩,⟨(76147/500),(1089/5)⟩⟩ (369/500) (17/5) (669/1000) 64 stageReceipt2)

end Borcea.InnerSignedAnnulus.High

