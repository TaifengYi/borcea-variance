import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(75571/1000),(773997/8000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 64 12 = 108337 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=108337) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 64 24 = 113651 :=
  section_step (off:=12) (len:=12) (v:=108337) (w:=5314) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 64 36 = 117190 :=
  section_step (off:=24) (len:=12) (v:=113651) (w:=3539) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 64 48 = 145583 :=
  section_step (off:=36) (len:=12) (v:=117190) (w:=28393) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 64 60 = 370475 :=
  section_step (off:=48) (len:=12) (v:=145583) (w:=224892) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 64 64 = 640405 :=
  section_step (off:=60) (len:=4) (v:=370475) (w:=269930) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (653/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(773997/8000),(471713/4000)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (369/500) (17/5) 64 12 = 85623 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=85623) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (369/500) (17/5) 64 24 = 86666 :=
  section_step (off:=12) (len:=12) (v:=85623) (w:=1043) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (369/500) (17/5) 64 36 = 87151 :=
  section_step (off:=24) (len:=12) (v:=86666) (w:=485) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (369/500) (17/5) 64 48 = 96184 :=
  section_step (off:=36) (len:=12) (v:=87151) (w:=9033) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (369/500) (17/5) 64 60 = 258969 :=
  section_step (off:=48) (len:=12) (v:=96184) (w:=162785) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (369/500) (17/5) 64 64 = 559515 :=
  section_step (off:=60) (len:=4) (v:=258969) (w:=300546) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (369/500) (17/5) (653/1000) 64 :=
  of_section stageReceipt2Part5 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(471713/4000),(320571/2000)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (369/500) (17/5) 64 12 = 83577 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=83577) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (369/500) (17/5) 64 24 = 83821 :=
  section_step (off:=12) (len:=12) (v:=83577) (w:=244) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (369/500) (17/5) 64 36 = 83899 :=
  section_step (off:=24) (len:=12) (v:=83821) (w:=78) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (369/500) (17/5) 64 48 = 87215 :=
  section_step (off:=36) (len:=12) (v:=83899) (w:=3316) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (369/500) (17/5) 64 60 = 224062 :=
  section_step (off:=48) (len:=12) (v:=87215) (w:=136847) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (369/500) (17/5) 64 64 = 599587 :=
  section_step (off:=60) (len:=4) (v:=224062) (w:=375525) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (369/500) (17/5) (653/1000) 64 :=
  of_section stageReceipt3Part5 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(320571/2000),245⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (369/500) (17/5) 128 12 = 56776 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=56776) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (369/500) (17/5) 128 24 = 57444 :=
  section_step (off:=12) (len:=12) (v:=56776) (w:=668) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (369/500) (17/5) 128 36 = 57460 :=
  section_step (off:=24) (len:=12) (v:=57444) (w:=16) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (369/500) (17/5) 128 48 = 57472 :=
  section_step (off:=36) (len:=12) (v:=57460) (w:=12) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (369/500) (17/5) 128 60 = 57484 :=
  section_step (off:=48) (len:=12) (v:=57472) (w:=12) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (369/500) (17/5) 128 72 = 57496 :=
  section_step (off:=60) (len:=12) (v:=57484) (w:=12) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4Part6 : prefixAmount stageRow4 (369/500) (17/5) 128 84 = 57530 :=
  section_step (off:=72) (len:=12) (v:=57496) (w:=34) stageReceipt4Part5 (by decide +kernel)

private theorem stageReceipt4Part7 : prefixAmount stageRow4 (369/500) (17/5) 128 96 = 57826 :=
  section_step (off:=84) (len:=12) (v:=57530) (w:=296) stageReceipt4Part6 (by decide +kernel)

private theorem stageReceipt4Part8 : prefixAmount stageRow4 (369/500) (17/5) 128 108 = 61849 :=
  section_step (off:=96) (len:=12) (v:=57826) (w:=4023) stageReceipt4Part7 (by decide +kernel)

private theorem stageReceipt4Part9 : prefixAmount stageRow4 (369/500) (17/5) 128 120 = 130890 :=
  section_step (off:=108) (len:=12) (v:=61849) (w:=69041) stageReceipt4Part8 (by decide +kernel)

private theorem stageReceipt4Part10 : prefixAmount stageRow4 (369/500) (17/5) 128 128 = 550746 :=
  section_step (off:=120) (len:=8) (v:=130890) (w:=419856) stageReceipt4Part9 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (369/500) (17/5) (653/1000) 128 :=
  of_section stageReceipt4Part10 (by decide +kernel)

theorem stage1000Band15 : Covered ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(75571/1000),245⟩⟩ (369/500) (17/5) (653/1000) :=
  cutMass _ _ _ (320571/2000) _ _ _ _
    (cutMass _ _ _ (471713/4000) _ _ _ _
    (cutMass _ _ _ (773997/8000) _ _ _ _
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(75571/1000),(773997/8000)⟩⟩ (369/500) (17/5) (653/1000) 64 stageReceipt1)
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(773997/8000),(471713/4000)⟩⟩ (369/500) (17/5) (653/1000) 64 stageReceipt2))
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(471713/4000),(320571/2000)⟩⟩ (369/500) (17/5) (653/1000) 64 stageReceipt3))
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/2),(9/10)⟩,⟨(320571/2000),245⟩⟩ (369/500) (17/5) (653/1000) 128 stageReceipt4)

end Borcea.InnerSignedAnnulus.High

