import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(1/6),(333333/1000000)⟩,⟨(75571/1000),(471713/4000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (9/2) 128 12 = 260918 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=260918) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (9/2) 128 24 = 529805 :=
  section_step (off:=12) (len:=12) (v:=260918) (w:=268887) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (9/2) 128 36 = 653841 :=
  section_step (off:=24) (len:=12) (v:=529805) (w:=124036) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (9/2) 128 48 = 695416 :=
  section_step (off:=36) (len:=12) (v:=653841) (w:=41575) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (9/2) 128 60 = 706349 :=
  section_step (off:=48) (len:=12) (v:=695416) (w:=10933) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (9/2) 128 72 = 709373 :=
  section_step (off:=60) (len:=12) (v:=706349) (w:=3024) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (9/2) 128 84 = 711529 :=
  section_step (off:=72) (len:=12) (v:=709373) (w:=2156) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (9/2) 128 96 = 713586 :=
  section_step (off:=84) (len:=12) (v:=711529) (w:=2057) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (9/2) 128 108 = 718417 :=
  section_step (off:=96) (len:=12) (v:=713586) (w:=4831) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (9/2) 128 120 = 755787 :=
  section_step (off:=108) (len:=12) (v:=718417) (w:=37370) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (9/2) 128 128 = 906390 :=
  section_step (off:=120) (len:=8) (v:=755787) (w:=150603) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (9/2) (933/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(75571/1000),(471713/4000)⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (369/500) (9/2) 64 12 = 256939 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=256939) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (369/500) (9/2) 64 24 = 297557 :=
  section_step (off:=12) (len:=12) (v:=256939) (w:=40618) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (369/500) (9/2) 64 36 = 306326 :=
  section_step (off:=24) (len:=12) (v:=297557) (w:=8769) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (369/500) (9/2) 64 48 = 329993 :=
  section_step (off:=36) (len:=12) (v:=306326) (w:=23667) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (369/500) (9/2) 64 60 = 722686 :=
  section_step (off:=48) (len:=12) (v:=329993) (w:=392693) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (369/500) (9/2) 64 64 = 877857 :=
  section_step (off:=60) (len:=4) (v:=722686) (w:=155171) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt4Part5 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(333333/1000000),(1/2)⟩,⟨(471713/4000),(320571/2000)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (369/500) (9/2) 64 12 = 163426 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=163426) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (369/500) (9/2) 64 24 = 167397 :=
  section_step (off:=12) (len:=12) (v:=163426) (w:=3971) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (369/500) (9/2) 64 36 = 167665 :=
  section_step (off:=24) (len:=12) (v:=167397) (w:=268) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (369/500) (9/2) 64 48 = 192898 :=
  section_step (off:=36) (len:=12) (v:=167665) (w:=25233) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (369/500) (9/2) 64 60 = 595021 :=
  section_step (off:=48) (len:=12) (v:=192898) (w:=402123) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (369/500) (9/2) 64 64 = 792845 :=
  section_step (off:=60) (len:=4) (v:=595021) (w:=197824) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt6Part5 (by decide +kernel)

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨(8/25),(7/20)⟩,⟨(333333/1000000),(1/2)⟩,⟨(320571/2000),245⟩⟩

private theorem stageReceipt7Part0 : prefixAmount stageRow7 (369/500) (9/2) 64 12 = 147898 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=147898) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount stageRow7 (369/500) (9/2) 64 24 = 148400 :=
  section_step (off:=12) (len:=12) (v:=147898) (w:=502) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount stageRow7 (369/500) (9/2) 64 36 = 148415 :=
  section_step (off:=24) (len:=12) (v:=148400) (w:=15) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount stageRow7 (369/500) (9/2) 64 48 = 152976 :=
  section_step (off:=36) (len:=12) (v:=148415) (w:=4561) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount stageRow7 (369/500) (9/2) 64 60 = 545645 :=
  section_step (off:=48) (len:=12) (v:=152976) (w:=392669) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount stageRow7 (369/500) (9/2) 64 64 = 829931 :=
  section_step (off:=60) (len:=4) (v:=545645) (w:=284286) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7 : Good stageRow7 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt7Part5 (by decide +kernel)

theorem stage1000Band14 : Covered ⟨⟨(8/25),(7/20)⟩,⟨(1/6),(1/2)⟩,⟨(75571/1000),245⟩⟩ (369/500) (9/2) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (320571/2000) _ _ _ _
    (cutMass _ _ _ (471713/4000) _ _ _ _
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/6),(333333/1000000)⟩,⟨(75571/1000),(471713/4000)⟩⟩ (369/500) (9/2) (933/1000) 128 stageReceipt1)
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/6),(333333/1000000)⟩,⟨(471713/4000),(320571/2000)⟩⟩ (369/500) (9/2) (933/1000) 16 (by decide +kernel)))
    (single ⟨⟨(8/25),(7/20)⟩,⟨(1/6),(333333/1000000)⟩,⟨(320571/2000),245⟩⟩ (369/500) (9/2) (933/1000) 16 (by decide +kernel)))
    (cutMass _ _ _ (320571/2000) _ _ _ _
    (cutMass _ _ _ (471713/4000) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(8/25),(7/20)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(75571/1000),(471713/4000)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt4)
    (single ⟨⟨(8/25),(7/20)⟩,⟨(416667/1000000),(1/2)⟩,⟨(75571/1000),(471713/4000)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(8/25),(7/20)⟩,⟨(333333/1000000),(1/2)⟩,⟨(471713/4000),(320571/2000)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt6))
    (single ⟨⟨(8/25),(7/20)⟩,⟨(333333/1000000),(1/2)⟩,⟨(320571/2000),245⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt7))

end Borcea.InnerSignedAnnulus.High

