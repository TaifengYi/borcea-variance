import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(15069/125),(51169/250)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (9/2) 64 12 = 529983 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=529983) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (9/2) 64 24 = 578927 :=
  section_step (off:=12) (len:=12) (v:=529983) (w:=48944) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (9/2) 64 36 = 579747 :=
  section_step (off:=24) (len:=12) (v:=578927) (w:=820) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (9/2) 64 48 = 579858 :=
  section_step (off:=36) (len:=12) (v:=579747) (w:=111) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (9/2) 64 60 = 596739 :=
  section_step (off:=48) (len:=12) (v:=579858) (w:=16881) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (9/2) 64 64 = 916186 :=
  section_step (off:=60) (len:=4) (v:=596739) (w:=319447) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt1Part5 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(15069/125),(51169/250)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (369/500) (9/2) 64 12 = 202392 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=202392) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (369/500) (9/2) 64 24 = 207109 :=
  section_step (off:=12) (len:=12) (v:=202392) (w:=4717) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (369/500) (9/2) 64 36 = 207397 :=
  section_step (off:=24) (len:=12) (v:=207109) (w:=288) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (369/500) (9/2) 64 48 = 207817 :=
  section_step (off:=36) (len:=12) (v:=207397) (w:=420) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (369/500) (9/2) 64 60 = 547756 :=
  section_step (off:=48) (len:=12) (v:=207817) (w:=339939) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (369/500) (9/2) 64 64 = 851707 :=
  section_step (off:=60) (len:=4) (v:=547756) (w:=303951) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt3Part5 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(15069/125),(51169/250)⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (369/500) (9/2) 64 12 = 167781 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=167781) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (369/500) (9/2) 64 24 = 170415 :=
  section_step (off:=12) (len:=12) (v:=167781) (w:=2634) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (369/500) (9/2) 64 36 = 170669 :=
  section_step (off:=24) (len:=12) (v:=170415) (w:=254) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (369/500) (9/2) 64 48 = 172719 :=
  section_step (off:=36) (len:=12) (v:=170669) (w:=2050) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (369/500) (9/2) 64 60 = 614717 :=
  section_step (off:=48) (len:=12) (v:=172719) (w:=441998) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (369/500) (9/2) 64 64 = 885512 :=
  section_step (off:=60) (len:=4) (v:=614717) (w:=270795) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt4Part5 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(15069/125),(51169/250)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (369/500) (9/2) 64 12 = 141675 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=141675) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (369/500) (9/2) 64 24 = 143150 :=
  section_step (off:=12) (len:=12) (v:=141675) (w:=1475) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (369/500) (9/2) 64 36 = 143441 :=
  section_step (off:=24) (len:=12) (v:=143150) (w:=291) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (369/500) (9/2) 64 48 = 174292 :=
  section_step (off:=36) (len:=12) (v:=143441) (w:=30851) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (369/500) (9/2) 64 60 = 497249 :=
  section_step (off:=48) (len:=12) (v:=174292) (w:=322957) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (369/500) (9/2) 64 64 = 740124 :=
  section_step (off:=60) (len:=4) (v:=497249) (w:=242875) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt5Part5 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(51169/250),(1444/5)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (369/500) (9/2) 256 12 = 61693 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=61693) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (369/500) (9/2) 256 24 = 76455 :=
  section_step (off:=12) (len:=12) (v:=61693) (w:=14762) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (369/500) (9/2) 256 36 = 78249 :=
  section_step (off:=24) (len:=12) (v:=76455) (w:=1794) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (369/500) (9/2) 256 48 = 78482 :=
  section_step (off:=36) (len:=12) (v:=78249) (w:=233) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (369/500) (9/2) 256 60 = 78522 :=
  section_step (off:=48) (len:=12) (v:=78482) (w:=40) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (369/500) (9/2) 256 72 = 78534 :=
  section_step (off:=60) (len:=12) (v:=78522) (w:=12) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6Part6 : prefixAmount stageRow6 (369/500) (9/2) 256 84 = 78546 :=
  section_step (off:=72) (len:=12) (v:=78534) (w:=12) stageReceipt6Part5 (by decide +kernel)

private theorem stageReceipt6Part7 : prefixAmount stageRow6 (369/500) (9/2) 256 96 = 78558 :=
  section_step (off:=84) (len:=12) (v:=78546) (w:=12) stageReceipt6Part6 (by decide +kernel)

private theorem stageReceipt6Part8 : prefixAmount stageRow6 (369/500) (9/2) 256 108 = 78570 :=
  section_step (off:=96) (len:=12) (v:=78558) (w:=12) stageReceipt6Part7 (by decide +kernel)

private theorem stageReceipt6Part9 : prefixAmount stageRow6 (369/500) (9/2) 256 120 = 78582 :=
  section_step (off:=108) (len:=12) (v:=78570) (w:=12) stageReceipt6Part8 (by decide +kernel)

private theorem stageReceipt6Part10 : prefixAmount stageRow6 (369/500) (9/2) 256 132 = 78594 :=
  section_step (off:=120) (len:=12) (v:=78582) (w:=12) stageReceipt6Part9 (by decide +kernel)

private theorem stageReceipt6Part11 : prefixAmount stageRow6 (369/500) (9/2) 256 144 = 78606 :=
  section_step (off:=132) (len:=12) (v:=78594) (w:=12) stageReceipt6Part10 (by decide +kernel)

private theorem stageReceipt6Part12 : prefixAmount stageRow6 (369/500) (9/2) 256 156 = 78618 :=
  section_step (off:=144) (len:=12) (v:=78606) (w:=12) stageReceipt6Part11 (by decide +kernel)

private theorem stageReceipt6Part13 : prefixAmount stageRow6 (369/500) (9/2) 256 168 = 78630 :=
  section_step (off:=156) (len:=12) (v:=78618) (w:=12) stageReceipt6Part12 (by decide +kernel)

private theorem stageReceipt6Part14 : prefixAmount stageRow6 (369/500) (9/2) 256 180 = 78642 :=
  section_step (off:=168) (len:=12) (v:=78630) (w:=12) stageReceipt6Part13 (by decide +kernel)

private theorem stageReceipt6Part15 : prefixAmount stageRow6 (369/500) (9/2) 256 192 = 78654 :=
  section_step (off:=180) (len:=12) (v:=78642) (w:=12) stageReceipt6Part14 (by decide +kernel)

private theorem stageReceipt6Part16 : prefixAmount stageRow6 (369/500) (9/2) 256 204 = 78723 :=
  section_step (off:=192) (len:=12) (v:=78654) (w:=69) stageReceipt6Part15 (by decide +kernel)

private theorem stageReceipt6Part17 : prefixAmount stageRow6 (369/500) (9/2) 256 216 = 83411 :=
  section_step (off:=204) (len:=12) (v:=78723) (w:=4688) stageReceipt6Part16 (by decide +kernel)

private theorem stageReceipt6Part18 : prefixAmount stageRow6 (369/500) (9/2) 256 228 = 253687 :=
  section_step (off:=216) (len:=12) (v:=83411) (w:=170276) stageReceipt6Part17 (by decide +kernel)

private theorem stageReceipt6Part19 : prefixAmount stageRow6 (369/500) (9/2) 256 240 = 541957 :=
  section_step (off:=228) (len:=12) (v:=253687) (w:=288270) stageReceipt6Part18 (by decide +kernel)

private theorem stageReceipt6Part20 : prefixAmount stageRow6 (369/500) (9/2) 256 252 = 838999 :=
  section_step (off:=240) (len:=12) (v:=541957) (w:=297042) stageReceipt6Part19 (by decide +kernel)

private theorem stageReceipt6Part21 : prefixAmount stageRow6 (369/500) (9/2) 256 256 = 926708 :=
  section_step (off:=252) (len:=4) (v:=838999) (w:=87709) stageReceipt6Part20 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (369/500) (9/2) (933/1000) 256 :=
  of_section stageReceipt6Part21 (by decide +kernel)

theorem stage1500Band18 : Covered ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(1/2)⟩,⟨(15069/125),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (51169/250) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(15069/125),(51169/250)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt1)
    (single ⟨⟨(33/100),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(51169/250),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (cutMass _ _ _ (51169/250) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutRatio _ _ _ (3/8) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(15069/125),(51169/250)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt3)
    (single ⟨⟨(33/100),(19/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(15069/125),(51169/250)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt4))
    (single ⟨⟨(33/100),(19/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(15069/125),(51169/250)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt5))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(51169/250),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 256 stageReceipt6)
    (single ⟨⟨(33/100),(19/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(51169/250),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel))))

end Borcea.InnerSignedAnnulus.High

