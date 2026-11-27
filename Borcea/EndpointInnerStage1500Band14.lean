import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(63763/1000),(220563/2000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 128 12 = 268362 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=268362) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 128 24 = 586158 :=
  section_step (off:=12) (len:=12) (v:=268362) (w:=317796) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 128 36 = 756602 :=
  section_step (off:=24) (len:=12) (v:=586158) (w:=170444) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 128 48 = 823153 :=
  section_step (off:=36) (len:=12) (v:=756602) (w:=66551) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 128 60 = 843625 :=
  section_step (off:=48) (len:=12) (v:=823153) (w:=20472) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 128 72 = 849779 :=
  section_step (off:=60) (len:=12) (v:=843625) (w:=6154) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (17/5) 128 84 = 853742 :=
  section_step (off:=72) (len:=12) (v:=849779) (w:=3963) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (17/5) 128 96 = 856904 :=
  section_step (off:=84) (len:=12) (v:=853742) (w:=3162) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (17/5) 128 108 = 861325 :=
  section_step (off:=96) (len:=12) (v:=856904) (w:=4421) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (17/5) 128 120 = 875037 :=
  section_step (off:=108) (len:=12) (v:=861325) (w:=13712) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (17/5) 128 128 = 908662 :=
  section_step (off:=120) (len:=8) (v:=875037) (w:=33625) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (933/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(63763/1000),(348089/4000)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (369/500) (17/5) 64 12 = 241876 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=241876) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (369/500) (17/5) 64 24 = 298443 :=
  section_step (off:=12) (len:=12) (v:=241876) (w:=56567) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (369/500) (17/5) 64 36 = 312088 :=
  section_step (off:=24) (len:=12) (v:=298443) (w:=13645) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (369/500) (17/5) 64 48 = 332721 :=
  section_step (off:=36) (len:=12) (v:=312088) (w:=20633) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (369/500) (17/5) 64 60 = 656955 :=
  section_step (off:=48) (len:=12) (v:=332721) (w:=324234) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (369/500) (17/5) 64 64 = 911399 :=
  section_step (off:=60) (len:=4) (v:=656955) (w:=254444) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt3Part5 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(348089/4000),(220563/2000)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (369/500) (17/5) 64 12 = 186354 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=186354) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (369/500) (17/5) 64 24 = 202092 :=
  section_step (off:=12) (len:=12) (v:=186354) (w:=15738) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (369/500) (17/5) 64 36 = 203978 :=
  section_step (off:=24) (len:=12) (v:=202092) (w:=1886) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (369/500) (17/5) 64 48 = 227324 :=
  section_step (off:=36) (len:=12) (v:=203978) (w:=23346) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (369/500) (17/5) 64 60 = 584791 :=
  section_step (off:=48) (len:=12) (v:=227324) (w:=357467) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (369/500) (17/5) 64 64 = 883646 :=
  section_step (off:=60) (len:=4) (v:=584791) (w:=298855) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt5Part5 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(220563/2000),(784/5)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (369/500) (17/5) 64 12 = 176494 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=176494) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (369/500) (17/5) 64 24 = 181675 :=
  section_step (off:=12) (len:=12) (v:=176494) (w:=5181) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (369/500) (17/5) 64 36 = 181954 :=
  section_step (off:=24) (len:=12) (v:=181675) (w:=279) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (369/500) (17/5) 64 48 = 188593 :=
  section_step (off:=36) (len:=12) (v:=181954) (w:=6639) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (369/500) (17/5) 64 60 = 518743 :=
  section_step (off:=48) (len:=12) (v:=188593) (w:=330150) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (369/500) (17/5) 64 64 = 914036 :=
  section_step (off:=60) (len:=4) (v:=518743) (w:=395293) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt6Part5 (by decide +kernel)

theorem stage1500Band14 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(1/2)⟩,⟨(63763/1000),(784/5)⟩⟩ (369/500) (17/5) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (220563/2000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(63763/1000),(220563/2000)⟩⟩ (369/500) (17/5) (933/1000) 128 stageReceipt1)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(220563/2000),(784/5)⟩⟩ (369/500) (17/5) (933/1000) 16 (by decide +kernel)))
    (cutMass _ _ _ (220563/2000) _ _ _ _
    (cutMass _ _ _ (348089/4000) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(63763/1000),(348089/4000)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt3)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(63763/1000),(348089/4000)⟩⟩ (369/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(348089/4000),(220563/2000)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt5))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(220563/2000),(784/5)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt6))

end Borcea.InnerSignedAnnulus.High

