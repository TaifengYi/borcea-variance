import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(7/10)⟩,⟨(22601/250),(82243/800)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 128 12 = 61580 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=61580) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 128 24 = 70667 :=
  section_step (off:=12) (len:=12) (v:=61580) (w:=9087) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 128 36 = 71817 :=
  section_step (off:=24) (len:=12) (v:=70667) (w:=1150) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 128 48 = 72141 :=
  section_step (off:=36) (len:=12) (v:=71817) (w:=324) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 128 60 = 72396 :=
  section_step (off:=48) (len:=12) (v:=72141) (w:=255) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 128 72 = 73091 :=
  section_step (off:=60) (len:=12) (v:=72396) (w:=695) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (17/5) 128 84 = 77852 :=
  section_step (off:=72) (len:=12) (v:=73091) (w:=4761) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (17/5) 128 96 = 93896 :=
  section_step (off:=84) (len:=12) (v:=77852) (w:=16044) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (17/5) 128 108 = 147995 :=
  section_step (off:=96) (len:=12) (v:=93896) (w:=54099) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (17/5) 128 120 = 326465 :=
  section_step (off:=108) (len:=12) (v:=147995) (w:=178470) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (17/5) 128 128 = 607829 :=
  section_step (off:=120) (len:=8) (v:=326465) (w:=281364) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (629/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(7/10)⟩,⟨(82243/800),(230407/2000)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (369/500) (17/5) 128 12 = 56316 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=56316) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (369/500) (17/5) 128 24 = 61687 :=
  section_step (off:=12) (len:=12) (v:=56316) (w:=5371) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (369/500) (17/5) 128 36 = 62153 :=
  section_step (off:=24) (len:=12) (v:=61687) (w:=466) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (369/500) (17/5) 128 48 = 62261 :=
  section_step (off:=36) (len:=12) (v:=62153) (w:=108) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (369/500) (17/5) 128 60 = 62339 :=
  section_step (off:=48) (len:=12) (v:=62261) (w:=78) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (369/500) (17/5) 128 72 = 62571 :=
  section_step (off:=60) (len:=12) (v:=62339) (w:=232) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2Part6 : prefixAmount stageRow2 (369/500) (17/5) 128 84 = 64773 :=
  section_step (off:=72) (len:=12) (v:=62571) (w:=2202) stageReceipt2Part5 (by decide +kernel)

private theorem stageReceipt2Part7 : prefixAmount stageRow2 (369/500) (17/5) 128 96 = 74146 :=
  section_step (off:=84) (len:=12) (v:=64773) (w:=9373) stageReceipt2Part6 (by decide +kernel)

private theorem stageReceipt2Part8 : prefixAmount stageRow2 (369/500) (17/5) 128 108 = 113359 :=
  section_step (off:=96) (len:=12) (v:=74146) (w:=39213) stageReceipt2Part7 (by decide +kernel)

private theorem stageReceipt2Part9 : prefixAmount stageRow2 (369/500) (17/5) 128 120 = 274647 :=
  section_step (off:=108) (len:=12) (v:=113359) (w:=161288) stageReceipt2Part8 (by decide +kernel)

private theorem stageReceipt2Part10 : prefixAmount stageRow2 (369/500) (17/5) 128 128 = 574251 :=
  section_step (off:=120) (len:=8) (v:=274647) (w:=299604) stageReceipt2Part9 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (369/500) (17/5) (629/1000) 128 :=
  of_section stageReceipt2Part10 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(230407/2000),(140003/1000)⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (369/500) (17/5) 128 12 = 56776 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=56776) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (369/500) (17/5) 128 24 = 60258 :=
  section_step (off:=12) (len:=12) (v:=56776) (w:=3482) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (369/500) (17/5) 128 36 = 60468 :=
  section_step (off:=24) (len:=12) (v:=60258) (w:=210) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (369/500) (17/5) 128 48 = 60509 :=
  section_step (off:=36) (len:=12) (v:=60468) (w:=41) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (369/500) (17/5) 128 60 = 60536 :=
  section_step (off:=48) (len:=12) (v:=60509) (w:=27) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (369/500) (17/5) 128 72 = 60623 :=
  section_step (off:=60) (len:=12) (v:=60536) (w:=87) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4Part6 : prefixAmount stageRow4 (369/500) (17/5) 128 84 = 61736 :=
  section_step (off:=72) (len:=12) (v:=60623) (w:=1113) stageReceipt4Part5 (by decide +kernel)

private theorem stageReceipt4Part7 : prefixAmount stageRow4 (369/500) (17/5) 128 96 = 67696 :=
  section_step (off:=84) (len:=12) (v:=61736) (w:=5960) stageReceipt4Part6 (by decide +kernel)

private theorem stageReceipt4Part8 : prefixAmount stageRow4 (369/500) (17/5) 128 108 = 98641 :=
  section_step (off:=96) (len:=12) (v:=67696) (w:=30945) stageReceipt4Part7 (by decide +kernel)

private theorem stageReceipt4Part9 : prefixAmount stageRow4 (369/500) (17/5) 128 120 = 257298 :=
  section_step (off:=108) (len:=12) (v:=98641) (w:=158657) stageReceipt4Part8 (by decide +kernel)

private theorem stageReceipt4Part10 : prefixAmount stageRow4 (369/500) (17/5) 128 128 = 603777 :=
  section_step (off:=120) (len:=8) (v:=257298) (w:=346479) stageReceipt4Part9 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (369/500) (17/5) (629/1000) 128 :=
  of_section stageReceipt4Part10 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(140003/1000),(94801/500)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (369/500) (17/5) 256 12 = 39217 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=39217) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (369/500) (17/5) 256 24 = 48198 :=
  section_step (off:=12) (len:=12) (v:=39217) (w:=8981) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (369/500) (17/5) 256 36 = 49296 :=
  section_step (off:=24) (len:=12) (v:=48198) (w:=1098) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (369/500) (17/5) 256 48 = 49453 :=
  section_step (off:=36) (len:=12) (v:=49296) (w:=157) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (369/500) (17/5) 256 60 = 49487 :=
  section_step (off:=48) (len:=12) (v:=49453) (w:=34) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (369/500) (17/5) 256 72 = 49499 :=
  section_step (off:=60) (len:=12) (v:=49487) (w:=12) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5Part6 : prefixAmount stageRow5 (369/500) (17/5) 256 84 = 49511 :=
  section_step (off:=72) (len:=12) (v:=49499) (w:=12) stageReceipt5Part5 (by decide +kernel)

private theorem stageReceipt5Part7 : prefixAmount stageRow5 (369/500) (17/5) 256 96 = 49523 :=
  section_step (off:=84) (len:=12) (v:=49511) (w:=12) stageReceipt5Part6 (by decide +kernel)

private theorem stageReceipt5Part8 : prefixAmount stageRow5 (369/500) (17/5) 256 108 = 49535 :=
  section_step (off:=96) (len:=12) (v:=49523) (w:=12) stageReceipt5Part7 (by decide +kernel)

private theorem stageReceipt5Part9 : prefixAmount stageRow5 (369/500) (17/5) 256 120 = 49547 :=
  section_step (off:=108) (len:=12) (v:=49535) (w:=12) stageReceipt5Part8 (by decide +kernel)

private theorem stageReceipt5Part10 : prefixAmount stageRow5 (369/500) (17/5) 256 132 = 49559 :=
  section_step (off:=120) (len:=12) (v:=49547) (w:=12) stageReceipt5Part9 (by decide +kernel)

private theorem stageReceipt5Part11 : prefixAmount stageRow5 (369/500) (17/5) 256 144 = 49572 :=
  section_step (off:=132) (len:=12) (v:=49559) (w:=13) stageReceipt5Part10 (by decide +kernel)

private theorem stageReceipt5Part12 : prefixAmount stageRow5 (369/500) (17/5) 256 156 = 49615 :=
  section_step (off:=144) (len:=12) (v:=49572) (w:=43) stageReceipt5Part11 (by decide +kernel)

private theorem stageReceipt5Part13 : prefixAmount stageRow5 (369/500) (17/5) 256 168 = 49824 :=
  section_step (off:=156) (len:=12) (v:=49615) (w:=209) stageReceipt5Part12 (by decide +kernel)

private theorem stageReceipt5Part14 : prefixAmount stageRow5 (369/500) (17/5) 256 180 = 50375 :=
  section_step (off:=168) (len:=12) (v:=49824) (w:=551) stageReceipt5Part13 (by decide +kernel)

private theorem stageReceipt5Part15 : prefixAmount stageRow5 (369/500) (17/5) 256 192 = 51858 :=
  section_step (off:=180) (len:=12) (v:=50375) (w:=1483) stageReceipt5Part14 (by decide +kernel)

private theorem stageReceipt5Part16 : prefixAmount stageRow5 (369/500) (17/5) 256 204 = 56068 :=
  section_step (off:=192) (len:=12) (v:=51858) (w:=4210) stageReceipt5Part15 (by decide +kernel)

private theorem stageReceipt5Part17 : prefixAmount stageRow5 (369/500) (17/5) 256 216 = 68267 :=
  section_step (off:=204) (len:=12) (v:=56068) (w:=12199) stageReceipt5Part16 (by decide +kernel)

private theorem stageReceipt5Part18 : prefixAmount stageRow5 (369/500) (17/5) 256 228 = 103337 :=
  section_step (off:=216) (len:=12) (v:=68267) (w:=35070) stageReceipt5Part17 (by decide +kernel)

private theorem stageReceipt5Part19 : prefixAmount stageRow5 (369/500) (17/5) 256 240 = 200563 :=
  section_step (off:=228) (len:=12) (v:=103337) (w:=97226) stageReceipt5Part18 (by decide +kernel)

private theorem stageReceipt5Part20 : prefixAmount stageRow5 (369/500) (17/5) 256 252 = 453327 :=
  section_step (off:=240) (len:=12) (v:=200563) (w:=252764) stageReceipt5Part19 (by decide +kernel)

private theorem stageReceipt5Part21 : prefixAmount stageRow5 (369/500) (17/5) 256 256 = 601535 :=
  section_step (off:=252) (len:=4) (v:=453327) (w:=148208) stageReceipt5Part20 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (369/500) (17/5) (629/1000) 256 :=
  of_section stageReceipt5Part21 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(94801/500),(239201/1000)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (369/500) (17/5) 128 12 = 41899 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=41899) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (369/500) (17/5) 128 24 = 42068 :=
  section_step (off:=12) (len:=12) (v:=41899) (w:=169) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (369/500) (17/5) 128 36 = 42080 :=
  section_step (off:=24) (len:=12) (v:=42068) (w:=12) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (369/500) (17/5) 128 48 = 42092 :=
  section_step (off:=36) (len:=12) (v:=42080) (w:=12) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (369/500) (17/5) 128 60 = 42104 :=
  section_step (off:=48) (len:=12) (v:=42092) (w:=12) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (369/500) (17/5) 128 72 = 42116 :=
  section_step (off:=60) (len:=12) (v:=42104) (w:=12) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6Part6 : prefixAmount stageRow6 (369/500) (17/5) 128 84 = 42136 :=
  section_step (off:=72) (len:=12) (v:=42116) (w:=20) stageReceipt6Part5 (by decide +kernel)

private theorem stageReceipt6Part7 : prefixAmount stageRow6 (369/500) (17/5) 128 96 = 42366 :=
  section_step (off:=84) (len:=12) (v:=42136) (w:=230) stageReceipt6Part6 (by decide +kernel)

private theorem stageReceipt6Part8 : prefixAmount stageRow6 (369/500) (17/5) 128 108 = 46634 :=
  section_step (off:=96) (len:=12) (v:=42366) (w:=4268) stageReceipt6Part7 (by decide +kernel)

private theorem stageReceipt6Part9 : prefixAmount stageRow6 (369/500) (17/5) 128 120 = 128419 :=
  section_step (off:=108) (len:=12) (v:=46634) (w:=81785) stageReceipt6Part8 (by decide +kernel)

private theorem stageReceipt6Part10 : prefixAmount stageRow6 (369/500) (17/5) 128 128 = 581283 :=
  section_step (off:=120) (len:=8) (v:=128419) (w:=452864) stageReceipt6Part9 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (369/500) (17/5) (629/1000) 128 :=
  of_section stageReceipt6Part10 (by decide +kernel)

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(239201/1000),(1444/5)⟩⟩

private theorem stageReceipt7Part0 : prefixAmount stageRow7 (369/500) (17/5) 128 12 = 34931 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=34931) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount stageRow7 (369/500) (17/5) 128 24 = 34959 :=
  section_step (off:=12) (len:=12) (v:=34931) (w:=28) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount stageRow7 (369/500) (17/5) 128 36 = 34971 :=
  section_step (off:=24) (len:=12) (v:=34959) (w:=12) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount stageRow7 (369/500) (17/5) 128 48 = 34983 :=
  section_step (off:=36) (len:=12) (v:=34971) (w:=12) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount stageRow7 (369/500) (17/5) 128 60 = 34995 :=
  section_step (off:=48) (len:=12) (v:=34983) (w:=12) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount stageRow7 (369/500) (17/5) 128 72 = 35007 :=
  section_step (off:=60) (len:=12) (v:=34995) (w:=12) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7Part6 : prefixAmount stageRow7 (369/500) (17/5) 128 84 = 35019 :=
  section_step (off:=72) (len:=12) (v:=35007) (w:=12) stageReceipt7Part5 (by decide +kernel)

private theorem stageReceipt7Part7 : prefixAmount stageRow7 (369/500) (17/5) 128 96 = 35048 :=
  section_step (off:=84) (len:=12) (v:=35019) (w:=29) stageReceipt7Part6 (by decide +kernel)

private theorem stageReceipt7Part8 : prefixAmount stageRow7 (369/500) (17/5) 128 108 = 36073 :=
  section_step (off:=96) (len:=12) (v:=35048) (w:=1025) stageReceipt7Part7 (by decide +kernel)

private theorem stageReceipt7Part9 : prefixAmount stageRow7 (369/500) (17/5) 128 120 = 83080 :=
  section_step (off:=108) (len:=12) (v:=36073) (w:=47007) stageReceipt7Part8 (by decide +kernel)

private theorem stageReceipt7Part10 : prefixAmount stageRow7 (369/500) (17/5) 128 128 = 552630 :=
  section_step (off:=120) (len:=8) (v:=83080) (w:=469550) stageReceipt7Part9 (by decide +kernel)

private theorem stageReceipt7 : Good stageRow7 (369/500) (17/5) (629/1000) 128 :=
  of_section stageReceipt7Part10 (by decide +kernel)

theorem stage1000Band17 : Covered ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(22601/250),(1444/5)⟩⟩ (369/500) (17/5) (629/1000) :=
  cutMass _ _ _ (94801/500) _ _ _ _
    (cutMass _ _ _ (140003/1000) _ _ _ _
    (cutMass _ _ _ (230407/2000) _ _ _ _
    (cutRatio _ _ _ (7/10) _ _ _ _
    (cutMass _ _ _ (82243/800) _ _ _ _
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(7/10)⟩,⟨(22601/250),(82243/800)⟩⟩ (369/500) (17/5) (629/1000) 128 stageReceipt1)
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(7/10)⟩,⟨(82243/800),(230407/2000)⟩⟩ (369/500) (17/5) (629/1000) 128 stageReceipt2))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(7/10),(9/10)⟩,⟨(22601/250),(230407/2000)⟩⟩ (369/500) (17/5) (629/1000) 32 (by decide +kernel)))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(230407/2000),(140003/1000)⟩⟩ (369/500) (17/5) (629/1000) 128 stageReceipt4))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(140003/1000),(94801/500)⟩⟩ (369/500) (17/5) (629/1000) 256 stageReceipt5))
    (cutMass _ _ _ (239201/1000) _ _ _ _
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(94801/500),(239201/1000)⟩⟩ (369/500) (17/5) (629/1000) 128 stageReceipt6)
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(239201/1000),(1444/5)⟩⟩ (369/500) (17/5) (629/1000) 128 stageReceipt7))

end Borcea.InnerSignedAnnulus.High

