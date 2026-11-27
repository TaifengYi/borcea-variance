import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(15069/125),(81307/500)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 256 12 = 40928 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=40928) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 256 24 = 54356 :=
  section_step (off:=12) (len:=12) (v:=40928) (w:=13428) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 256 36 = 56733 :=
  section_step (off:=24) (len:=12) (v:=54356) (w:=2377) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 256 48 = 57197 :=
  section_step (off:=36) (len:=12) (v:=56733) (w:=464) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 256 60 = 57311 :=
  section_step (off:=48) (len:=12) (v:=57197) (w:=114) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 256 72 = 57351 :=
  section_step (off:=60) (len:=12) (v:=57311) (w:=40) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (17/5) 256 84 = 57371 :=
  section_step (off:=72) (len:=12) (v:=57351) (w:=20) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (17/5) 256 96 = 57383 :=
  section_step (off:=84) (len:=12) (v:=57371) (w:=12) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (17/5) 256 108 = 57395 :=
  section_step (off:=96) (len:=12) (v:=57383) (w:=12) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (17/5) 256 120 = 57407 :=
  section_step (off:=108) (len:=12) (v:=57395) (w:=12) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (17/5) 256 132 = 57427 :=
  section_step (off:=120) (len:=12) (v:=57407) (w:=20) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1Part11 : prefixAmount stageRow1 (369/500) (17/5) 256 144 = 57471 :=
  section_step (off:=132) (len:=12) (v:=57427) (w:=44) stageReceipt1Part10 (by decide +kernel)

private theorem stageReceipt1Part12 : prefixAmount stageRow1 (369/500) (17/5) 256 156 = 57637 :=
  section_step (off:=144) (len:=12) (v:=57471) (w:=166) stageReceipt1Part11 (by decide +kernel)

private theorem stageReceipt1Part13 : prefixAmount stageRow1 (369/500) (17/5) 256 168 = 58291 :=
  section_step (off:=156) (len:=12) (v:=57637) (w:=654) stageReceipt1Part12 (by decide +kernel)

private theorem stageReceipt1Part14 : prefixAmount stageRow1 (369/500) (17/5) 256 180 = 59750 :=
  section_step (off:=168) (len:=12) (v:=58291) (w:=1459) stageReceipt1Part13 (by decide +kernel)

private theorem stageReceipt1Part15 : prefixAmount stageRow1 (369/500) (17/5) 256 192 = 63112 :=
  section_step (off:=180) (len:=12) (v:=59750) (w:=3362) stageReceipt1Part14 (by decide +kernel)

private theorem stageReceipt1Part16 : prefixAmount stageRow1 (369/500) (17/5) 256 204 = 71176 :=
  section_step (off:=192) (len:=12) (v:=63112) (w:=8064) stageReceipt1Part15 (by decide +kernel)

private theorem stageReceipt1Part17 : prefixAmount stageRow1 (369/500) (17/5) 256 216 = 90813 :=
  section_step (off:=204) (len:=12) (v:=71176) (w:=19637) stageReceipt1Part16 (by decide +kernel)

private theorem stageReceipt1Part18 : prefixAmount stageRow1 (369/500) (17/5) 256 228 = 138183 :=
  section_step (off:=216) (len:=12) (v:=90813) (w:=47370) stageReceipt1Part17 (by decide +kernel)

private theorem stageReceipt1Part19 : prefixAmount stageRow1 (369/500) (17/5) 256 240 = 248667 :=
  section_step (off:=228) (len:=12) (v:=138183) (w:=110484) stageReceipt1Part18 (by decide +kernel)

private theorem stageReceipt1Part20 : prefixAmount stageRow1 (369/500) (17/5) 256 252 = 491928 :=
  section_step (off:=240) (len:=12) (v:=248667) (w:=243261) stageReceipt1Part19 (by decide +kernel)

private theorem stageReceipt1Part21 : prefixAmount stageRow1 (369/500) (17/5) 256 256 = 621401 :=
  section_step (off:=252) (len:=4) (v:=491928) (w:=129473) stageReceipt1Part20 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (629/1000) 256 :=
  of_section stageReceipt1Part21 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(81307/500),(51169/250)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (369/500) (17/5) 128 12 = 46335 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=46335) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (369/500) (17/5) 128 24 = 46840 :=
  section_step (off:=12) (len:=12) (v:=46335) (w:=505) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (369/500) (17/5) 128 36 = 46854 :=
  section_step (off:=24) (len:=12) (v:=46840) (w:=14) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (369/500) (17/5) 128 48 = 46866 :=
  section_step (off:=36) (len:=12) (v:=46854) (w:=12) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (369/500) (17/5) 128 60 = 46878 :=
  section_step (off:=48) (len:=12) (v:=46866) (w:=12) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (369/500) (17/5) 128 72 = 46890 :=
  section_step (off:=60) (len:=12) (v:=46878) (w:=12) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2Part6 : prefixAmount stageRow2 (369/500) (17/5) 128 84 = 46955 :=
  section_step (off:=72) (len:=12) (v:=46890) (w:=65) stageReceipt2Part5 (by decide +kernel)

private theorem stageReceipt2Part7 : prefixAmount stageRow2 (369/500) (17/5) 128 96 = 47714 :=
  section_step (off:=84) (len:=12) (v:=46955) (w:=759) stageReceipt2Part6 (by decide +kernel)

private theorem stageReceipt2Part8 : prefixAmount stageRow2 (369/500) (17/5) 128 108 = 56689 :=
  section_step (off:=96) (len:=12) (v:=47714) (w:=8975) stageReceipt2Part7 (by decide +kernel)

private theorem stageReceipt2Part9 : prefixAmount stageRow2 (369/500) (17/5) 128 120 = 163376 :=
  section_step (off:=108) (len:=12) (v:=56689) (w:=106687) stageReceipt2Part8 (by decide +kernel)

private theorem stageReceipt2Part10 : prefixAmount stageRow2 (369/500) (17/5) 128 128 = 587982 :=
  section_step (off:=120) (len:=8) (v:=163376) (w:=424606) stageReceipt2Part9 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (369/500) (17/5) (629/1000) 128 :=
  of_section stageReceipt2Part10 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(51169/250),(1444/5)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (369/500) (17/5) 256 12 = 33864 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=33864) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (369/500) (17/5) 256 24 = 36183 :=
  section_step (off:=12) (len:=12) (v:=33864) (w:=2319) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (369/500) (17/5) 256 36 = 36270 :=
  section_step (off:=24) (len:=12) (v:=36183) (w:=87) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (369/500) (17/5) 256 48 = 36282 :=
  section_step (off:=36) (len:=12) (v:=36270) (w:=12) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (369/500) (17/5) 256 60 = 36294 :=
  section_step (off:=48) (len:=12) (v:=36282) (w:=12) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (369/500) (17/5) 256 72 = 36306 :=
  section_step (off:=60) (len:=12) (v:=36294) (w:=12) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3Part6 : prefixAmount stageRow3 (369/500) (17/5) 256 84 = 36318 :=
  section_step (off:=72) (len:=12) (v:=36306) (w:=12) stageReceipt3Part5 (by decide +kernel)

private theorem stageReceipt3Part7 : prefixAmount stageRow3 (369/500) (17/5) 256 96 = 36330 :=
  section_step (off:=84) (len:=12) (v:=36318) (w:=12) stageReceipt3Part6 (by decide +kernel)

private theorem stageReceipt3Part8 : prefixAmount stageRow3 (369/500) (17/5) 256 108 = 36342 :=
  section_step (off:=96) (len:=12) (v:=36330) (w:=12) stageReceipt3Part7 (by decide +kernel)

private theorem stageReceipt3Part9 : prefixAmount stageRow3 (369/500) (17/5) 256 120 = 36354 :=
  section_step (off:=108) (len:=12) (v:=36342) (w:=12) stageReceipt3Part8 (by decide +kernel)

private theorem stageReceipt3Part10 : prefixAmount stageRow3 (369/500) (17/5) 256 132 = 36366 :=
  section_step (off:=120) (len:=12) (v:=36354) (w:=12) stageReceipt3Part9 (by decide +kernel)

private theorem stageReceipt3Part11 : prefixAmount stageRow3 (369/500) (17/5) 256 144 = 36378 :=
  section_step (off:=132) (len:=12) (v:=36366) (w:=12) stageReceipt3Part10 (by decide +kernel)

private theorem stageReceipt3Part12 : prefixAmount stageRow3 (369/500) (17/5) 256 156 = 36390 :=
  section_step (off:=144) (len:=12) (v:=36378) (w:=12) stageReceipt3Part11 (by decide +kernel)

private theorem stageReceipt3Part13 : prefixAmount stageRow3 (369/500) (17/5) 256 168 = 36402 :=
  section_step (off:=156) (len:=12) (v:=36390) (w:=12) stageReceipt3Part12 (by decide +kernel)

private theorem stageReceipt3Part14 : prefixAmount stageRow3 (369/500) (17/5) 256 180 = 36427 :=
  section_step (off:=168) (len:=12) (v:=36402) (w:=25) stageReceipt3Part13 (by decide +kernel)

private theorem stageReceipt3Part15 : prefixAmount stageRow3 (369/500) (17/5) 256 192 = 36524 :=
  section_step (off:=180) (len:=12) (v:=36427) (w:=97) stageReceipt3Part14 (by decide +kernel)

private theorem stageReceipt3Part16 : prefixAmount stageRow3 (369/500) (17/5) 256 204 = 36983 :=
  section_step (off:=192) (len:=12) (v:=36524) (w:=459) stageReceipt3Part15 (by decide +kernel)

private theorem stageReceipt3Part17 : prefixAmount stageRow3 (369/500) (17/5) 256 216 = 39321 :=
  section_step (off:=204) (len:=12) (v:=36983) (w:=2338) stageReceipt3Part16 (by decide +kernel)

private theorem stageReceipt3Part18 : prefixAmount stageRow3 (369/500) (17/5) 256 228 = 51344 :=
  section_step (off:=216) (len:=12) (v:=39321) (w:=12023) stageReceipt3Part17 (by decide +kernel)

private theorem stageReceipt3Part19 : prefixAmount stageRow3 (369/500) (17/5) 256 240 = 110439 :=
  section_step (off:=228) (len:=12) (v:=51344) (w:=59095) stageReceipt3Part18 (by decide +kernel)

private theorem stageReceipt3Part20 : prefixAmount stageRow3 (369/500) (17/5) 256 252 = 376895 :=
  section_step (off:=240) (len:=12) (v:=110439) (w:=266456) stageReceipt3Part19 (by decide +kernel)

private theorem stageReceipt3Part21 : prefixAmount stageRow3 (369/500) (17/5) 256 256 = 589570 :=
  section_step (off:=252) (len:=4) (v:=376895) (w:=212675) stageReceipt3Part20 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (369/500) (17/5) (629/1000) 256 :=
  of_section stageReceipt3Part21 (by decide +kernel)

theorem stage1500Band19 : Covered ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(15069/125),(1444/5)⟩⟩ (369/500) (17/5) (629/1000) :=
  cutMass _ _ _ (51169/250) _ _ _ _
    (cutMass _ _ _ (81307/500) _ _ _ _
    (single ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(15069/125),(81307/500)⟩⟩ (369/500) (17/5) (629/1000) 256 stageReceipt1)
    (single ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(81307/500),(51169/250)⟩⟩ (369/500) (17/5) (629/1000) 128 stageReceipt2))
    (single ⟨⟨(33/100),(19/50)⟩,⟨(1/2),(9/10)⟩,⟨(51169/250),(1444/5)⟩⟩ (369/500) (17/5) (629/1000) 256 stageReceipt3)

end Borcea.InnerSignedAnnulus.High

