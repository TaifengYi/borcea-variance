import Borcea.EndpointInnerStageOrdinaryCover
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.189583⟩,⟨19.6,20.04219⟩⟩

private theorem stageReceipt1Part0 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 12 = 5271 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5271) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 24 = 20063 :=
  section_step (off:=12) (len:=12) (v:=5271) (w:=14792) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 36 = 42931 :=
  section_step (off:=24) (len:=12) (v:=20063) (w:=22868) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 48 = 72518 :=
  section_step (off:=36) (len:=12) (v:=42931) (w:=29587) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 60 = 107564 :=
  section_step (off:=48) (len:=12) (v:=72518) (w:=35046) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 72 = 146904 :=
  section_step (off:=60) (len:=12) (v:=107564) (w:=39340) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 84 = 189471 :=
  section_step (off:=72) (len:=12) (v:=146904) (w:=42567) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 96 = 234300 :=
  section_step (off:=84) (len:=12) (v:=189471) (w:=44829) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 108 = 280523 :=
  section_step (off:=96) (len:=12) (v:=234300) (w:=46223) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 120 = 327370 :=
  section_step (off:=108) (len:=12) (v:=280523) (w:=46847) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 132 = 374168 :=
  section_step (off:=120) (len:=12) (v:=327370) (w:=46798) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1Part11 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 144 = 420337 :=
  section_step (off:=132) (len:=12) (v:=374168) (w:=46169) stageReceipt1Part10 (by decide +kernel)

private theorem stageReceipt1Part12 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 156 = 465385 :=
  section_step (off:=144) (len:=12) (v:=420337) (w:=45048) stageReceipt1Part11 (by decide +kernel)

private theorem stageReceipt1Part13 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 168 = 508907 :=
  section_step (off:=156) (len:=12) (v:=465385) (w:=43522) stageReceipt1Part12 (by decide +kernel)

private theorem stageReceipt1Part14 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 180 = 550575 :=
  section_step (off:=168) (len:=12) (v:=508907) (w:=41668) stageReceipt1Part13 (by decide +kernel)

private theorem stageReceipt1Part15 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 192 = 590136 :=
  section_step (off:=180) (len:=12) (v:=550575) (w:=39561) stageReceipt1Part14 (by decide +kernel)

private theorem stageReceipt1Part16 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 204 = 627402 :=
  section_step (off:=192) (len:=12) (v:=590136) (w:=37266) stageReceipt1Part15 (by decide +kernel)

private theorem stageReceipt1Part17 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 216 = 662250 :=
  section_step (off:=204) (len:=12) (v:=627402) (w:=34848) stageReceipt1Part16 (by decide +kernel)

private theorem stageReceipt1Part18 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 228 = 694605 :=
  section_step (off:=216) (len:=12) (v:=662250) (w:=32355) stageReceipt1Part17 (by decide +kernel)

private theorem stageReceipt1Part19 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 240 = 724443 :=
  section_step (off:=228) (len:=12) (v:=694605) (w:=29838) stageReceipt1Part18 (by decide +kernel)

private theorem stageReceipt1Part20 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 252 = 751781 :=
  section_step (off:=240) (len:=12) (v:=724443) (w:=27338) stageReceipt1Part19 (by decide +kernel)

private theorem stageReceipt1Part21 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 264 = 776735 :=
  section_step (off:=252) (len:=12) (v:=751781) (w:=24954) stageReceipt1Part20 (by decide +kernel)

private theorem stageReceipt1Part22 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 276 = 799549 :=
  section_step (off:=264) (len:=12) (v:=776735) (w:=22814) stageReceipt1Part21 (by decide +kernel)

private theorem stageReceipt1Part23 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 288 = 820313 :=
  section_step (off:=276) (len:=12) (v:=799549) (w:=20764) stageReceipt1Part22 (by decide +kernel)

private theorem stageReceipt1Part24 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 300 = 839120 :=
  section_step (off:=288) (len:=12) (v:=820313) (w:=18807) stageReceipt1Part23 (by decide +kernel)

private theorem stageReceipt1Part25 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 312 = 856069 :=
  section_step (off:=300) (len:=12) (v:=839120) (w:=16949) stageReceipt1Part24 (by decide +kernel)

private theorem stageReceipt1Part26 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 324 = 871271 :=
  section_step (off:=312) (len:=12) (v:=856069) (w:=15202) stageReceipt1Part25 (by decide +kernel)

private theorem stageReceipt1Part27 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 336 = 884843 :=
  section_step (off:=324) (len:=12) (v:=871271) (w:=13572) stageReceipt1Part26 (by decide +kernel)

private theorem stageReceipt1Part28 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 348 = 896905 :=
  section_step (off:=336) (len:=12) (v:=884843) (w:=12062) stageReceipt1Part27 (by decide +kernel)

private theorem stageReceipt1Part29 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 360 = 907575 :=
  section_step (off:=348) (len:=12) (v:=896905) (w:=10670) stageReceipt1Part28 (by decide +kernel)

private theorem stageReceipt1Part30 : prefixAmount (massRow stageRow1 0.977) 0.977 (17/5) 512 363 = 910038 :=
  section_step (off:=360) (len:=3) (v:=907575) (w:=2463) stageReceipt1Part29 (by decide +kernel)

private theorem stageReceipt1 : 0<stageRow1.mass.lo ∧ 0<stageRow1.ratio.lo ∧ ordinaryGood stageRow1 0.977 (17/5) 1000 ⟨512,363,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt1Part30]
  decide +kernel

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.189583,0.2125⟩,⟨19.6,20.04219⟩⟩

private theorem stageReceipt2Part0 : prefixAmount (massRow stageRow2 0.977) 0.977 (17/5) 96 12 = 118937 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=118937) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount (massRow stageRow2 0.977) 0.977 (17/5) 96 24 = 349942 :=
  section_step (off:=12) (len:=12) (v:=118937) (w:=231005) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount (massRow stageRow2 0.977) 0.977 (17/5) 96 36 = 574832 :=
  section_step (off:=24) (len:=12) (v:=349942) (w:=224890) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount (massRow stageRow2 0.977) 0.977 (17/5) 96 48 = 745021 :=
  section_step (off:=36) (len:=12) (v:=574832) (w:=170189) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount (massRow stageRow2 0.977) 0.977 (17/5) 96 60 = 856956 :=
  section_step (off:=48) (len:=12) (v:=745021) (w:=111935) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount (massRow stageRow2 0.977) 0.977 (17/5) 96 65 = 889677 :=
  section_step (off:=60) (len:=5) (v:=856956) (w:=32721) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2 : 0<stageRow2.mass.lo ∧ 0<stageRow2.ratio.lo ∧ ordinaryGood stageRow2 0.977 (17/5) 1000 ⟨96,65,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt2Part5]
  decide +kernel

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.189583⟩,⟨20.04219,20.48438⟩⟩

private theorem stageReceipt3Part0 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 12 = 20528 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=20528) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 24 = 74044 :=
  section_step (off:=12) (len:=12) (v:=20528) (w:=53516) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 36 = 149667 :=
  section_step (off:=24) (len:=12) (v:=74044) (w:=75623) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 48 = 238174 :=
  section_step (off:=36) (len:=12) (v:=149667) (w:=88507) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 60 = 332038 :=
  section_step (off:=48) (len:=12) (v:=238174) (w:=93864) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 72 = 425385 :=
  section_step (off:=60) (len:=12) (v:=332038) (w:=93347) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3Part6 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 84 = 513900 :=
  section_step (off:=72) (len:=12) (v:=425385) (w:=88515) stageReceipt3Part5 (by decide +kernel)

private theorem stageReceipt3Part7 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 96 = 594673 :=
  section_step (off:=84) (len:=12) (v:=513900) (w:=80773) stageReceipt3Part6 (by decide +kernel)

private theorem stageReceipt3Part8 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 108 = 665998 :=
  section_step (off:=96) (len:=12) (v:=594673) (w:=71325) stageReceipt3Part7 (by decide +kernel)

private theorem stageReceipt3Part9 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 120 = 727162 :=
  section_step (off:=108) (len:=12) (v:=665998) (w:=61164) stageReceipt3Part8 (by decide +kernel)

private theorem stageReceipt3Part10 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 132 = 778272 :=
  section_step (off:=120) (len:=12) (v:=727162) (w:=51110) stageReceipt3Part9 (by decide +kernel)

private theorem stageReceipt3Part11 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 144 = 820598 :=
  section_step (off:=132) (len:=12) (v:=778272) (w:=42326) stageReceipt3Part10 (by decide +kernel)

private theorem stageReceipt3Part12 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 156 = 855109 :=
  section_step (off:=144) (len:=12) (v:=820598) (w:=34511) stageReceipt3Part11 (by decide +kernel)

private theorem stageReceipt3Part13 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 168 = 882705 :=
  section_step (off:=156) (len:=12) (v:=855109) (w:=27596) stageReceipt3Part12 (by decide +kernel)

private theorem stageReceipt3Part14 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 180 = 904354 :=
  section_step (off:=168) (len:=12) (v:=882705) (w:=21649) stageReceipt3Part13 (by decide +kernel)

private theorem stageReceipt3Part15 : prefixAmount (massRow stageRow3 0.977) 0.977 (17/5) 256 192 = 921023 :=
  section_step (off:=180) (len:=12) (v:=904354) (w:=16669) stageReceipt3Part14 (by decide +kernel)

private theorem stageReceipt3 : 0<stageRow3.mass.lo ∧ 0<stageRow3.ratio.lo ∧ ordinaryGood stageRow3 0.977 (17/5) 1000 ⟨256,192,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt3Part15]
  decide +kernel

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.189583,0.2125⟩,⟨20.04219,20.48438⟩⟩

private theorem stageReceipt4Part0 : prefixAmount (massRow stageRow4 0.977) 0.977 (17/5) 96 12 = 120792 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=120792) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount (massRow stageRow4 0.977) 0.977 (17/5) 96 24 = 353047 :=
  section_step (off:=12) (len:=12) (v:=120792) (w:=232255) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount (massRow stageRow4 0.977) 0.977 (17/5) 96 36 = 576352 :=
  section_step (off:=24) (len:=12) (v:=353047) (w:=223305) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount (massRow stageRow4 0.977) 0.977 (17/5) 96 48 = 742958 :=
  section_step (off:=36) (len:=12) (v:=576352) (w:=166606) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount (massRow stageRow4 0.977) 0.977 (17/5) 96 60 = 850848 :=
  section_step (off:=48) (len:=12) (v:=742958) (w:=107890) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount (massRow stageRow4 0.977) 0.977 (17/5) 96 68 = 897472 :=
  section_step (off:=60) (len:=8) (v:=850848) (w:=46624) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4 : 0<stageRow4.mass.lo ∧ 0<stageRow4.ratio.lo ∧ ordinaryGood stageRow4 0.977 (17/5) 1000 ⟨96,68,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt4Part5]
  decide +kernel

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨19.6,20.48438⟩⟩

private theorem stageReceipt5Part0 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 12 = 5322 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5322) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 24 = 20012 :=
  section_step (off:=12) (len:=12) (v:=5322) (w:=14690) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 36 = 42355 :=
  section_step (off:=24) (len:=12) (v:=20012) (w:=22343) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 48 = 70842 :=
  section_step (off:=36) (len:=12) (v:=42355) (w:=28487) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 60 = 104156 :=
  section_step (off:=48) (len:=12) (v:=70842) (w:=33314) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 72 = 141149 :=
  section_step (off:=60) (len:=12) (v:=104156) (w:=36993) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5Part6 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 84 = 180817 :=
  section_step (off:=72) (len:=12) (v:=141149) (w:=39668) stageReceipt5Part5 (by decide +kernel)

private theorem stageReceipt5Part7 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 96 = 222296 :=
  section_step (off:=84) (len:=12) (v:=180817) (w:=41479) stageReceipt5Part6 (by decide +kernel)

private theorem stageReceipt5Part8 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 108 = 264846 :=
  section_step (off:=96) (len:=12) (v:=222296) (w:=42550) stageReceipt5Part7 (by decide +kernel)

private theorem stageReceipt5Part9 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 120 = 307835 :=
  section_step (off:=108) (len:=12) (v:=264846) (w:=42989) stageReceipt5Part8 (by decide +kernel)

private theorem stageReceipt5Part10 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 132 = 350723 :=
  section_step (off:=120) (len:=12) (v:=307835) (w:=42888) stageReceipt5Part9 (by decide +kernel)

private theorem stageReceipt5Part11 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 144 = 393062 :=
  section_step (off:=132) (len:=12) (v:=350723) (w:=42339) stageReceipt5Part10 (by decide +kernel)

private theorem stageReceipt5Part12 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 156 = 434481 :=
  section_step (off:=144) (len:=12) (v:=393062) (w:=41419) stageReceipt5Part11 (by decide +kernel)

private theorem stageReceipt5Part13 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 168 = 474678 :=
  section_step (off:=156) (len:=12) (v:=434481) (w:=40197) stageReceipt5Part12 (by decide +kernel)

private theorem stageReceipt5Part14 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 180 = 513412 :=
  section_step (off:=168) (len:=12) (v:=474678) (w:=38734) stageReceipt5Part13 (by decide +kernel)

private theorem stageReceipt5Part15 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 192 = 550494 :=
  section_step (off:=180) (len:=12) (v:=513412) (w:=37082) stageReceipt5Part14 (by decide +kernel)

private theorem stageReceipt5Part16 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 204 = 585786 :=
  section_step (off:=192) (len:=12) (v:=550494) (w:=35292) stageReceipt5Part15 (by decide +kernel)

private theorem stageReceipt5Part17 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 216 = 619193 :=
  section_step (off:=204) (len:=12) (v:=585786) (w:=33407) stageReceipt5Part16 (by decide +kernel)

private theorem stageReceipt5Part18 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 228 = 650652 :=
  section_step (off:=216) (len:=12) (v:=619193) (w:=31459) stageReceipt5Part17 (by decide +kernel)

private theorem stageReceipt5Part19 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 240 = 680134 :=
  section_step (off:=228) (len:=12) (v:=650652) (w:=29482) stageReceipt5Part18 (by decide +kernel)

private theorem stageReceipt5Part20 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 252 = 707637 :=
  section_step (off:=240) (len:=12) (v:=680134) (w:=27503) stageReceipt5Part19 (by decide +kernel)

private theorem stageReceipt5Part21 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 264 = 733309 :=
  section_step (off:=252) (len:=12) (v:=707637) (w:=25672) stageReceipt5Part20 (by decide +kernel)

private theorem stageReceipt5Part22 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 276 = 757555 :=
  section_step (off:=264) (len:=12) (v:=733309) (w:=24246) stageReceipt5Part21 (by decide +kernel)

private theorem stageReceipt5Part23 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 288 = 780423 :=
  section_step (off:=276) (len:=12) (v:=757555) (w:=22868) stageReceipt5Part22 (by decide +kernel)

private theorem stageReceipt5Part24 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 300 = 801948 :=
  section_step (off:=288) (len:=12) (v:=780423) (w:=21525) stageReceipt5Part23 (by decide +kernel)

private theorem stageReceipt5Part25 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 312 = 822167 :=
  section_step (off:=300) (len:=12) (v:=801948) (w:=20219) stageReceipt5Part24 (by decide +kernel)

private theorem stageReceipt5Part26 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 324 = 841125 :=
  section_step (off:=312) (len:=12) (v:=822167) (w:=18958) stageReceipt5Part25 (by decide +kernel)

private theorem stageReceipt5Part27 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 336 = 858868 :=
  section_step (off:=324) (len:=12) (v:=841125) (w:=17743) stageReceipt5Part26 (by decide +kernel)

private theorem stageReceipt5Part28 : prefixAmount (massRow stageRow5 0.977) 0.977 (17/5) 512 343 = 868675 :=
  section_step (off:=336) (len:=7) (v:=858868) (w:=9807) stageReceipt5Part27 (by decide +kernel)

private theorem stageReceipt5 : 0<stageRow5.mass.lo ∧ 0<stageRow5.ratio.lo ∧ ordinaryGood stageRow5 0.977 (17/5) 1000 ⟨512,343,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt5Part28]
  decide +kernel

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.189583⟩,⟨20.48438,20.92657⟩⟩

private theorem stageReceipt6Part0 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 12 = 36016 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=36016) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 24 = 124817 :=
  section_step (off:=12) (len:=12) (v:=36016) (w:=88801) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 36 = 241734 :=
  section_step (off:=24) (len:=12) (v:=124817) (w:=116917) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 48 = 367770 :=
  section_step (off:=36) (len:=12) (v:=241734) (w:=126036) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 60 = 489441 :=
  section_step (off:=48) (len:=12) (v:=367770) (w:=121671) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 72 = 598236 :=
  section_step (off:=60) (len:=12) (v:=489441) (w:=108795) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6Part6 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 84 = 689797 :=
  section_step (off:=72) (len:=12) (v:=598236) (w:=91561) stageReceipt6Part5 (by decide +kernel)

private theorem stageReceipt6Part7 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 96 = 762949 :=
  section_step (off:=84) (len:=12) (v:=689797) (w:=73152) stageReceipt6Part6 (by decide +kernel)

private theorem stageReceipt6Part8 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 108 = 819515 :=
  section_step (off:=96) (len:=12) (v:=762949) (w:=56566) stageReceipt6Part7 (by decide +kernel)

private theorem stageReceipt6Part9 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 120 = 862262 :=
  section_step (off:=108) (len:=12) (v:=819515) (w:=42747) stageReceipt6Part8 (by decide +kernel)

private theorem stageReceipt6Part10 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 132 = 893450 :=
  section_step (off:=120) (len:=12) (v:=862262) (w:=31188) stageReceipt6Part9 (by decide +kernel)

private theorem stageReceipt6Part11 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 144 = 915447 :=
  section_step (off:=132) (len:=12) (v:=893450) (w:=21997) stageReceipt6Part10 (by decide +kernel)

private theorem stageReceipt6Part12 : prefixAmount (massRow stageRow6 0.977) 0.977 (17/5) 192 149 = 922536 :=
  section_step (off:=144) (len:=5) (v:=915447) (w:=7089) stageReceipt6Part11 (by decide +kernel)

private theorem stageReceipt6 : 0<stageRow6.mass.lo ∧ 0<stageRow6.ratio.lo ∧ ordinaryGood stageRow6 0.977 (17/5) 1000 ⟨192,149,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt6Part12]
  decide +kernel

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.189583,0.2125⟩,⟨20.48438,20.92657⟩⟩

private theorem stageReceipt7Part0 : prefixAmount (massRow stageRow7 0.977) 0.977 (17/5) 96 12 = 122617 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=122617) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount (massRow stageRow7 0.977) 0.977 (17/5) 96 24 = 356025 :=
  section_step (off:=12) (len:=12) (v:=122617) (w:=233408) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount (massRow stageRow7 0.977) 0.977 (17/5) 96 36 = 577658 :=
  section_step (off:=24) (len:=12) (v:=356025) (w:=221633) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount (massRow stageRow7 0.977) 0.977 (17/5) 96 48 = 740684 :=
  section_step (off:=36) (len:=12) (v:=577658) (w:=163026) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount (massRow stageRow7 0.977) 0.977 (17/5) 96 60 = 844632 :=
  section_step (off:=48) (len:=12) (v:=740684) (w:=103948) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount (massRow stageRow7 0.977) 0.977 (17/5) 96 71 = 901474 :=
  section_step (off:=60) (len:=11) (v:=844632) (w:=56842) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7 : 0<stageRow7.mass.lo ∧ 0<stageRow7.ratio.lo ∧ ordinaryGood stageRow7 0.977 (17/5) 1000 ⟨96,71,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt7Part5]
  decide +kernel

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨20.92657,21.36875⟩⟩

private theorem stageReceipt8Part0 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 12 = 21325 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=21325) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 24 = 76556 :=
  section_step (off:=12) (len:=12) (v:=21325) (w:=55231) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 36 = 154015 :=
  section_step (off:=24) (len:=12) (v:=76556) (w:=77459) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 48 = 243931 :=
  section_step (off:=36) (len:=12) (v:=154015) (w:=89916) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 60 = 338453 :=
  section_step (off:=48) (len:=12) (v:=243931) (w:=94522) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 72 = 431576 :=
  section_step (off:=60) (len:=12) (v:=338453) (w:=93123) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8Part6 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 84 = 518999 :=
  section_step (off:=72) (len:=12) (v:=431576) (w:=87423) stageReceipt8Part5 (by decide +kernel)

private theorem stageReceipt8Part7 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 96 = 597929 :=
  section_step (off:=84) (len:=12) (v:=518999) (w:=78930) stageReceipt8Part6 (by decide +kernel)

private theorem stageReceipt8Part8 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 108 = 666843 :=
  section_step (off:=96) (len:=12) (v:=597929) (w:=68914) stageReceipt8Part7 (by decide +kernel)

private theorem stageReceipt8Part9 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 120 = 725234 :=
  section_step (off:=108) (len:=12) (v:=666843) (w:=58391) stageReceipt8Part8 (by decide +kernel)

private theorem stageReceipt8Part10 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 132 = 773470 :=
  section_step (off:=120) (len:=12) (v:=725234) (w:=48236) stageReceipt8Part9 (by decide +kernel)

private theorem stageReceipt8Part11 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 144 = 813641 :=
  section_step (off:=132) (len:=12) (v:=773470) (w:=40171) stageReceipt8Part10 (by decide +kernel)

private theorem stageReceipt8Part12 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 156 = 846866 :=
  section_step (off:=144) (len:=12) (v:=813641) (w:=33225) stageReceipt8Part11 (by decide +kernel)

private theorem stageReceipt8Part13 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 168 = 873910 :=
  section_step (off:=156) (len:=12) (v:=846866) (w:=27044) stageReceipt8Part12 (by decide +kernel)

private theorem stageReceipt8Part14 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 180 = 895583 :=
  section_step (off:=168) (len:=12) (v:=873910) (w:=21673) stageReceipt8Part13 (by decide +kernel)

private theorem stageReceipt8Part15 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 192 = 912689 :=
  section_step (off:=180) (len:=12) (v:=895583) (w:=17106) stageReceipt8Part14 (by decide +kernel)

private theorem stageReceipt8Part16 : prefixAmount (massRow stageRow8 0.977) 0.977 (17/5) 256 198 = 919868 :=
  section_step (off:=192) (len:=6) (v:=912689) (w:=7179) stageReceipt8Part15 (by decide +kernel)

private theorem stageReceipt8 : 0<stageRow8.mass.lo ∧ 0<stageRow8.ratio.lo ∧ ordinaryGood stageRow8 0.977 (17/5) 1000 ⟨256,198,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt8Part16]
  decide +kernel

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨20.48438,21.36875⟩⟩

private theorem stageReceipt9Part0 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 12 = 35622 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=35622) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 24 = 120256 :=
  section_step (off:=12) (len:=12) (v:=35622) (w:=84634) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 36 = 228600 :=
  section_step (off:=24) (len:=12) (v:=120256) (w:=108344) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 48 = 343715 :=
  section_step (off:=36) (len:=12) (v:=228600) (w:=115115) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 60 = 454798 :=
  section_step (off:=48) (len:=12) (v:=343715) (w:=111083) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 72 = 555506 :=
  section_step (off:=60) (len:=12) (v:=454798) (w:=100708) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9Part6 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 84 = 642675 :=
  section_step (off:=72) (len:=12) (v:=555506) (w:=87169) stageReceipt9Part5 (by decide +kernel)

private theorem stageReceipt9Part7 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 96 = 715327 :=
  section_step (off:=84) (len:=12) (v:=642675) (w:=72652) stageReceipt9Part6 (by decide +kernel)

private theorem stageReceipt9Part8 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 108 = 775659 :=
  section_step (off:=96) (len:=12) (v:=715327) (w:=60332) stageReceipt9Part7 (by decide +kernel)

private theorem stageReceipt9Part9 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 120 = 826365 :=
  section_step (off:=108) (len:=12) (v:=775659) (w:=50706) stageReceipt9Part8 (by decide +kernel)

private theorem stageReceipt9Part10 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 132 = 868401 :=
  section_step (off:=120) (len:=12) (v:=826365) (w:=42036) stageReceipt9Part9 (by decide +kernel)

private theorem stageReceipt9Part11 : prefixAmount (massRow stageRow9 0.977) 0.977 (17/5) 192 136 = 880666 :=
  section_step (off:=132) (len:=4) (v:=868401) (w:=12265) stageReceipt9Part10 (by decide +kernel)

private theorem stageReceipt9 : 0<stageRow9.mass.lo ∧ 0<stageRow9.ratio.lo ∧ ordinaryGood stageRow9 0.977 (17/5) 1000 ⟨192,136,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt9Part11]
  decide +kernel

private abbrev stageRow10 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨19.6,20.48438⟩⟩

private theorem stageReceipt10Part0 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 12 = 68738 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=68738) (by rfl) (by decide +kernel)

private theorem stageReceipt10Part1 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 24 = 209461 :=
  section_step (off:=12) (len:=12) (v:=68738) (w:=140723) stageReceipt10Part0 (by decide +kernel)

private theorem stageReceipt10Part2 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 36 = 364960 :=
  section_step (off:=24) (len:=12) (v:=209461) (w:=155499) stageReceipt10Part1 (by decide +kernel)

private theorem stageReceipt10Part3 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 48 = 509736 :=
  section_step (off:=36) (len:=12) (v:=364960) (w:=144776) stageReceipt10Part2 (by decide +kernel)

private theorem stageReceipt10Part4 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 60 = 633881 :=
  section_step (off:=48) (len:=12) (v:=509736) (w:=124145) stageReceipt10Part3 (by decide +kernel)

private theorem stageReceipt10Part5 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 72 = 738714 :=
  section_step (off:=60) (len:=12) (v:=633881) (w:=104833) stageReceipt10Part4 (by decide +kernel)

private theorem stageReceipt10Part6 : prefixAmount (massRow stageRow10 0.977) 0.977 (17/5) 128 82 = 822121 :=
  section_step (off:=72) (len:=10) (v:=738714) (w:=83407) stageReceipt10Part5 (by decide +kernel)

private theorem stageReceipt10 : 0<stageRow10.mass.lo ∧ 0<stageRow10.ratio.lo ∧ ordinaryGood stageRow10 0.977 (17/5) 1000 ⟨128,82,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt10Part6]
  decide +kernel

private abbrev stageRow11 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨20.48438,21.36875⟩⟩

private theorem stageReceipt11Part0 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 12 = 70827 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=70827) (by rfl) (by decide +kernel)

private theorem stageReceipt11Part1 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 24 = 213276 :=
  section_step (off:=12) (len:=12) (v:=70827) (w:=142449) stageReceipt11Part0 (by decide +kernel)

private theorem stageReceipt11Part2 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 36 = 367696 :=
  section_step (off:=24) (len:=12) (v:=213276) (w:=154420) stageReceipt11Part1 (by decide +kernel)

private theorem stageReceipt11Part3 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 48 = 508755 :=
  section_step (off:=36) (len:=12) (v:=367696) (w:=141059) stageReceipt11Part2 (by decide +kernel)

private theorem stageReceipt11Part4 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 60 = 627447 :=
  section_step (off:=48) (len:=12) (v:=508755) (w:=118692) stageReceipt11Part3 (by decide +kernel)

private theorem stageReceipt11Part5 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 72 = 725935 :=
  section_step (off:=60) (len:=12) (v:=627447) (w:=98488) stageReceipt11Part4 (by decide +kernel)

private theorem stageReceipt11Part6 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 84 = 818840 :=
  section_step (off:=72) (len:=12) (v:=725935) (w:=92905) stageReceipt11Part5 (by decide +kernel)

private theorem stageReceipt11Part7 : prefixAmount (massRow stageRow11 0.977) 0.977 (17/5) 128 85 = 826480 :=
  section_step (off:=84) (len:=1) (v:=818840) (w:=7640) stageReceipt11Part6 (by decide +kernel)

private theorem stageReceipt11 : 0<stageRow11.mass.lo ∧ 0<stageRow11.ratio.lo ∧ ordinaryGood stageRow11 0.977 (17/5) 1000 ⟨128,85,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt11Part7]
  decide +kernel

private abbrev stageRow13 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨21.36875,21.81094⟩⟩

private theorem stageReceipt13Part0 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 12 = 37326 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=37326) (by rfl) (by decide +kernel)

private theorem stageReceipt13Part1 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 24 = 128551 :=
  section_step (off:=12) (len:=12) (v:=37326) (w:=91225) stageReceipt13Part0 (by decide +kernel)

private theorem stageReceipt13Part2 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 36 = 247396 :=
  section_step (off:=24) (len:=12) (v:=128551) (w:=118845) stageReceipt13Part1 (by decide +kernel)

private theorem stageReceipt13Part3 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 48 = 374025 :=
  section_step (off:=36) (len:=12) (v:=247396) (w:=126629) stageReceipt13Part2 (by decide +kernel)

private theorem stageReceipt13Part4 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 60 = 494721 :=
  section_step (off:=48) (len:=12) (v:=374025) (w:=120696) stageReceipt13Part3 (by decide +kernel)

private theorem stageReceipt13Part5 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 72 = 601158 :=
  section_step (off:=60) (len:=12) (v:=494721) (w:=106437) stageReceipt13Part4 (by decide +kernel)

private theorem stageReceipt13Part6 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 84 = 689397 :=
  section_step (off:=72) (len:=12) (v:=601158) (w:=88239) stageReceipt13Part5 (by decide +kernel)

private theorem stageReceipt13Part7 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 96 = 758759 :=
  section_step (off:=84) (len:=12) (v:=689397) (w:=69362) stageReceipt13Part6 (by decide +kernel)

private theorem stageReceipt13Part8 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 108 = 812294 :=
  section_step (off:=96) (len:=12) (v:=758759) (w:=53535) stageReceipt13Part7 (by decide +kernel)

private theorem stageReceipt13Part9 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 120 = 853552 :=
  section_step (off:=108) (len:=12) (v:=812294) (w:=41258) stageReceipt13Part8 (by decide +kernel)

private theorem stageReceipt13Part10 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 132 = 884451 :=
  section_step (off:=120) (len:=12) (v:=853552) (w:=30899) stageReceipt13Part9 (by decide +kernel)

private theorem stageReceipt13Part11 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 144 = 906958 :=
  section_step (off:=132) (len:=12) (v:=884451) (w:=22507) stageReceipt13Part10 (by decide +kernel)

private theorem stageReceipt13Part12 : prefixAmount (massRow stageRow13 0.977) 0.977 (17/5) 192 153 = 919807 :=
  section_step (off:=144) (len:=9) (v:=906958) (w:=12849) stageReceipt13Part11 (by decide +kernel)

private theorem stageReceipt13 : 0<stageRow13.mass.lo ∧ 0<stageRow13.ratio.lo ∧ ordinaryGood stageRow13 0.977 (17/5) 1000 ⟨192,153,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt13Part12]
  decide +kernel

private abbrev stageRow14 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨21.81094,22.25312⟩⟩

private theorem stageReceipt14Part0 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 12 = 79657 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=79657) (by rfl) (by decide +kernel)

private theorem stageReceipt14Part1 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 24 = 251572 :=
  section_step (off:=12) (len:=12) (v:=79657) (w:=171915) stageReceipt14Part0 (by decide +kernel)

private theorem stageReceipt14Part2 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 36 = 441225 :=
  section_step (off:=24) (len:=12) (v:=251572) (w:=189653) stageReceipt14Part1 (by decide +kernel)

private theorem stageReceipt14Part3 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 48 = 606272 :=
  section_step (off:=36) (len:=12) (v:=441225) (w:=165047) stageReceipt14Part2 (by decide +kernel)

private theorem stageReceipt14Part4 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 60 = 729952 :=
  section_step (off:=48) (len:=12) (v:=606272) (w:=123680) stageReceipt14Part3 (by decide +kernel)

private theorem stageReceipt14Part5 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 72 = 813779 :=
  section_step (off:=60) (len:=12) (v:=729952) (w:=83827) stageReceipt14Part4 (by decide +kernel)

private theorem stageReceipt14Part6 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 84 = 869595 :=
  section_step (off:=72) (len:=12) (v:=813779) (w:=55816) stageReceipt14Part5 (by decide +kernel)

private theorem stageReceipt14Part7 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 96 = 904648 :=
  section_step (off:=84) (len:=12) (v:=869595) (w:=35053) stageReceipt14Part6 (by decide +kernel)

private theorem stageReceipt14Part8 : prefixAmount (massRow stageRow14 0.977) 0.977 (17/5) 128 105 = 921951 :=
  section_step (off:=96) (len:=9) (v:=904648) (w:=17303) stageReceipt14Part7 (by decide +kernel)

private theorem stageReceipt14 : 0<stageRow14.mass.lo ∧ 0<stageRow14.ratio.lo ∧ ordinaryGood stageRow14 0.977 (17/5) 1000 ⟨128,105,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt14Part8]
  decide +kernel

private abbrev stageRow15 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨21.36875,22.25312⟩⟩

private theorem stageReceipt15Part0 : prefixAmount (massRow stageRow15 0.977) 0.977 (17/5) 96 12 = 125032 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=125032) (by rfl) (by decide +kernel)

private theorem stageReceipt15Part1 : prefixAmount (massRow stageRow15 0.977) 0.977 (17/5) 96 24 = 352560 :=
  section_step (off:=12) (len:=12) (v:=125032) (w:=227528) stageReceipt15Part0 (by decide +kernel)

private theorem stageReceipt15Part2 : prefixAmount (massRow stageRow15 0.977) 0.977 (17/5) 96 36 = 563061 :=
  section_step (off:=24) (len:=12) (v:=352560) (w:=210501) stageReceipt15Part1 (by decide +kernel)

private theorem stageReceipt15Part3 : prefixAmount (massRow stageRow15 0.977) 0.977 (17/5) 96 48 = 717798 :=
  section_step (off:=36) (len:=12) (v:=563061) (w:=154737) stageReceipt15Part2 (by decide +kernel)

private theorem stageReceipt15Part4 : prefixAmount (massRow stageRow15 0.977) 0.977 (17/5) 96 60 = 822213 :=
  section_step (off:=48) (len:=12) (v:=717798) (w:=104415) stageReceipt15Part3 (by decide +kernel)

private theorem stageReceipt15Part5 : prefixAmount (massRow stageRow15 0.977) 0.977 (17/5) 96 72 = 892316 :=
  section_step (off:=60) (len:=12) (v:=822213) (w:=70103) stageReceipt15Part4 (by decide +kernel)

private theorem stageReceipt15 : 0<stageRow15.mass.lo ∧ 0<stageRow15.ratio.lo ∧ ordinaryGood stageRow15 0.977 (17/5) 1000 ⟨96,72,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt15Part5]
  decide +kernel

private abbrev stageRow16 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨22.25312,23.1375⟩⟩

private theorem stageReceipt16Part0 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 12 = 39372 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=39372) (by rfl) (by decide +kernel)

private theorem stageReceipt16Part1 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 24 = 134754 :=
  section_step (off:=12) (len:=12) (v:=39372) (w:=95382) stageReceipt16Part0 (by decide +kernel)

private theorem stageReceipt16Part2 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 36 = 257711 :=
  section_step (off:=24) (len:=12) (v:=134754) (w:=122957) stageReceipt16Part1 (by decide +kernel)

private theorem stageReceipt16Part3 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 48 = 387205 :=
  section_step (off:=36) (len:=12) (v:=257711) (w:=129494) stageReceipt16Part2 (by decide +kernel)

private theorem stageReceipt16Part4 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 60 = 509068 :=
  section_step (off:=48) (len:=12) (v:=387205) (w:=121863) stageReceipt16Part3 (by decide +kernel)

private theorem stageReceipt16Part5 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 72 = 615053 :=
  section_step (off:=60) (len:=12) (v:=509068) (w:=105985) stageReceipt16Part4 (by decide +kernel)

private theorem stageReceipt16Part6 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 84 = 701608 :=
  section_step (off:=72) (len:=12) (v:=615053) (w:=86555) stageReceipt16Part5 (by decide +kernel)

private theorem stageReceipt16Part7 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 96 = 768554 :=
  section_step (off:=84) (len:=12) (v:=701608) (w:=66946) stageReceipt16Part6 (by decide +kernel)

private theorem stageReceipt16Part8 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 108 = 819385 :=
  section_step (off:=96) (len:=12) (v:=768554) (w:=50831) stageReceipt16Part7 (by decide +kernel)

private theorem stageReceipt16Part9 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 120 = 857949 :=
  section_step (off:=108) (len:=12) (v:=819385) (w:=38564) stageReceipt16Part8 (by decide +kernel)

private theorem stageReceipt16Part10 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 132 = 886357 :=
  section_step (off:=120) (len:=12) (v:=857949) (w:=28408) stageReceipt16Part9 (by decide +kernel)

private theorem stageReceipt16Part11 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 144 = 906698 :=
  section_step (off:=132) (len:=12) (v:=886357) (w:=20341) stageReceipt16Part10 (by decide +kernel)

private theorem stageReceipt16Part12 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 156 = 921438 :=
  section_step (off:=144) (len:=12) (v:=906698) (w:=14740) stageReceipt16Part11 (by decide +kernel)

private theorem stageReceipt16Part13 : prefixAmount (massRow stageRow16 0.977) 0.977 (17/5) 192 162 = 927360 :=
  section_step (off:=156) (len:=6) (v:=921438) (w:=5922) stageReceipt16Part12 (by decide +kernel)

private theorem stageReceipt16 : 0<stageRow16.mass.lo ∧ 0<stageRow16.ratio.lo ∧ ordinaryGood stageRow16 0.977 (17/5) 1000 ⟨192,162,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt16Part13]
  decide +kernel

private abbrev stageRow17 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨22.25312,23.1375⟩⟩

private theorem stageReceipt17Part0 : prefixAmount (massRow stageRow17 0.977) 0.977 (17/5) 64 12 = 243627 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=243627) (by rfl) (by decide +kernel)

private theorem stageReceipt17Part1 : prefixAmount (massRow stageRow17 0.977) 0.977 (17/5) 64 24 = 570674 :=
  section_step (off:=12) (len:=12) (v:=243627) (w:=327047) stageReceipt17Part0 (by decide +kernel)

private theorem stageReceipt17Part2 : prefixAmount (massRow stageRow17 0.977) 0.977 (17/5) 64 36 = 774377 :=
  section_step (off:=24) (len:=12) (v:=570674) (w:=203703) stageReceipt17Part1 (by decide +kernel)

private theorem stageReceipt17Part3 : prefixAmount (massRow stageRow17 0.977) 0.977 (17/5) 64 48 = 882847 :=
  section_step (off:=36) (len:=12) (v:=774377) (w:=108470) stageReceipt17Part2 (by decide +kernel)

private theorem stageReceipt17Part4 : prefixAmount (massRow stageRow17 0.977) 0.977 (17/5) 64 50 = 895008 :=
  section_step (off:=48) (len:=2) (v:=882847) (w:=12161) stageReceipt17Part3 (by decide +kernel)

private theorem stageReceipt17 : 0<stageRow17.mass.lo ∧ 0<stageRow17.ratio.lo ∧ ordinaryGood stageRow17 0.977 (17/5) 1000 ⟨64,50,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt17Part4]
  decide +kernel

private abbrev stageRow18 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨21.36875,22.25312⟩⟩

private theorem stageReceipt18Part0 : prefixAmount (massRow stageRow18 0.977) 0.977 (17/5) 96 12 = 117950 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=117950) (by rfl) (by decide +kernel)

private theorem stageReceipt18Part1 : prefixAmount (massRow stageRow18 0.977) 0.977 (17/5) 96 24 = 322131 :=
  section_step (off:=12) (len:=12) (v:=117950) (w:=204181) stageReceipt18Part0 (by decide +kernel)

private theorem stageReceipt18Part2 : prefixAmount (massRow stageRow18 0.977) 0.977 (17/5) 96 36 = 510610 :=
  section_step (off:=24) (len:=12) (v:=322131) (w:=188479) stageReceipt18Part1 (by decide +kernel)

private theorem stageReceipt18Part3 : prefixAmount (massRow stageRow18 0.977) 0.977 (17/5) 96 48 = 657118 :=
  section_step (off:=36) (len:=12) (v:=510610) (w:=146508) stageReceipt18Part2 (by decide +kernel)

private theorem stageReceipt18Part4 : prefixAmount (massRow stageRow18 0.977) 0.977 (17/5) 96 60 = 775515 :=
  section_step (off:=48) (len:=12) (v:=657118) (w:=118397) stageReceipt18Part3 (by decide +kernel)

private theorem stageReceipt18Part5 : prefixAmount (massRow stageRow18 0.977) 0.977 (17/5) 96 66 = 832241 :=
  section_step (off:=60) (len:=6) (v:=775515) (w:=56726) stageReceipt18Part4 (by decide +kernel)

private theorem stageReceipt18 : 0<stageRow18.mass.lo ∧ 0<stageRow18.ratio.lo ∧ ordinaryGood stageRow18 0.977 (17/5) 1000 ⟨96,66,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt18Part5]
  decide +kernel

private abbrev stageRow22 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨23.1375,24.02188⟩⟩

private theorem stageReceipt22Part0 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 12 = 139889 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=139889) (by rfl) (by decide +kernel)

private theorem stageReceipt22Part1 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 24 = 397415 :=
  section_step (off:=12) (len:=12) (v:=139889) (w:=257526) stageReceipt22Part0 (by decide +kernel)

private theorem stageReceipt22Part2 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 36 = 624647 :=
  section_step (off:=24) (len:=12) (v:=397415) (w:=227232) stageReceipt22Part1 (by decide +kernel)

private theorem stageReceipt22Part3 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 48 = 773664 :=
  section_step (off:=36) (len:=12) (v:=624647) (w:=149017) stageReceipt22Part2 (by decide +kernel)

private theorem stageReceipt22Part4 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 60 = 857660 :=
  section_step (off:=48) (len:=12) (v:=773664) (w:=83996) stageReceipt22Part3 (by decide +kernel)

private theorem stageReceipt22Part5 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 72 = 902074 :=
  section_step (off:=60) (len:=12) (v:=857660) (w:=44414) stageReceipt22Part4 (by decide +kernel)

private theorem stageReceipt22Part6 : prefixAmount (massRow stageRow22 0.977) 0.977 (17/5) 96 84 = 924846 :=
  section_step (off:=72) (len:=12) (v:=902074) (w:=22772) stageReceipt22Part5 (by decide +kernel)

private theorem stageReceipt22 : 0<stageRow22.mass.lo ∧ 0<stageRow22.ratio.lo ∧ ordinaryGood stageRow22 0.977 (17/5) 1000 ⟨96,84,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt22Part6]
  decide +kernel

private abbrev stageRow23 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨24.02188,24.90625⟩⟩

private theorem stageReceipt23Part0 : prefixAmount (massRow stageRow23 0.977) 0.977 (17/5) 64 12 = 274498 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=274498) (by rfl) (by decide +kernel)

private theorem stageReceipt23Part1 : prefixAmount (massRow stageRow23 0.977) 0.977 (17/5) 64 24 = 634409 :=
  section_step (off:=12) (len:=12) (v:=274498) (w:=359911) stageReceipt23Part0 (by decide +kernel)

private theorem stageReceipt23Part2 : prefixAmount (massRow stageRow23 0.977) 0.977 (17/5) 64 36 = 824528 :=
  section_step (off:=24) (len:=12) (v:=634409) (w:=190119) stageReceipt23Part1 (by decide +kernel)

private theorem stageReceipt23Part3 : prefixAmount (massRow stageRow23 0.977) 0.977 (17/5) 64 48 = 898472 :=
  section_step (off:=36) (len:=12) (v:=824528) (w:=73944) stageReceipt23Part2 (by decide +kernel)

private theorem stageReceipt23Part4 : prefixAmount (massRow stageRow23 0.977) 0.977 (17/5) 64 57 = 920315 :=
  section_step (off:=48) (len:=9) (v:=898472) (w:=21843) stageReceipt23Part3 (by decide +kernel)

private theorem stageReceipt23 : 0<stageRow23.mass.lo ∧ 0<stageRow23.ratio.lo ∧ ordinaryGood stageRow23 0.977 (17/5) 1000 ⟨64,57,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt23Part4]
  decide +kernel

private abbrev stageRow24 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨23.1375,24.90625⟩⟩

private theorem stageReceipt24Part0 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 12 = 136133 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=136133) (by rfl) (by decide +kernel)

private theorem stageReceipt24Part1 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 24 = 373610 :=
  section_step (off:=12) (len:=12) (v:=136133) (w:=237477) stageReceipt24Part0 (by decide +kernel)

private theorem stageReceipt24Part2 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 36 = 582596 :=
  section_step (off:=24) (len:=12) (v:=373610) (w:=208986) stageReceipt24Part1 (by decide +kernel)

private theorem stageReceipt24Part3 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 48 = 728059 :=
  section_step (off:=36) (len:=12) (v:=582596) (w:=145463) stageReceipt24Part2 (by decide +kernel)

private theorem stageReceipt24Part4 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 60 = 820936 :=
  section_step (off:=48) (len:=12) (v:=728059) (w:=92877) stageReceipt24Part3 (by decide +kernel)

private theorem stageReceipt24Part5 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 72 = 880187 :=
  section_step (off:=60) (len:=12) (v:=820936) (w:=59251) stageReceipt24Part4 (by decide +kernel)

private theorem stageReceipt24Part6 : prefixAmount (massRow stageRow24 0.977) 0.977 (17/5) 96 78 = 901359 :=
  section_step (off:=72) (len:=6) (v:=880187) (w:=21172) stageReceipt24Part5 (by decide +kernel)

private theorem stageReceipt24 : 0<stageRow24.mass.lo ∧ 0<stageRow24.ratio.lo ∧ ordinaryGood stageRow24 0.977 (17/5) 1000 ⟨96,78,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt24Part6]
  decide +kernel

private abbrev stageRow25 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨23.1375,24.90625⟩⟩

private theorem stageReceipt25Part0 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 12 = 39224 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=39224) (by rfl) (by decide +kernel)

private theorem stageReceipt25Part1 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 24 = 125855 :=
  section_step (off:=12) (len:=12) (v:=39224) (w:=86631) stageReceipt25Part0 (by decide +kernel)

private theorem stageReceipt25Part2 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 36 = 229548 :=
  section_step (off:=24) (len:=12) (v:=125855) (w:=103693) stageReceipt25Part1 (by decide +kernel)

private theorem stageReceipt25Part3 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 48 = 334000 :=
  section_step (off:=36) (len:=12) (v:=229548) (w:=104452) stageReceipt25Part2 (by decide +kernel)

private theorem stageReceipt25Part4 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 60 = 430958 :=
  section_step (off:=48) (len:=12) (v:=334000) (w:=96958) stageReceipt25Part3 (by decide +kernel)

private theorem stageReceipt25Part5 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 72 = 516753 :=
  section_step (off:=60) (len:=12) (v:=430958) (w:=85795) stageReceipt25Part4 (by decide +kernel)

private theorem stageReceipt25Part6 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 84 = 590289 :=
  section_step (off:=72) (len:=12) (v:=516753) (w:=73536) stageReceipt25Part5 (by decide +kernel)

private theorem stageReceipt25Part7 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 96 = 651856 :=
  section_step (off:=84) (len:=12) (v:=590289) (w:=61567) stageReceipt25Part6 (by decide +kernel)

private theorem stageReceipt25Part8 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 108 = 705941 :=
  section_step (off:=96) (len:=12) (v:=651856) (w:=54085) stageReceipt25Part7 (by decide +kernel)

private theorem stageReceipt25Part9 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 120 = 757328 :=
  section_step (off:=108) (len:=12) (v:=705941) (w:=51387) stageReceipt25Part8 (by decide +kernel)

private theorem stageReceipt25Part10 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 132 = 807050 :=
  section_step (off:=120) (len:=12) (v:=757328) (w:=49722) stageReceipt25Part9 (by decide +kernel)

private theorem stageReceipt25Part11 : prefixAmount (massRow stageRow25 0.977) 0.977 (17/5) 192 142 = 847927 :=
  section_step (off:=132) (len:=10) (v:=807050) (w:=40877) stageReceipt25Part10 (by decide +kernel)

private theorem stageReceipt25 : 0<stageRow25.mass.lo ∧ 0<stageRow25.ratio.lo ∧ ordinaryGood stageRow25 0.977 (17/5) 1000 ⟨192,142,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt25Part11]
  decide +kernel

private abbrev stageRow27 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.258333⟩,⟨24.90625,26.675⟩⟩

private theorem stageReceipt27Part0 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 12 = 6924 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=6924) (by rfl) (by decide +kernel)

private theorem stageReceipt27Part1 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 24 = 26002 :=
  section_step (off:=12) (len:=12) (v:=6924) (w:=19078) stageReceipt27Part0 (by decide +kernel)

private theorem stageReceipt27Part2 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 36 = 54877 :=
  section_step (off:=24) (len:=12) (v:=26002) (w:=28875) stageReceipt27Part1 (by decide +kernel)

private theorem stageReceipt27Part3 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 48 = 91416 :=
  section_step (off:=36) (len:=12) (v:=54877) (w:=36539) stageReceipt27Part2 (by decide +kernel)

private theorem stageReceipt27Part4 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 60 = 133704 :=
  section_step (off:=48) (len:=12) (v:=91416) (w:=42288) stageReceipt27Part3 (by decide +kernel)

private theorem stageReceipt27Part5 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 72 = 180048 :=
  section_step (off:=60) (len:=12) (v:=133704) (w:=46344) stageReceipt27Part4 (by decide +kernel)

private theorem stageReceipt27Part6 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 84 = 228964 :=
  section_step (off:=72) (len:=12) (v:=180048) (w:=48916) stageReceipt27Part5 (by decide +kernel)

private theorem stageReceipt27Part7 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 96 = 279174 :=
  section_step (off:=84) (len:=12) (v:=228964) (w:=50210) stageReceipt27Part6 (by decide +kernel)

private theorem stageReceipt27Part8 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 108 = 329589 :=
  section_step (off:=96) (len:=12) (v:=279174) (w:=50415) stageReceipt27Part7 (by decide +kernel)

private theorem stageReceipt27Part9 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 120 = 379303 :=
  section_step (off:=108) (len:=12) (v:=329589) (w:=49714) stageReceipt27Part8 (by decide +kernel)

private theorem stageReceipt27Part10 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 132 = 427578 :=
  section_step (off:=120) (len:=12) (v:=379303) (w:=48275) stageReceipt27Part9 (by decide +kernel)

private theorem stageReceipt27Part11 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 144 = 473833 :=
  section_step (off:=132) (len:=12) (v:=427578) (w:=46255) stageReceipt27Part10 (by decide +kernel)

private theorem stageReceipt27Part12 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 156 = 517627 :=
  section_step (off:=144) (len:=12) (v:=473833) (w:=43794) stageReceipt27Part11 (by decide +kernel)

private theorem stageReceipt27Part13 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 168 = 558642 :=
  section_step (off:=156) (len:=12) (v:=517627) (w:=41015) stageReceipt27Part12 (by decide +kernel)

private theorem stageReceipt27Part14 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 180 = 596669 :=
  section_step (off:=168) (len:=12) (v:=558642) (w:=38027) stageReceipt27Part13 (by decide +kernel)

private theorem stageReceipt27Part15 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 192 = 631599 :=
  section_step (off:=180) (len:=12) (v:=596669) (w:=34930) stageReceipt27Part14 (by decide +kernel)

private theorem stageReceipt27Part16 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 204 = 663403 :=
  section_step (off:=192) (len:=12) (v:=631599) (w:=31804) stageReceipt27Part15 (by decide +kernel)

private theorem stageReceipt27Part17 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 216 = 692119 :=
  section_step (off:=204) (len:=12) (v:=663403) (w:=28716) stageReceipt27Part16 (by decide +kernel)

private theorem stageReceipt27Part18 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 228 = 717837 :=
  section_step (off:=216) (len:=12) (v:=692119) (w:=25718) stageReceipt27Part17 (by decide +kernel)

private theorem stageReceipt27Part19 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 240 = 740692 :=
  section_step (off:=228) (len:=12) (v:=717837) (w:=22855) stageReceipt27Part18 (by decide +kernel)

private theorem stageReceipt27Part20 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 252 = 760848 :=
  section_step (off:=240) (len:=12) (v:=740692) (w:=20156) stageReceipt27Part19 (by decide +kernel)

private theorem stageReceipt27Part21 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 264 = 778719 :=
  section_step (off:=252) (len:=12) (v:=760848) (w:=17871) stageReceipt27Part20 (by decide +kernel)

private theorem stageReceipt27Part22 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 276 = 795098 :=
  section_step (off:=264) (len:=12) (v:=778719) (w:=16379) stageReceipt27Part21 (by decide +kernel)

private theorem stageReceipt27Part23 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 288 = 810112 :=
  section_step (off:=276) (len:=12) (v:=795098) (w:=15014) stageReceipt27Part22 (by decide +kernel)

private theorem stageReceipt27Part24 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 300 = 823846 :=
  section_step (off:=288) (len:=12) (v:=810112) (w:=13734) stageReceipt27Part23 (by decide +kernel)

private theorem stageReceipt27Part25 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 312 = 836383 :=
  section_step (off:=300) (len:=12) (v:=823846) (w:=12537) stageReceipt27Part24 (by decide +kernel)

private theorem stageReceipt27Part26 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 324 = 847804 :=
  section_step (off:=312) (len:=12) (v:=836383) (w:=11421) stageReceipt27Part25 (by decide +kernel)

private theorem stageReceipt27Part27 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 336 = 858191 :=
  section_step (off:=324) (len:=12) (v:=847804) (w:=10387) stageReceipt27Part26 (by decide +kernel)

private theorem stageReceipt27Part28 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 348 = 867615 :=
  section_step (off:=336) (len:=12) (v:=858191) (w:=9424) stageReceipt27Part27 (by decide +kernel)

private theorem stageReceipt27Part29 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 360 = 876151 :=
  section_step (off:=348) (len:=12) (v:=867615) (w:=8536) stageReceipt27Part28 (by decide +kernel)

private theorem stageReceipt27Part30 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 372 = 883871 :=
  section_step (off:=360) (len:=12) (v:=876151) (w:=7720) stageReceipt27Part29 (by decide +kernel)

private theorem stageReceipt27Part31 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 384 = 890837 :=
  section_step (off:=372) (len:=12) (v:=883871) (w:=6966) stageReceipt27Part30 (by decide +kernel)

private theorem stageReceipt27Part32 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 396 = 897216 :=
  section_step (off:=384) (len:=12) (v:=890837) (w:=6379) stageReceipt27Part31 (by decide +kernel)

private theorem stageReceipt27Part33 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 408 = 903162 :=
  section_step (off:=396) (len:=12) (v:=897216) (w:=5946) stageReceipt27Part32 (by decide +kernel)

private theorem stageReceipt27Part34 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 420 = 908718 :=
  section_step (off:=408) (len:=12) (v:=903162) (w:=5556) stageReceipt27Part33 (by decide +kernel)

private theorem stageReceipt27Part35 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 432 = 913922 :=
  section_step (off:=420) (len:=12) (v:=908718) (w:=5204) stageReceipt27Part34 (by decide +kernel)

private theorem stageReceipt27Part36 : prefixAmount (massRow stageRow27 0.977) 0.977 (17/5) 512 441 = 917616 :=
  section_step (off:=432) (len:=9) (v:=913922) (w:=3694) stageReceipt27Part35 (by decide +kernel)

private theorem stageReceipt27 : 0<stageRow27.mass.lo ∧ 0<stageRow27.ratio.lo ∧ ordinaryGood stageRow27 0.977 (17/5) 1000 ⟨512,441,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt27Part36]
  decide +kernel

private abbrev stageRow31 : Borcea.InnerRatioGrid.Row := ⟨⟨0.14,0.15⟩,⟨(1/6),0.258333⟩,⟨26.675,28.44375⟩⟩

private theorem stageReceipt31Part0 : prefixAmount (massRow stageRow31 0.977) 0.977 (17/5) 64 12 = 297855 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=297855) (by rfl) (by decide +kernel)

private theorem stageReceipt31Part1 : prefixAmount (massRow stageRow31 0.977) 0.977 (17/5) 64 24 = 654428 :=
  section_step (off:=12) (len:=12) (v:=297855) (w:=356573) stageReceipt31Part0 (by decide +kernel)

private theorem stageReceipt31Part2 : prefixAmount (massRow stageRow31 0.977) 0.977 (17/5) 64 36 = 821478 :=
  section_step (off:=24) (len:=12) (v:=654428) (w:=167050) stageReceipt31Part1 (by decide +kernel)

private theorem stageReceipt31Part3 : prefixAmount (massRow stageRow31 0.977) 0.977 (17/5) 64 48 = 890417 :=
  section_step (off:=36) (len:=12) (v:=821478) (w:=68939) stageReceipt31Part2 (by decide +kernel)

private theorem stageReceipt31Part4 : prefixAmount (massRow stageRow31 0.977) 0.977 (17/5) 64 57 = 916534 :=
  section_step (off:=48) (len:=9) (v:=890417) (w:=26117) stageReceipt31Part3 (by decide +kernel)

private theorem stageReceipt31 : 0<stageRow31.mass.lo ∧ 0<stageRow31.ratio.lo ∧ ordinaryGood stageRow31 0.977 (17/5) 1000 ⟨64,57,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt31Part4]
  decide +kernel

theorem stage1000Small4 : OrdinaryCovered ⟨⟨0.14,0.15⟩,⟨(1/6),0.9⟩,⟨19.6,33.75⟩⟩ 0.977 (17/5) 1000 :=
  (ordinaryMass _ _ _ 26.675 _ _ _ _
    (ordinaryMass _ _ _ 23.1375 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 21.36875 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 20.48438 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 20.04219 _ _ _ _
    (ordinaryRatio _ _ _ 0.189583 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.189583⟩,⟨19.6,20.04219⟩⟩ 0.977 (17/5) 1000 ⟨512,363,0.09⟩ stageReceipt1)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.189583,0.2125⟩,⟨19.6,20.04219⟩⟩ 0.977 (17/5) 1000 ⟨96,65,0.09⟩ stageReceipt2))
    (ordinaryRatio _ _ _ 0.189583 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.189583⟩,⟨20.04219,20.48438⟩⟩ 0.977 (17/5) 1000 ⟨256,192,0.09⟩ stageReceipt3)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.189583,0.2125⟩,⟨20.04219,20.48438⟩⟩ 0.977 (17/5) 1000 ⟨96,68,0.075⟩ stageReceipt4)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨19.6,20.48438⟩⟩ 0.977 (17/5) 1000 ⟨512,343,0.075⟩ stageReceipt5))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 20.92657 _ _ _ _
    (ordinaryRatio _ _ _ 0.189583 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.189583⟩,⟨20.48438,20.92657⟩⟩ 0.977 (17/5) 1000 ⟨192,149,0.09⟩ stageReceipt6)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.189583,0.2125⟩,⟨20.48438,20.92657⟩⟩ 0.977 (17/5) 1000 ⟨96,71,0.075⟩ stageReceipt7))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨20.92657,21.36875⟩⟩ 0.977 (17/5) 1000 ⟨256,198,0.075⟩ stageReceipt8))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨20.48438,21.36875⟩⟩ 0.977 (17/5) 1000 ⟨192,136,0.075⟩ stageReceipt9)))
    (ordinaryMass _ _ _ 20.48438 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨19.6,20.48438⟩⟩ 0.977 (17/5) 1000 ⟨128,82,0.06⟩ stageReceipt10)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨20.48438,21.36875⟩⟩ 0.977 (17/5) 1000 ⟨128,85,0.06⟩ stageReceipt11)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.35,0.533333⟩,⟨19.6,21.36875⟩⟩ 0.977 (17/5) 1000 ⟨64,43,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 22.25312 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 21.81094 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨21.36875,21.81094⟩⟩ 0.977 (17/5) 1000 ⟨192,153,0.075⟩ stageReceipt13)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨21.81094,22.25312⟩⟩ 0.977 (17/5) 1000 ⟨128,105,0.075⟩ stageReceipt14))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨21.36875,22.25312⟩⟩ 0.977 (17/5) 1000 ⟨96,72,0.075⟩ stageReceipt15))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨22.25312,23.1375⟩⟩ 0.977 (17/5) 1000 ⟨192,162,0.075⟩ stageReceipt16)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨22.25312,23.1375⟩⟩ 0.977 (17/5) 1000 ⟨64,50,0.075⟩ stageReceipt17)))
    (ordinaryMass _ _ _ 22.25312 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨21.36875,22.25312⟩⟩ 0.977 (17/5) 1000 ⟨96,66,0.06⟩ stageReceipt18)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨22.25312,23.1375⟩⟩ 0.977 (17/5) 1000 ⟨64,45,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.35,0.533333⟩,⟨21.36875,23.1375⟩⟩ 0.977 (17/5) 1000 ⟨64,45,0.05⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.533333,0.9⟩,⟨19.6,23.1375⟩⟩ 0.977 (17/5) 1000 ⟨16,12,0.05⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 24.90625 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 24.02188 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨23.1375,24.02188⟩⟩ 0.977 (17/5) 1000 ⟨96,84,0.075⟩ stageReceipt22)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.2125⟩,⟨24.02188,24.90625⟩⟩ 0.977 (17/5) 1000 ⟨64,57,0.075⟩ stageReceipt23))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.2125,0.258333⟩,⟨23.1375,24.90625⟩⟩ 0.977 (17/5) 1000 ⟨96,78,0.06⟩ stageReceipt24))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨23.1375,24.90625⟩⟩ 0.977 (17/5) 1000 ⟨192,142,0.05⟩ stageReceipt25))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.35,0.533333⟩,⟨23.1375,24.90625⟩⟩ 0.977 (17/5) 1000 ⟨48,35,0.05⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.258333⟩,⟨24.90625,26.675⟩⟩ 0.977 (17/5) 1000 ⟨512,441,0.06⟩ stageReceipt27)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨24.90625,26.675⟩⟩ 0.977 (17/5) 1000 ⟨48,37,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.35,0.533333⟩,⟨24.90625,26.675⟩⟩ 0.977 (17/5) 1000 ⟨32,23,0.05⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.533333,0.9⟩,⟨23.1375,26.675⟩⟩ 0.977 (17/5) 1000 ⟨16,12,0.04⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 30.2125 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 28.44375 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.258333⟩,⟨26.675,28.44375⟩⟩ 0.977 (17/5) 1000 ⟨64,57,0.06⟩ stageReceipt31)
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.258333⟩,⟨28.44375,30.2125⟩⟩ 0.977 (17/5) 1000 ⟨32,29,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨26.675,30.2125⟩⟩ 0.977 (17/5) 1000 ⟨48,38,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.35,0.533333⟩,⟨26.675,30.2125⟩⟩ 0.977 (17/5) 1000 ⟨48,37,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.533333,0.9⟩,⟨26.675,30.2125⟩⟩ 0.977 (17/5) 1000 ⟨16,13,0.04⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨(1/6),0.258333⟩,⟨30.2125,33.75⟩⟩ 0.977 (17/5) 1000 ⟨48,45,0.05⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.258333,0.35⟩,⟨30.2125,33.75⟩⟩ 0.977 (17/5) 1000 ⟨24,20,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.35,0.533333⟩,⟨30.2125,33.75⟩⟩ 0.977 (17/5) 1000 ⟨24,19,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.14,0.15⟩,⟨0.533333,0.9⟩,⟨30.2125,33.75⟩⟩ 0.977 (17/5) 1000 ⟨16,13,0.04⟩ (by decide +kernel)))))

end Borcea.InnerSignedAnnulus
