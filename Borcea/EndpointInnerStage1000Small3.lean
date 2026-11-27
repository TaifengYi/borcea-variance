import Borcea.EndpointInnerStageOrdinaryCover
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨17.29062,17.68125⟩⟩

private theorem stageReceipt2Part0 : prefixAmount (massRow stageRow2 0.98) 0.98 (17/5) 128 12 = 66051 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=66051) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount (massRow stageRow2 0.98) 0.98 (17/5) 128 24 = 218634 :=
  section_step (off:=12) (len:=12) (v:=66051) (w:=152583) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount (massRow stageRow2 0.98) 0.98 (17/5) 128 36 = 401881 :=
  section_step (off:=24) (len:=12) (v:=218634) (w:=183247) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount (massRow stageRow2 0.98) 0.98 (17/5) 128 48 = 577679 :=
  section_step (off:=36) (len:=12) (v:=401881) (w:=175798) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount (massRow stageRow2 0.98) 0.98 (17/5) 128 60 = 724802 :=
  section_step (off:=48) (len:=12) (v:=577679) (w:=147123) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount (massRow stageRow2 0.98) 0.98 (17/5) 128 71 = 829103 :=
  section_step (off:=60) (len:=11) (v:=724802) (w:=104301) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2 : 0<stageRow2.mass.lo ∧ 0<stageRow2.ratio.lo ∧ ordinaryGood stageRow2 0.98 (17/5) 1000 ⟨128,71,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt2Part5]
  decide +kernel

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨17.68125,18.07187⟩⟩

private theorem stageReceipt4Part0 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 12 = 31645 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=31645) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 24 = 111756 :=
  section_step (off:=12) (len:=12) (v:=31645) (w:=80111) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 36 = 220615 :=
  section_step (off:=24) (len:=12) (v:=111756) (w:=108859) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 48 = 342128 :=
  section_step (off:=36) (len:=12) (v:=220615) (w:=121513) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 60 = 463983 :=
  section_step (off:=48) (len:=12) (v:=342128) (w:=121855) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 72 = 577552 :=
  section_step (off:=60) (len:=12) (v:=463983) (w:=113569) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4Part6 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 84 = 677536 :=
  section_step (off:=72) (len:=12) (v:=577552) (w:=99984) stageReceipt4Part5 (by decide +kernel)

private theorem stageReceipt4Part7 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 96 = 761413 :=
  section_step (off:=84) (len:=12) (v:=677536) (w:=83877) stageReceipt4Part6 (by decide +kernel)

private theorem stageReceipt4Part8 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 108 = 830514 :=
  section_step (off:=96) (len:=12) (v:=761413) (w:=69101) stageReceipt4Part7 (by decide +kernel)

private theorem stageReceipt4Part9 : prefixAmount (massRow stageRow4 0.98) 0.98 (17/5) 192 111 = 845824 :=
  section_step (off:=108) (len:=3) (v:=830514) (w:=15310) stageReceipt4Part8 (by decide +kernel)

private theorem stageReceipt4 : 0<stageRow4.mass.lo ∧ 0<stageRow4.ratio.lo ∧ ordinaryGood stageRow4 0.98 (17/5) 1000 ⟨192,111,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt4Part9]
  decide +kernel

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨18.07187,18.4625⟩⟩

private theorem stageReceipt5Part0 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 12 = 4872 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=4872) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 24 = 18613 :=
  section_step (off:=12) (len:=12) (v:=4872) (w:=13741) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 36 = 39972 :=
  section_step (off:=24) (len:=12) (v:=18613) (w:=21359) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 48 = 67769 :=
  section_step (off:=36) (len:=12) (v:=39972) (w:=27797) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 60 = 100893 :=
  section_step (off:=48) (len:=12) (v:=67769) (w:=33124) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 72 = 138305 :=
  section_step (off:=60) (len:=12) (v:=100893) (w:=37412) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5Part6 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 84 = 179046 :=
  section_step (off:=72) (len:=12) (v:=138305) (w:=40741) stageReceipt5Part5 (by decide +kernel)

private theorem stageReceipt5Part7 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 96 = 222235 :=
  section_step (off:=84) (len:=12) (v:=179046) (w:=43189) stageReceipt5Part6 (by decide +kernel)

private theorem stageReceipt5Part8 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 108 = 267070 :=
  section_step (off:=96) (len:=12) (v:=222235) (w:=44835) stageReceipt5Part7 (by decide +kernel)

private theorem stageReceipt5Part9 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 120 = 312833 :=
  section_step (off:=108) (len:=12) (v:=267070) (w:=45763) stageReceipt5Part8 (by decide +kernel)

private theorem stageReceipt5Part10 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 132 = 358881 :=
  section_step (off:=120) (len:=12) (v:=312833) (w:=46048) stageReceipt5Part9 (by decide +kernel)

private theorem stageReceipt5Part11 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 144 = 404651 :=
  section_step (off:=132) (len:=12) (v:=358881) (w:=45770) stageReceipt5Part10 (by decide +kernel)

private theorem stageReceipt5Part12 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 156 = 449661 :=
  section_step (off:=144) (len:=12) (v:=404651) (w:=45010) stageReceipt5Part11 (by decide +kernel)

private theorem stageReceipt5Part13 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 168 = 493495 :=
  section_step (off:=156) (len:=12) (v:=449661) (w:=43834) stageReceipt5Part12 (by decide +kernel)

private theorem stageReceipt5Part14 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 180 = 535811 :=
  section_step (off:=168) (len:=12) (v:=493495) (w:=42316) stageReceipt5Part13 (by decide +kernel)

private theorem stageReceipt5Part15 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 192 = 576330 :=
  section_step (off:=180) (len:=12) (v:=535811) (w:=40519) stageReceipt5Part14 (by decide +kernel)

private theorem stageReceipt5Part16 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 204 = 614837 :=
  section_step (off:=192) (len:=12) (v:=576330) (w:=38507) stageReceipt5Part15 (by decide +kernel)

private theorem stageReceipt5Part17 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 216 = 651170 :=
  section_step (off:=204) (len:=12) (v:=614837) (w:=36333) stageReceipt5Part16 (by decide +kernel)

private theorem stageReceipt5Part18 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 228 = 685223 :=
  section_step (off:=216) (len:=12) (v:=651170) (w:=34053) stageReceipt5Part17 (by decide +kernel)

private theorem stageReceipt5Part19 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 240 = 716932 :=
  section_step (off:=228) (len:=12) (v:=685223) (w:=31709) stageReceipt5Part18 (by decide +kernel)

private theorem stageReceipt5Part20 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 252 = 746275 :=
  section_step (off:=240) (len:=12) (v:=716932) (w:=29343) stageReceipt5Part19 (by decide +kernel)

private theorem stageReceipt5Part21 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 264 = 773389 :=
  section_step (off:=252) (len:=12) (v:=746275) (w:=27114) stageReceipt5Part20 (by decide +kernel)

private theorem stageReceipt5Part22 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 276 = 798667 :=
  section_step (off:=264) (len:=12) (v:=773389) (w:=25278) stageReceipt5Part21 (by decide +kernel)

private theorem stageReceipt5Part23 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 288 = 822162 :=
  section_step (off:=276) (len:=12) (v:=798667) (w:=23495) stageReceipt5Part22 (by decide +kernel)

private theorem stageReceipt5Part24 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 300 = 843919 :=
  section_step (off:=288) (len:=12) (v:=822162) (w:=21757) stageReceipt5Part23 (by decide +kernel)

private theorem stageReceipt5Part25 : prefixAmount (massRow stageRow5 0.98) 0.98 (17/5) 512 307 = 855826 :=
  section_step (off:=300) (len:=7) (v:=843919) (w:=11907) stageReceipt5Part24 (by decide +kernel)

private theorem stageReceipt5 : 0<stageRow5.mass.lo ∧ 0<stageRow5.ratio.lo ∧ ordinaryGood stageRow5 0.98 (17/5) 1000 ⟨512,307,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt5Part25]
  decide +kernel

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨17.68125,18.4625⟩⟩

private theorem stageReceipt6Part0 : prefixAmount (massRow stageRow6 0.98) 0.98 (17/5) 96 12 = 109692 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=109692) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount (massRow stageRow6 0.98) 0.98 (17/5) 96 24 = 326986 :=
  section_step (off:=12) (len:=12) (v:=109692) (w:=217294) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount (massRow stageRow6 0.98) 0.98 (17/5) 96 36 = 549107 :=
  section_step (off:=24) (len:=12) (v:=326986) (w:=222121) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount (massRow stageRow6 0.98) 0.98 (17/5) 96 48 = 731169 :=
  section_step (off:=36) (len:=12) (v:=549107) (w:=182062) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount (massRow stageRow6 0.98) 0.98 (17/5) 96 56 = 826698 :=
  section_step (off:=48) (len:=8) (v:=731169) (w:=95529) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6 : 0<stageRow6.mass.lo ∧ 0<stageRow6.ratio.lo ∧ ordinaryGood stageRow6 0.98 (17/5) 1000 ⟨96,56,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt6Part4]
  decide +kernel

private abbrev stageRow10 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨18.4625,18.85312⟩⟩

private theorem stageReceipt10Part0 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 12 = 4969 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=4969) (by rfl) (by decide +kernel)

private theorem stageReceipt10Part1 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 24 = 18967 :=
  section_step (off:=12) (len:=12) (v:=4969) (w:=13998) stageReceipt10Part0 (by decide +kernel)

private theorem stageReceipt10Part2 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 36 = 40693 :=
  section_step (off:=24) (len:=12) (v:=18967) (w:=21726) stageReceipt10Part1 (by decide +kernel)

private theorem stageReceipt10Part3 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 48 = 68922 :=
  section_step (off:=36) (len:=12) (v:=40693) (w:=28229) stageReceipt10Part2 (by decide +kernel)

private theorem stageReceipt10Part4 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 60 = 102501 :=
  section_step (off:=48) (len:=12) (v:=68922) (w:=33579) stageReceipt10Part3 (by decide +kernel)

private theorem stageReceipt10Part5 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 72 = 140360 :=
  section_step (off:=60) (len:=12) (v:=102501) (w:=37859) stageReceipt10Part4 (by decide +kernel)

private theorem stageReceipt10Part6 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 84 = 181515 :=
  section_step (off:=72) (len:=12) (v:=140360) (w:=41155) stageReceipt10Part5 (by decide +kernel)

private theorem stageReceipt10Part7 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 96 = 225056 :=
  section_step (off:=84) (len:=12) (v:=181515) (w:=43541) stageReceipt10Part6 (by decide +kernel)

private theorem stageReceipt10Part8 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 108 = 270170 :=
  section_step (off:=96) (len:=12) (v:=225056) (w:=45114) stageReceipt10Part7 (by decide +kernel)

private theorem stageReceipt10Part9 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 120 = 316122 :=
  section_step (off:=108) (len:=12) (v:=270170) (w:=45952) stageReceipt10Part8 (by decide +kernel)

private theorem stageReceipt10Part10 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 132 = 362266 :=
  section_step (off:=120) (len:=12) (v:=316122) (w:=46144) stageReceipt10Part9 (by decide +kernel)

private theorem stageReceipt10Part11 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 144 = 408035 :=
  section_step (off:=132) (len:=12) (v:=362266) (w:=45769) stageReceipt10Part10 (by decide +kernel)

private theorem stageReceipt10Part12 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 156 = 452939 :=
  section_step (off:=144) (len:=12) (v:=408035) (w:=44904) stageReceipt10Part11 (by decide +kernel)

private theorem stageReceipt10Part13 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 168 = 496571 :=
  section_step (off:=156) (len:=12) (v:=452939) (w:=43632) stageReceipt10Part12 (by decide +kernel)

private theorem stageReceipt10Part14 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 180 = 538590 :=
  section_step (off:=168) (len:=12) (v:=496571) (w:=42019) stageReceipt10Part13 (by decide +kernel)

private theorem stageReceipt10Part15 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 192 = 578727 :=
  section_step (off:=180) (len:=12) (v:=538590) (w:=40137) stageReceipt10Part14 (by decide +kernel)

private theorem stageReceipt10Part16 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 204 = 616775 :=
  section_step (off:=192) (len:=12) (v:=578727) (w:=38048) stageReceipt10Part15 (by decide +kernel)

private theorem stageReceipt10Part17 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 216 = 652582 :=
  section_step (off:=204) (len:=12) (v:=616775) (w:=35807) stageReceipt10Part16 (by decide +kernel)

private theorem stageReceipt10Part18 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 228 = 686052 :=
  section_step (off:=216) (len:=12) (v:=652582) (w:=33470) stageReceipt10Part17 (by decide +kernel)

private theorem stageReceipt10Part19 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 240 = 717132 :=
  section_step (off:=228) (len:=12) (v:=686052) (w:=31080) stageReceipt10Part18 (by decide +kernel)

private theorem stageReceipt10Part20 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 252 = 745813 :=
  section_step (off:=240) (len:=12) (v:=717132) (w:=28681) stageReceipt10Part19 (by decide +kernel)

private theorem stageReceipt10Part21 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 264 = 772240 :=
  section_step (off:=252) (len:=12) (v:=745813) (w:=26427) stageReceipt10Part20 (by decide +kernel)

private theorem stageReceipt10Part22 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 276 = 796814 :=
  section_step (off:=264) (len:=12) (v:=772240) (w:=24574) stageReceipt10Part21 (by decide +kernel)

private theorem stageReceipt10Part23 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 288 = 819595 :=
  section_step (off:=276) (len:=12) (v:=796814) (w:=22781) stageReceipt10Part22 (by decide +kernel)

private theorem stageReceipt10Part24 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 300 = 840634 :=
  section_step (off:=288) (len:=12) (v:=819595) (w:=21039) stageReceipt10Part23 (by decide +kernel)

private theorem stageReceipt10Part25 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 312 = 859991 :=
  section_step (off:=300) (len:=12) (v:=840634) (w:=19357) stageReceipt10Part24 (by decide +kernel)

private theorem stageReceipt10Part26 : prefixAmount (massRow stageRow10 0.98) 0.98 (17/5) 512 318 = 869060 :=
  section_step (off:=312) (len:=6) (v:=859991) (w:=9069) stageReceipt10Part25 (by decide +kernel)

private theorem stageReceipt10 : 0<stageRow10.mass.lo ∧ 0<stageRow10.ratio.lo ∧ ordinaryGood stageRow10 0.98 (17/5) 1000 ⟨512,318,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt10Part26]
  decide +kernel

private abbrev stageRow11 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.189583⟩,⟨18.85312,19.24375⟩⟩

private theorem stageReceipt11Part0 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 12 = 33442 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=33442) (by rfl) (by decide +kernel)

private theorem stageReceipt11Part1 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 24 = 117119 :=
  section_step (off:=12) (len:=12) (v:=33442) (w:=83677) stageReceipt11Part0 (by decide +kernel)

private theorem stageReceipt11Part2 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 36 = 229232 :=
  section_step (off:=24) (len:=12) (v:=117119) (w:=112113) stageReceipt11Part1 (by decide +kernel)

private theorem stageReceipt11Part3 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 48 = 352442 :=
  section_step (off:=36) (len:=12) (v:=229232) (w:=123210) stageReceipt11Part2 (by decide +kernel)

private theorem stageReceipt11Part4 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 60 = 473917 :=
  section_step (off:=48) (len:=12) (v:=352442) (w:=121475) stageReceipt11Part3 (by decide +kernel)

private theorem stageReceipt11Part5 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 72 = 585058 :=
  section_step (off:=60) (len:=12) (v:=473917) (w:=111141) stageReceipt11Part4 (by decide +kernel)

private theorem stageReceipt11Part6 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 84 = 680960 :=
  section_step (off:=72) (len:=12) (v:=585058) (w:=95902) stageReceipt11Part5 (by decide +kernel)

private theorem stageReceipt11Part7 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 96 = 759689 :=
  section_step (off:=84) (len:=12) (v:=680960) (w:=78729) stageReceipt11Part6 (by decide +kernel)

private theorem stageReceipt11Part8 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 108 = 822316 :=
  section_step (off:=96) (len:=12) (v:=759689) (w:=62627) stageReceipt11Part7 (by decide +kernel)

private theorem stageReceipt11Part9 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 120 = 871040 :=
  section_step (off:=108) (len:=12) (v:=822316) (w:=48724) stageReceipt11Part8 (by decide +kernel)

private theorem stageReceipt11Part10 : prefixAmount (massRow stageRow11 0.98) 0.98 (17/5) 192 125 = 887666 :=
  section_step (off:=120) (len:=5) (v:=871040) (w:=16626) stageReceipt11Part9 (by decide +kernel)

private theorem stageReceipt11 : 0<stageRow11.mass.lo ∧ 0<stageRow11.ratio.lo ∧ ordinaryGood stageRow11 0.98 (17/5) 1000 ⟨192,125,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt11Part10]
  decide +kernel

private abbrev stageRow13 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨18.4625,19.24375⟩⟩

private theorem stageReceipt13Part0 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 12 = 68220 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=68220) (by rfl) (by decide +kernel)

private theorem stageReceipt13Part1 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 24 = 216717 :=
  section_step (off:=12) (len:=12) (v:=68220) (w:=148497) stageReceipt13Part0 (by decide +kernel)

private theorem stageReceipt13Part2 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 36 = 387641 :=
  section_step (off:=24) (len:=12) (v:=216717) (w:=170924) stageReceipt13Part1 (by decide +kernel)

private theorem stageReceipt13Part3 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 48 = 548718 :=
  section_step (off:=36) (len:=12) (v:=387641) (w:=161077) stageReceipt13Part2 (by decide +kernel)

private theorem stageReceipt13Part4 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 60 = 684517 :=
  section_step (off:=48) (len:=12) (v:=548718) (w:=135799) stageReceipt13Part3 (by decide +kernel)

private theorem stageReceipt13Part5 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 72 = 791967 :=
  section_step (off:=60) (len:=12) (v:=684517) (w:=107450) stageReceipt13Part4 (by decide +kernel)

private theorem stageReceipt13Part6 : prefixAmount (massRow stageRow13 0.98) 0.98 (17/5) 128 79 = 844458 :=
  section_step (off:=72) (len:=7) (v:=791967) (w:=52491) stageReceipt13Part5 (by decide +kernel)

private theorem stageReceipt13 : 0<stageRow13.mass.lo ∧ 0<stageRow13.ratio.lo ∧ ordinaryGood stageRow13 0.98 (17/5) 1000 ⟨128,79,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt13Part6]
  decide +kernel

private abbrev stageRow14 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨19.24375,19.63437⟩⟩

private theorem stageReceipt14Part0 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 12 = 5167 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5167) (by rfl) (by decide +kernel)

private theorem stageReceipt14Part1 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 24 = 19676 :=
  section_step (off:=12) (len:=12) (v:=5167) (w:=14509) stageReceipt14Part0 (by decide +kernel)

private theorem stageReceipt14Part2 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 36 = 42126 :=
  section_step (off:=24) (len:=12) (v:=19676) (w:=22450) stageReceipt14Part1 (by decide +kernel)

private theorem stageReceipt14Part3 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 48 = 71200 :=
  section_step (off:=36) (len:=12) (v:=42126) (w:=29074) stageReceipt14Part2 (by decide +kernel)

private theorem stageReceipt14Part4 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 60 = 105667 :=
  section_step (off:=48) (len:=12) (v:=71200) (w:=34467) stageReceipt14Part3 (by decide +kernel)

private theorem stageReceipt14Part5 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 72 = 144389 :=
  section_step (off:=60) (len:=12) (v:=105667) (w:=38722) stageReceipt14Part4 (by decide +kernel)

private theorem stageReceipt14Part6 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 84 = 186326 :=
  section_step (off:=72) (len:=12) (v:=144389) (w:=41937) stageReceipt14Part5 (by decide +kernel)

private theorem stageReceipt14Part7 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 96 = 230530 :=
  section_step (off:=84) (len:=12) (v:=186326) (w:=44204) stageReceipt14Part6 (by decide +kernel)

private theorem stageReceipt14Part8 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 108 = 276151 :=
  section_step (off:=96) (len:=12) (v:=230530) (w:=45621) stageReceipt14Part7 (by decide +kernel)

private theorem stageReceipt14Part9 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 120 = 322430 :=
  section_step (off:=108) (len:=12) (v:=276151) (w:=46279) stageReceipt14Part8 (by decide +kernel)

private theorem stageReceipt14Part10 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 132 = 368707 :=
  section_step (off:=120) (len:=12) (v:=322430) (w:=46277) stageReceipt14Part9 (by decide +kernel)

private theorem stageReceipt14Part11 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 144 = 414408 :=
  section_step (off:=132) (len:=12) (v:=368707) (w:=45701) stageReceipt14Part10 (by decide +kernel)

private theorem stageReceipt14Part12 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 156 = 459048 :=
  section_step (off:=144) (len:=12) (v:=414408) (w:=44640) stageReceipt14Part11 (by decide +kernel)

private theorem stageReceipt14Part13 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 168 = 502223 :=
  section_step (off:=156) (len:=12) (v:=459048) (w:=43175) stageReceipt14Part12 (by decide +kernel)

private theorem stageReceipt14Part14 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 180 = 543602 :=
  section_step (off:=168) (len:=12) (v:=502223) (w:=41379) stageReceipt14Part13 (by decide +kernel)

private theorem stageReceipt14Part15 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 192 = 582938 :=
  section_step (off:=180) (len:=12) (v:=543602) (w:=39336) stageReceipt14Part14 (by decide +kernel)

private theorem stageReceipt14Part16 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 204 = 620037 :=
  section_step (off:=192) (len:=12) (v:=582938) (w:=37099) stageReceipt14Part15 (by decide +kernel)

private theorem stageReceipt14Part17 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 216 = 654772 :=
  section_step (off:=204) (len:=12) (v:=620037) (w:=34735) stageReceipt14Part16 (by decide +kernel)

private theorem stageReceipt14Part18 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 228 = 687066 :=
  section_step (off:=216) (len:=12) (v:=654772) (w:=32294) stageReceipt14Part17 (by decide +kernel)

private theorem stageReceipt14Part19 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 240 = 716890 :=
  section_step (off:=228) (len:=12) (v:=687066) (w:=29824) stageReceipt14Part18 (by decide +kernel)

private theorem stageReceipt14Part20 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 252 = 744257 :=
  section_step (off:=240) (len:=12) (v:=716890) (w:=27367) stageReceipt14Part19 (by decide +kernel)

private theorem stageReceipt14Part21 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 264 = 769332 :=
  section_step (off:=252) (len:=12) (v:=744257) (w:=25075) stageReceipt14Part20 (by decide +kernel)

private theorem stageReceipt14Part22 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 276 = 792529 :=
  section_step (off:=264) (len:=12) (v:=769332) (w:=23197) stageReceipt14Part21 (by decide +kernel)

private theorem stageReceipt14Part23 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 288 = 813923 :=
  section_step (off:=276) (len:=12) (v:=792529) (w:=21394) stageReceipt14Part22 (by decide +kernel)

private theorem stageReceipt14Part24 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 300 = 833575 :=
  section_step (off:=288) (len:=12) (v:=813923) (w:=19652) stageReceipt14Part23 (by decide +kernel)

private theorem stageReceipt14Part25 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 312 = 851559 :=
  section_step (off:=300) (len:=12) (v:=833575) (w:=17984) stageReceipt14Part24 (by decide +kernel)

private theorem stageReceipt14Part26 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 324 = 867955 :=
  section_step (off:=312) (len:=12) (v:=851559) (w:=16396) stageReceipt14Part25 (by decide +kernel)

private theorem stageReceipt14Part27 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 336 = 882850 :=
  section_step (off:=324) (len:=12) (v:=867955) (w:=14895) stageReceipt14Part26 (by decide +kernel)

private theorem stageReceipt14Part28 : prefixAmount (massRow stageRow14 0.98) 0.98 (17/5) 512 343 = 890879 :=
  section_step (off:=336) (len:=7) (v:=882850) (w:=8029) stageReceipt14Part27 (by decide +kernel)

private theorem stageReceipt14 : 0<stageRow14.mass.lo ∧ 0<stageRow14.ratio.lo ∧ ordinaryGood stageRow14 0.98 (17/5) 1000 ⟨512,343,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt14Part28]
  decide +kernel

private abbrev stageRow15 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨19.63437,20.025⟩⟩

private theorem stageReceipt15Part0 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 12 = 5262 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5262) (by rfl) (by decide +kernel)

private theorem stageReceipt15Part1 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 24 = 20026 :=
  section_step (off:=12) (len:=12) (v:=5262) (w:=14764) stageReceipt15Part0 (by decide +kernel)

private theorem stageReceipt15Part2 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 36 = 42834 :=
  section_step (off:=24) (len:=12) (v:=20026) (w:=22808) stageReceipt15Part1 (by decide +kernel)

private theorem stageReceipt15Part3 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 48 = 72324 :=
  section_step (off:=36) (len:=12) (v:=42834) (w:=29490) stageReceipt15Part2 (by decide +kernel)

private theorem stageReceipt15Part4 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 60 = 107223 :=
  section_step (off:=48) (len:=12) (v:=72324) (w:=34899) stageReceipt15Part3 (by decide +kernel)

private theorem stageReceipt15Part5 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 72 = 146361 :=
  section_step (off:=60) (len:=12) (v:=107223) (w:=39138) stageReceipt15Part4 (by decide +kernel)

private theorem stageReceipt15Part6 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 84 = 188671 :=
  section_step (off:=72) (len:=12) (v:=146361) (w:=42310) stageReceipt15Part5 (by decide +kernel)

private theorem stageReceipt15Part7 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 96 = 233182 :=
  section_step (off:=84) (len:=12) (v:=188671) (w:=44511) stageReceipt15Part6 (by decide +kernel)

private theorem stageReceipt15Part8 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 108 = 279029 :=
  section_step (off:=96) (len:=12) (v:=233182) (w:=45847) stageReceipt15Part7 (by decide +kernel)

private theorem stageReceipt15Part9 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 120 = 325445 :=
  section_step (off:=108) (len:=12) (v:=279029) (w:=46416) stageReceipt15Part8 (by decide +kernel)

private theorem stageReceipt15Part10 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 132 = 371760 :=
  section_step (off:=120) (len:=12) (v:=325445) (w:=46315) stageReceipt15Part9 (by decide +kernel)

private theorem stageReceipt15Part11 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 144 = 417399 :=
  section_step (off:=132) (len:=12) (v:=371760) (w:=45639) stageReceipt15Part10 (by decide +kernel)

private theorem stageReceipt15Part12 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 156 = 461878 :=
  section_step (off:=144) (len:=12) (v:=417399) (w:=44479) stageReceipt15Part11 (by decide +kernel)

private theorem stageReceipt15Part13 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 168 = 504800 :=
  section_step (off:=156) (len:=12) (v:=461878) (w:=42922) stageReceipt15Part12 (by decide +kernel)

private theorem stageReceipt15Part14 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 180 = 545841 :=
  section_step (off:=168) (len:=12) (v:=504800) (w:=41041) stageReceipt15Part13 (by decide +kernel)

private theorem stageReceipt15Part15 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 192 = 584757 :=
  section_step (off:=180) (len:=12) (v:=545841) (w:=38916) stageReceipt15Part14 (by decide +kernel)

private theorem stageReceipt15Part16 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 204 = 621370 :=
  section_step (off:=192) (len:=12) (v:=584757) (w:=36613) stageReceipt15Part15 (by decide +kernel)

private theorem stageReceipt15Part17 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 216 = 655560 :=
  section_step (off:=204) (len:=12) (v:=621370) (w:=34190) stageReceipt15Part16 (by decide +kernel)

private theorem stageReceipt15Part18 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 228 = 687262 :=
  section_step (off:=216) (len:=12) (v:=655560) (w:=31702) stageReceipt15Part17 (by decide +kernel)

private theorem stageReceipt15Part19 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 240 = 716460 :=
  section_step (off:=228) (len:=12) (v:=687262) (w:=29198) stageReceipt15Part18 (by decide +kernel)

private theorem stageReceipt15Part20 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 252 = 743178 :=
  section_step (off:=240) (len:=12) (v:=716460) (w:=26718) stageReceipt15Part19 (by decide +kernel)

private theorem stageReceipt15Part21 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 264 = 767587 :=
  section_step (off:=252) (len:=12) (v:=743178) (w:=24409) stageReceipt15Part20 (by decide +kernel)

private theorem stageReceipt15Part22 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 276 = 790110 :=
  section_step (off:=264) (len:=12) (v:=767587) (w:=22523) stageReceipt15Part21 (by decide +kernel)

private theorem stageReceipt15Part23 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 288 = 810830 :=
  section_step (off:=276) (len:=12) (v:=790110) (w:=20720) stageReceipt15Part22 (by decide +kernel)

private theorem stageReceipt15Part24 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 300 = 829813 :=
  section_step (off:=288) (len:=12) (v:=810830) (w:=18983) stageReceipt15Part23 (by decide +kernel)

private theorem stageReceipt15Part25 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 312 = 847141 :=
  section_step (off:=300) (len:=12) (v:=829813) (w:=17328) stageReceipt15Part24 (by decide +kernel)

private theorem stageReceipt15Part26 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 324 = 862895 :=
  section_step (off:=312) (len:=12) (v:=847141) (w:=15754) stageReceipt15Part25 (by decide +kernel)

private theorem stageReceipt15Part27 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 336 = 877164 :=
  section_step (off:=324) (len:=12) (v:=862895) (w:=14269) stageReceipt15Part26 (by decide +kernel)

private theorem stageReceipt15Part28 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 348 = 890040 :=
  section_step (off:=336) (len:=12) (v:=877164) (w:=12876) stageReceipt15Part27 (by decide +kernel)

private theorem stageReceipt15Part29 : prefixAmount (massRow stageRow15 0.98) 0.98 (17/5) 512 356 = 897898 :=
  section_step (off:=348) (len:=8) (v:=890040) (w:=7858) stageReceipt15Part28 (by decide +kernel)

private theorem stageReceipt15 : 0<stageRow15.mass.lo ∧ 0<stageRow15.ratio.lo ∧ ordinaryGood stageRow15 0.98 (17/5) 1000 ⟨512,356,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt15Part29]
  decide +kernel

private abbrev stageRow16 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨19.24375,20.025⟩⟩

private theorem stageReceipt16Part0 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 12 = 70331 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=70331) (by rfl) (by decide +kernel)

private theorem stageReceipt16Part1 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 24 = 221299 :=
  section_step (off:=12) (len:=12) (v:=70331) (w:=150968) stageReceipt16Part0 (by decide +kernel)

private theorem stageReceipt16Part2 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 36 = 392279 :=
  section_step (off:=24) (len:=12) (v:=221299) (w:=170980) stageReceipt16Part1 (by decide +kernel)

private theorem stageReceipt16Part3 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 48 = 550650 :=
  section_step (off:=36) (len:=12) (v:=392279) (w:=158371) stageReceipt16Part2 (by decide +kernel)

private theorem stageReceipt16Part4 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 60 = 681738 :=
  section_step (off:=48) (len:=12) (v:=550650) (w:=131088) stageReceipt16Part3 (by decide +kernel)

private theorem stageReceipt16Part5 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 72 = 783510 :=
  section_step (off:=60) (len:=12) (v:=681738) (w:=101772) stageReceipt16Part4 (by decide +kernel)

private theorem stageReceipt16Part6 : prefixAmount (massRow stageRow16 0.98) 0.98 (17/5) 128 84 = 863375 :=
  section_step (off:=72) (len:=12) (v:=783510) (w:=79865) stageReceipt16Part5 (by decide +kernel)

private theorem stageReceipt16 : 0<stageRow16.mass.lo ∧ 0<stageRow16.ratio.lo ∧ ordinaryGood stageRow16 0.98 (17/5) 1000 ⟨128,84,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt16Part6]
  decide +kernel

private abbrev stageRow21 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨20.025,20.41562⟩⟩

private theorem stageReceipt21Part0 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 12 = 35208 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=35208) (by rfl) (by decide +kernel)

private theorem stageReceipt21Part1 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 24 = 122284 :=
  section_step (off:=12) (len:=12) (v:=35208) (w:=87076) stageReceipt21Part0 (by decide +kernel)

private theorem stageReceipt21Part2 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 36 = 237324 :=
  section_step (off:=24) (len:=12) (v:=122284) (w:=115040) stageReceipt21Part1 (by decide +kernel)

private theorem stageReceipt21Part3 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 48 = 361795 :=
  section_step (off:=36) (len:=12) (v:=237324) (w:=124471) stageReceipt21Part2 (by decide +kernel)

private theorem stageReceipt21Part4 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 60 = 482442 :=
  section_step (off:=48) (len:=12) (v:=361795) (w:=120647) stageReceipt21Part3 (by decide +kernel)

private theorem stageReceipt21Part5 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 72 = 590805 :=
  section_step (off:=60) (len:=12) (v:=482442) (w:=108363) stageReceipt21Part4 (by decide +kernel)

private theorem stageReceipt21Part6 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 84 = 682453 :=
  section_step (off:=72) (len:=12) (v:=590805) (w:=91648) stageReceipt21Part5 (by decide +kernel)

private theorem stageReceipt21Part7 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 96 = 756079 :=
  section_step (off:=84) (len:=12) (v:=682453) (w:=73626) stageReceipt21Part6 (by decide +kernel)

private theorem stageReceipt21Part8 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 108 = 814149 :=
  section_step (off:=96) (len:=12) (v:=756079) (w:=58070) stageReceipt21Part7 (by decide +kernel)

private theorem stageReceipt21Part9 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 120 = 859860 :=
  section_step (off:=108) (len:=12) (v:=814149) (w:=45711) stageReceipt21Part8 (by decide +kernel)

private theorem stageReceipt21Part10 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 132 = 894866 :=
  section_step (off:=120) (len:=12) (v:=859860) (w:=35006) stageReceipt21Part9 (by decide +kernel)

private theorem stageReceipt21Part11 : prefixAmount (massRow stageRow21 0.98) 0.98 (17/5) 192 137 = 906723 :=
  section_step (off:=132) (len:=5) (v:=894866) (w:=11857) stageReceipt21Part10 (by decide +kernel)

private theorem stageReceipt21 : 0<stageRow21.mass.lo ∧ 0<stageRow21.ratio.lo ∧ ordinaryGood stageRow21 0.98 (17/5) 1000 ⟨192,137,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt21Part11]
  decide +kernel

private abbrev stageRow22 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨20.41562,20.80625⟩⟩

private theorem stageReceipt22Part0 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 12 = 75384 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=75384) (by rfl) (by decide +kernel)

private theorem stageReceipt22Part1 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 24 = 241213 :=
  section_step (off:=12) (len:=12) (v:=75384) (w:=165829) stageReceipt22Part0 (by decide +kernel)

private theorem stageReceipt22Part2 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 36 = 428533 :=
  section_step (off:=24) (len:=12) (v:=241213) (w:=187320) stageReceipt22Part1 (by decide +kernel)

private theorem stageReceipt22Part3 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 48 = 596033 :=
  section_step (off:=36) (len:=12) (v:=428533) (w:=167500) stageReceipt22Part2 (by decide +kernel)

private theorem stageReceipt22Part4 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 60 = 725492 :=
  section_step (off:=48) (len:=12) (v:=596033) (w:=129459) stageReceipt22Part3 (by decide +kernel)

private theorem stageReceipt22Part5 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 72 = 816274 :=
  section_step (off:=60) (len:=12) (v:=725492) (w:=90782) stageReceipt22Part4 (by decide +kernel)

private theorem stageReceipt22Part6 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 84 = 878762 :=
  section_step (off:=72) (len:=12) (v:=816274) (w:=62488) stageReceipt22Part5 (by decide +kernel)

private theorem stageReceipt22Part7 : prefixAmount (massRow stageRow22 0.98) 0.98 (17/5) 128 94 = 913902 :=
  section_step (off:=84) (len:=10) (v:=878762) (w:=35140) stageReceipt22Part6 (by decide +kernel)

private theorem stageReceipt22 : 0<stageRow22.mass.lo ∧ 0<stageRow22.ratio.lo ∧ ordinaryGood stageRow22 0.98 (17/5) 1000 ⟨128,94,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt22Part7]
  decide +kernel

private abbrev stageRow23 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨20.025,20.80625⟩⟩

private theorem stageReceipt23Part0 : prefixAmount (massRow stageRow23 0.98) 0.98 (17/5) 96 12 = 119127 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=119127) (by rfl) (by decide +kernel)

private theorem stageReceipt23Part1 : prefixAmount (massRow stageRow23 0.98) 0.98 (17/5) 96 24 = 342143 :=
  section_step (off:=12) (len:=12) (v:=119127) (w:=223016) stageReceipt23Part0 (by decide +kernel)

private theorem stageReceipt23Part2 : prefixAmount (massRow stageRow23 0.98) 0.98 (17/5) 96 36 = 555382 :=
  section_step (off:=24) (len:=12) (v:=342143) (w:=213239) stageReceipt23Part1 (by decide +kernel)

private theorem stageReceipt23Part3 : prefixAmount (massRow stageRow23 0.98) 0.98 (17/5) 96 48 = 717864 :=
  section_step (off:=36) (len:=12) (v:=555382) (w:=162482) stageReceipt23Part2 (by decide +kernel)

private theorem stageReceipt23Part4 : prefixAmount (massRow stageRow23 0.98) 0.98 (17/5) 96 60 = 831548 :=
  section_step (off:=48) (len:=12) (v:=717864) (w:=113684) stageReceipt23Part3 (by decide +kernel)

private theorem stageReceipt23Part5 : prefixAmount (massRow stageRow23 0.98) 0.98 (17/5) 96 66 = 874871 :=
  section_step (off:=60) (len:=6) (v:=831548) (w:=43323) stageReceipt23Part4 (by decide +kernel)

private theorem stageReceipt23 : 0<stageRow23.mass.lo ∧ 0<stageRow23.ratio.lo ∧ ordinaryGood stageRow23 0.98 (17/5) 1000 ⟨96,66,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt23Part5]
  decide +kernel

private abbrev stageRow24 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨20.80625,21.5875⟩⟩

private theorem stageReceipt24Part0 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 12 = 5658 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5658) (by rfl) (by decide +kernel)

private theorem stageReceipt24Part1 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 24 = 21463 :=
  section_step (off:=12) (len:=12) (v:=5658) (w:=15805) stageReceipt24Part0 (by decide +kernel)

private theorem stageReceipt24Part2 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 36 = 45767 :=
  section_step (off:=24) (len:=12) (v:=21463) (w:=24304) stageReceipt24Part1 (by decide +kernel)

private theorem stageReceipt24Part3 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 48 = 77033 :=
  section_step (off:=36) (len:=12) (v:=45767) (w:=31266) stageReceipt24Part2 (by decide +kernel)

private theorem stageReceipt24Part4 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 60 = 113844 :=
  section_step (off:=48) (len:=12) (v:=77033) (w:=36811) stageReceipt24Part3 (by decide +kernel)

private theorem stageReceipt24Part5 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 72 = 154908 :=
  section_step (off:=60) (len:=12) (v:=113844) (w:=41064) stageReceipt24Part4 (by decide +kernel)

private theorem stageReceipt24Part6 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 84 = 199055 :=
  section_step (off:=72) (len:=12) (v:=154908) (w:=44147) stageReceipt24Part5 (by decide +kernel)

private theorem stageReceipt24Part7 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 96 = 245237 :=
  section_step (off:=84) (len:=12) (v:=199055) (w:=46182) stageReceipt24Part6 (by decide +kernel)

private theorem stageReceipt24Part8 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 108 = 292524 :=
  section_step (off:=96) (len:=12) (v:=245237) (w:=47287) stageReceipt24Part7 (by decide +kernel)

private theorem stageReceipt24Part9 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 120 = 340106 :=
  section_step (off:=108) (len:=12) (v:=292524) (w:=47582) stageReceipt24Part8 (by decide +kernel)

private theorem stageReceipt24Part10 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 132 = 387286 :=
  section_step (off:=120) (len:=12) (v:=340106) (w:=47180) stageReceipt24Part9 (by decide +kernel)

private theorem stageReceipt24Part11 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 144 = 433478 :=
  section_step (off:=132) (len:=12) (v:=387286) (w:=46192) stageReceipt24Part10 (by decide +kernel)

private theorem stageReceipt24Part12 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 156 = 478195 :=
  section_step (off:=144) (len:=12) (v:=433478) (w:=44717) stageReceipt24Part11 (by decide +kernel)

private theorem stageReceipt24Part13 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 168 = 521048 :=
  section_step (off:=156) (len:=12) (v:=478195) (w:=42853) stageReceipt24Part12 (by decide +kernel)

private theorem stageReceipt24Part14 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 180 = 561734 :=
  section_step (off:=168) (len:=12) (v:=521048) (w:=40686) stageReceipt24Part13 (by decide +kernel)

private theorem stageReceipt24Part15 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 192 = 600031 :=
  section_step (off:=180) (len:=12) (v:=561734) (w:=38297) stageReceipt24Part14 (by decide +kernel)

private theorem stageReceipt24Part16 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 204 = 635789 :=
  section_step (off:=192) (len:=12) (v:=600031) (w:=35758) stageReceipt24Part15 (by decide +kernel)

private theorem stageReceipt24Part17 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 216 = 668921 :=
  section_step (off:=204) (len:=12) (v:=635789) (w:=33132) stageReceipt24Part16 (by decide +kernel)

private theorem stageReceipt24Part18 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 228 = 699397 :=
  section_step (off:=216) (len:=12) (v:=668921) (w:=30476) stageReceipt24Part17 (by decide +kernel)

private theorem stageReceipt24Part19 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 240 = 727234 :=
  section_step (off:=228) (len:=12) (v:=699397) (w:=27837) stageReceipt24Part18 (by decide +kernel)

private theorem stageReceipt24Part20 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 252 = 752491 :=
  section_step (off:=240) (len:=12) (v:=727234) (w:=25257) stageReceipt24Part19 (by decide +kernel)

private theorem stageReceipt24Part21 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 264 = 775374 :=
  section_step (off:=252) (len:=12) (v:=752491) (w:=22883) stageReceipt24Part20 (by decide +kernel)

private theorem stageReceipt24Part22 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 276 = 796327 :=
  section_step (off:=264) (len:=12) (v:=775374) (w:=20953) stageReceipt24Part21 (by decide +kernel)

private theorem stageReceipt24Part23 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 288 = 815452 :=
  section_step (off:=276) (len:=12) (v:=796327) (w:=19125) stageReceipt24Part22 (by decide +kernel)

private theorem stageReceipt24Part24 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 300 = 832838 :=
  section_step (off:=288) (len:=12) (v:=815452) (w:=17386) stageReceipt24Part23 (by decide +kernel)

private theorem stageReceipt24Part25 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 312 = 848579 :=
  section_step (off:=300) (len:=12) (v:=832838) (w:=15741) stageReceipt24Part24 (by decide +kernel)

private theorem stageReceipt24Part26 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 324 = 862774 :=
  section_step (off:=312) (len:=12) (v:=848579) (w:=14195) stageReceipt24Part25 (by decide +kernel)

private theorem stageReceipt24Part27 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 336 = 875524 :=
  section_step (off:=324) (len:=12) (v:=862774) (w:=12750) stageReceipt24Part26 (by decide +kernel)

private theorem stageReceipt24Part28 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 348 = 886934 :=
  section_step (off:=336) (len:=12) (v:=875524) (w:=11410) stageReceipt24Part27 (by decide +kernel)

private theorem stageReceipt24Part29 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 360 = 897108 :=
  section_step (off:=348) (len:=12) (v:=886934) (w:=10174) stageReceipt24Part28 (by decide +kernel)

private theorem stageReceipt24Part30 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 372 = 906143 :=
  section_step (off:=360) (len:=12) (v:=897108) (w:=9035) stageReceipt24Part29 (by decide +kernel)

private theorem stageReceipt24Part31 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 384 = 914139 :=
  section_step (off:=372) (len:=12) (v:=906143) (w:=7996) stageReceipt24Part30 (by decide +kernel)

private theorem stageReceipt24Part32 : prefixAmount (massRow stageRow24 0.98) 0.98 (17/5) 512 393 = 919560 :=
  section_step (off:=384) (len:=9) (v:=914139) (w:=5421) stageReceipt24Part31 (by decide +kernel)

private theorem stageReceipt24 : 0<stageRow24.mass.lo ∧ 0<stageRow24.ratio.lo ∧ ordinaryGood stageRow24 0.98 (17/5) 1000 ⟨512,393,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt24Part32]
  decide +kernel

private abbrev stageRow29 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨21.5875,22.36875⟩⟩

private theorem stageReceipt29Part0 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 12 = 80126 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=80126) (by rfl) (by decide +kernel)

private theorem stageReceipt29Part1 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 24 = 253188 :=
  section_step (off:=12) (len:=12) (v:=80126) (w:=173062) stageReceipt29Part0 (by decide +kernel)

private theorem stageReceipt29Part2 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 36 = 444241 :=
  section_step (off:=24) (len:=12) (v:=253188) (w:=191053) stageReceipt29Part1 (by decide +kernel)

private theorem stageReceipt29Part3 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 48 = 610636 :=
  section_step (off:=36) (len:=12) (v:=444241) (w:=166395) stageReceipt29Part2 (by decide +kernel)

private theorem stageReceipt29Part4 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 60 = 735465 :=
  section_step (off:=48) (len:=12) (v:=610636) (w:=124829) stageReceipt29Part3 (by decide +kernel)

private theorem stageReceipt29Part5 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 72 = 820192 :=
  section_step (off:=60) (len:=12) (v:=735465) (w:=84727) stageReceipt29Part4 (by decide +kernel)

private theorem stageReceipt29Part6 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 84 = 876691 :=
  section_step (off:=72) (len:=12) (v:=820192) (w:=56499) stageReceipt29Part5 (by decide +kernel)

private theorem stageReceipt29Part7 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 96 = 912255 :=
  section_step (off:=84) (len:=12) (v:=876691) (w:=35564) stageReceipt29Part6 (by decide +kernel)

private theorem stageReceipt29Part8 : prefixAmount (massRow stageRow29 0.98) 0.98 (17/5) 128 102 = 924562 :=
  section_step (off:=96) (len:=6) (v:=912255) (w:=12307) stageReceipt29Part7 (by decide +kernel)

private theorem stageReceipt29 : 0<stageRow29.mass.lo ∧ 0<stageRow29.ratio.lo ∧ ordinaryGood stageRow29 0.98 (17/5) 1000 ⟨128,102,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt29Part8]
  decide +kernel

private abbrev stageRow31 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.258333⟩,⟨22.36875,23.15⟩⟩

private theorem stageReceipt31Part0 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 12 = 22924 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=22924) (by rfl) (by decide +kernel)

private theorem stageReceipt31Part1 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 24 = 81614 :=
  section_step (off:=12) (len:=12) (v:=22924) (w:=58690) stageReceipt31Part0 (by decide +kernel)

private theorem stageReceipt31Part2 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 36 = 162792 :=
  section_step (off:=24) (len:=12) (v:=81614) (w:=81178) stageReceipt31Part1 (by decide +kernel)

private theorem stageReceipt31Part3 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 48 = 255609 :=
  section_step (off:=36) (len:=12) (v:=162792) (w:=92817) stageReceipt31Part2 (by decide +kernel)

private theorem stageReceipt31Part4 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 60 = 351608 :=
  section_step (off:=48) (len:=12) (v:=255609) (w:=95999) stageReceipt31Part3 (by decide +kernel)

private theorem stageReceipt31Part5 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 72 = 444555 :=
  section_step (off:=60) (len:=12) (v:=351608) (w:=92947) stageReceipt31Part4 (by decide +kernel)

private theorem stageReceipt31Part6 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 84 = 530213 :=
  section_step (off:=72) (len:=12) (v:=444555) (w:=85658) stageReceipt31Part5 (by decide +kernel)

private theorem stageReceipt31Part7 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 96 = 606044 :=
  section_step (off:=84) (len:=12) (v:=530213) (w:=75831) stageReceipt31Part6 (by decide +kernel)

private theorem stageReceipt31Part8 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 108 = 670890 :=
  section_step (off:=96) (len:=12) (v:=606044) (w:=64846) stageReceipt31Part7 (by decide +kernel)

private theorem stageReceipt31Part9 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 120 = 724644 :=
  section_step (off:=108) (len:=12) (v:=670890) (w:=53754) stageReceipt31Part8 (by decide +kernel)

private theorem stageReceipt31Part10 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 132 = 768143 :=
  section_step (off:=120) (len:=12) (v:=724644) (w:=43499) stageReceipt31Part9 (by decide +kernel)

private theorem stageReceipt31Part11 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 144 = 804993 :=
  section_step (off:=132) (len:=12) (v:=768143) (w:=36850) stageReceipt31Part10 (by decide +kernel)

private theorem stageReceipt31Part12 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 156 = 836619 :=
  section_step (off:=144) (len:=12) (v:=804993) (w:=31626) stageReceipt31Part11 (by decide +kernel)

private theorem stageReceipt31Part13 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 168 = 863548 :=
  section_step (off:=156) (len:=12) (v:=836619) (w:=26929) stageReceipt31Part12 (by decide +kernel)

private theorem stageReceipt31Part14 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 180 = 886310 :=
  section_step (off:=168) (len:=12) (v:=863548) (w:=22762) stageReceipt31Part13 (by decide +kernel)

private theorem stageReceipt31Part15 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 192 = 905412 :=
  section_step (off:=180) (len:=12) (v:=886310) (w:=19102) stageReceipt31Part14 (by decide +kernel)

private theorem stageReceipt31Part16 : prefixAmount (massRow stageRow31 0.98) 0.98 (17/5) 256 198 = 913858 :=
  section_step (off:=192) (len:=6) (v:=905412) (w:=8446) stageReceipt31Part15 (by decide +kernel)

private theorem stageReceipt31 : 0<stageRow31.mass.lo ∧ 0<stageRow31.ratio.lo ∧ ordinaryGood stageRow31 0.98 (17/5) 1000 ⟨256,198,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt31Part16]
  decide +kernel

private abbrev stageRow32 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨21.5875,23.15⟩⟩

private theorem stageReceipt32Part0 : prefixAmount (massRow stageRow32 0.98) 0.98 (17/5) 96 12 = 121923 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=121923) (by rfl) (by decide +kernel)

private theorem stageReceipt32Part1 : prefixAmount (massRow stageRow32 0.98) 0.98 (17/5) 96 24 = 330880 :=
  section_step (off:=12) (len:=12) (v:=121923) (w:=208957) stageReceipt32Part0 (by decide +kernel)

private theorem stageReceipt32Part2 : prefixAmount (massRow stageRow32 0.98) 0.98 (17/5) 96 36 = 521521 :=
  section_step (off:=24) (len:=12) (v:=330880) (w:=190641) stageReceipt32Part1 (by decide +kernel)

private theorem stageReceipt32Part3 : prefixAmount (massRow stageRow32 0.98) 0.98 (17/5) 96 48 = 667934 :=
  section_step (off:=36) (len:=12) (v:=521521) (w:=146413) stageReceipt32Part2 (by decide +kernel)

private theorem stageReceipt32Part4 : prefixAmount (massRow stageRow32 0.98) 0.98 (17/5) 96 60 = 784943 :=
  section_step (off:=48) (len:=12) (v:=667934) (w:=117009) stageReceipt32Part3 (by decide +kernel)

private theorem stageReceipt32Part5 : prefixAmount (massRow stageRow32 0.98) 0.98 (17/5) 96 67 = 849899 :=
  section_step (off:=60) (len:=7) (v:=784943) (w:=64956) stageReceipt32Part4 (by decide +kernel)

private theorem stageReceipt32 : 0<stageRow32.mass.lo ∧ 0<stageRow32.ratio.lo ∧ ordinaryGood stageRow32 0.98 (17/5) 1000 ⟨96,67,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt32Part5]
  decide +kernel

private abbrev stageRow35 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨23.15,24.7125⟩⟩

private theorem stageReceipt35Part0 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 12 = 143575 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=143575) (by rfl) (by decide +kernel)

private theorem stageReceipt35Part1 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 24 = 406755 :=
  section_step (off:=12) (len:=12) (v:=143575) (w:=263180) stageReceipt35Part0 (by decide +kernel)

private theorem stageReceipt35Part2 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 36 = 637604 :=
  section_step (off:=24) (len:=12) (v:=406755) (w:=230849) stageReceipt35Part1 (by decide +kernel)

private theorem stageReceipt35Part3 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 48 = 787984 :=
  section_step (off:=36) (len:=12) (v:=637604) (w:=150380) stageReceipt35Part2 (by decide +kernel)

private theorem stageReceipt35Part4 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 60 = 872144 :=
  section_step (off:=48) (len:=12) (v:=787984) (w:=84160) stageReceipt35Part3 (by decide +kernel)

private theorem stageReceipt35Part5 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 72 = 916365 :=
  section_step (off:=60) (len:=12) (v:=872144) (w:=44221) stageReceipt35Part4 (by decide +kernel)

private theorem stageReceipt35Part6 : prefixAmount (massRow stageRow35 0.98) 0.98 (17/5) 96 83 = 937398 :=
  section_step (off:=72) (len:=11) (v:=916365) (w:=21033) stageReceipt35Part5 (by decide +kernel)

private theorem stageReceipt35 : 0<stageRow35.mass.lo ∧ 0<stageRow35.ratio.lo ∧ ordinaryGood stageRow35 0.98 (17/5) 1000 ⟨96,83,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt35Part6]
  decide +kernel

private abbrev stageRow38 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.258333⟩,⟨24.7125,26.275⟩⟩

private theorem stageReceipt38Part0 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 12 = 149595 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=149595) (by rfl) (by decide +kernel)

private theorem stageReceipt38Part1 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 24 = 414702 :=
  section_step (off:=12) (len:=12) (v:=149595) (w:=265107) stageReceipt38Part0 (by decide +kernel)

private theorem stageReceipt38Part2 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 36 = 637233 :=
  section_step (off:=24) (len:=12) (v:=414702) (w:=222531) stageReceipt38Part1 (by decide +kernel)

private theorem stageReceipt38Part3 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 48 = 774823 :=
  section_step (off:=36) (len:=12) (v:=637233) (w:=137590) stageReceipt38Part2 (by decide +kernel)

private theorem stageReceipt38Part4 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 60 = 852634 :=
  section_step (off:=48) (len:=12) (v:=774823) (w:=77811) stageReceipt38Part3 (by decide +kernel)

private theorem stageReceipt38Part5 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 72 = 899795 :=
  section_step (off:=60) (len:=12) (v:=852634) (w:=47161) stageReceipt38Part4 (by decide +kernel)

private theorem stageReceipt38Part6 : prefixAmount (massRow stageRow38 0.98) 0.98 (17/5) 96 81 = 923001 :=
  section_step (off:=72) (len:=9) (v:=899795) (w:=23206) stageReceipt38Part5 (by decide +kernel)

private theorem stageReceipt38 : 0<stageRow38.mass.lo ∧ 0<stageRow38.ratio.lo ∧ ordinaryGood stageRow38 0.98 (17/5) 1000 ⟨96,81,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt38Part6]
  decide +kernel

private abbrev stageRow42 : Borcea.InnerRatioGrid.Row := ⟨⟨0.13,0.14⟩,⟨(1/6),0.258333⟩,⟨26.275,29.4⟩⟩

private theorem stageReceipt42Part0 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 12 = 48700 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=48700) (by rfl) (by decide +kernel)

private theorem stageReceipt42Part1 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 24 = 161865 :=
  section_step (off:=12) (len:=12) (v:=48700) (w:=113165) stageReceipt42Part0 (by decide +kernel)

private theorem stageReceipt42Part2 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 36 = 300574 :=
  section_step (off:=24) (len:=12) (v:=161865) (w:=138709) stageReceipt42Part1 (by decide +kernel)

private theorem stageReceipt42Part3 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 48 = 438717 :=
  section_step (off:=36) (len:=12) (v:=300574) (w:=138143) stageReceipt42Part2 (by decide +kernel)

private theorem stageReceipt42Part4 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 60 = 561014 :=
  section_step (off:=48) (len:=12) (v:=438717) (w:=122297) stageReceipt42Part3 (by decide +kernel)

private theorem stageReceipt42Part5 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 72 = 660549 :=
  section_step (off:=60) (len:=12) (v:=561014) (w:=99535) stageReceipt42Part4 (by decide +kernel)

private theorem stageReceipt42Part6 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 84 = 736205 :=
  section_step (off:=72) (len:=12) (v:=660549) (w:=75656) stageReceipt42Part5 (by decide +kernel)

private theorem stageReceipt42Part7 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 96 = 790370 :=
  section_step (off:=84) (len:=12) (v:=736205) (w:=54165) stageReceipt42Part6 (by decide +kernel)

private theorem stageReceipt42Part8 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 108 = 829818 :=
  section_step (off:=96) (len:=12) (v:=790370) (w:=39448) stageReceipt42Part7 (by decide +kernel)

private theorem stageReceipt42Part9 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 120 = 860231 :=
  section_step (off:=108) (len:=12) (v:=829818) (w:=30413) stageReceipt42Part8 (by decide +kernel)

private theorem stageReceipt42Part10 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 132 = 883346 :=
  section_step (off:=120) (len:=12) (v:=860231) (w:=23115) stageReceipt42Part9 (by decide +kernel)

private theorem stageReceipt42Part11 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 144 = 900679 :=
  section_step (off:=132) (len:=12) (v:=883346) (w:=17333) stageReceipt42Part10 (by decide +kernel)

private theorem stageReceipt42Part12 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 156 = 914093 :=
  section_step (off:=144) (len:=12) (v:=900679) (w:=13414) stageReceipt42Part11 (by decide +kernel)

private theorem stageReceipt42Part13 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 168 = 925062 :=
  section_step (off:=156) (len:=12) (v:=914093) (w:=10969) stageReceipt42Part12 (by decide +kernel)

private theorem stageReceipt42Part14 : prefixAmount (massRow stageRow42 0.98) 0.98 (17/5) 192 170 = 926699 :=
  section_step (off:=168) (len:=2) (v:=925062) (w:=1637) stageReceipt42Part13 (by decide +kernel)

private theorem stageReceipt42 : 0<stageRow42.mass.lo ∧ 0<stageRow42.ratio.lo ∧ ordinaryGood stageRow42 0.98 (17/5) 1000 ⟨192,170,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt42Part14]
  decide +kernel

theorem stage1000Small3 : OrdinaryCovered ⟨⟨0.13,0.14⟩,⟨(1/6),0.9⟩,⟨16.9,29.4⟩⟩ 0.98 (17/5) 1000 :=
  (ordinaryMass _ _ _ 23.15 _ _ _ _
    (ordinaryMass _ _ _ 20.025 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 18.4625 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 17.68125 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 17.29062 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨16.9,17.29062⟩⟩ 0.98 (17/5) 1000 ⟨64,34,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨17.29062,17.68125⟩⟩ 0.98 (17/5) 1000 ⟨128,71,0.09⟩ stageReceipt2))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨16.9,17.68125⟩⟩ 0.98 (17/5) 1000 ⟨48,26,0.09⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 18.07187 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨17.68125,18.07187⟩⟩ 0.98 (17/5) 1000 ⟨192,111,0.09⟩ stageReceipt4)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨18.07187,18.4625⟩⟩ 0.98 (17/5) 1000 ⟨512,307,0.09⟩ stageReceipt5))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨17.68125,18.4625⟩⟩ 0.98 (17/5) 1000 ⟨96,56,0.09⟩ stageReceipt6)))
    (ordinaryMass _ _ _ 17.68125 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨16.9,17.68125⟩⟩ 0.98 (17/5) 1000 ⟨32,18,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨17.68125,18.4625⟩⟩ 0.98 (17/5) 1000 ⟨48,28,0.075⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.35,0.533333⟩,⟨16.9,18.4625⟩⟩ 0.98 (17/5) 1000 ⟨32,19,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 19.24375 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 18.85312 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨18.4625,18.85312⟩⟩ 0.98 (17/5) 1000 ⟨512,318,0.09⟩ stageReceipt10)
    (ordinaryRatio _ _ _ 0.189583 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.189583⟩,⟨18.85312,19.24375⟩⟩ 0.98 (17/5) 1000 ⟨192,125,0.09⟩ stageReceipt11)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.189583,0.2125⟩,⟨18.85312,19.24375⟩⟩ 0.98 (17/5) 1000 ⟨64,41,0.09⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨18.4625,19.24375⟩⟩ 0.98 (17/5) 1000 ⟨128,79,0.075⟩ stageReceipt13))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 19.63437 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨19.24375,19.63437⟩⟩ 0.98 (17/5) 1000 ⟨512,343,0.09⟩ stageReceipt14)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨19.63437,20.025⟩⟩ 0.98 (17/5) 1000 ⟨512,356,0.09⟩ stageReceipt15))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨19.24375,20.025⟩⟩ 0.98 (17/5) 1000 ⟨128,84,0.075⟩ stageReceipt16)))
    (ordinaryMass _ _ _ 19.24375 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨18.4625,19.24375⟩⟩ 0.98 (17/5) 1000 ⟨64,39,0.075⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨19.24375,20.025⟩⟩ 0.98 (17/5) 1000 ⟨64,40,0.075⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.35,0.533333⟩,⟨18.4625,20.025⟩⟩ 0.98 (17/5) 1000 ⟨48,31,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.533333,0.9⟩,⟨16.9,20.025⟩⟩ 0.98 (17/5) 1000 ⟨16,11,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 21.5875 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 20.80625 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 20.41562 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨20.025,20.41562⟩⟩ 0.98 (17/5) 1000 ⟨192,137,0.075⟩ stageReceipt21)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨20.41562,20.80625⟩⟩ 0.98 (17/5) 1000 ⟨128,94,0.075⟩ stageReceipt22))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨20.025,20.80625⟩⟩ 0.98 (17/5) 1000 ⟨96,66,0.075⟩ stageReceipt23))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨20.80625,21.5875⟩⟩ 0.98 (17/5) 1000 ⟨512,393,0.075⟩ stageReceipt24)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨20.80625,21.5875⟩⟩ 0.98 (17/5) 1000 ⟨64,46,0.075⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 20.80625 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨20.025,20.80625⟩⟩ 0.98 (17/5) 1000 ⟨64,42,0.06⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨20.80625,21.5875⟩⟩ 0.98 (17/5) 1000 ⟨48,32,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.35,0.533333⟩,⟨20.025,21.5875⟩⟩ 0.98 (17/5) 1000 ⟨48,32,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 22.36875 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨21.5875,22.36875⟩⟩ 0.98 (17/5) 1000 ⟨128,102,0.075⟩ stageReceipt29)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨21.5875,22.36875⟩⟩ 0.98 (17/5) 1000 ⟨48,35,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.258333⟩,⟨22.36875,23.15⟩⟩ 0.98 (17/5) 1000 ⟨256,198,0.075⟩ stageReceipt31))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨21.5875,23.15⟩⟩ 0.98 (17/5) 1000 ⟨96,67,0.06⟩ stageReceipt32))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.35,0.533333⟩,⟨21.5875,23.15⟩⟩ 0.98 (17/5) 1000 ⟨32,22,0.05⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.533333,0.9⟩,⟨20.025,23.15⟩⟩ 0.98 (17/5) 1000 ⟨16,12,0.05⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 26.275 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 24.7125 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.2125⟩,⟨23.15,24.7125⟩⟩ 0.98 (17/5) 1000 ⟨96,83,0.075⟩ stageReceipt35)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.2125,0.258333⟩,⟨23.15,24.7125⟩⟩ 0.98 (17/5) 1000 ⟨48,38,0.06⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨23.15,24.7125⟩⟩ 0.98 (17/5) 1000 ⟨48,35,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.258333⟩,⟨24.7125,26.275⟩⟩ 0.98 (17/5) 1000 ⟨96,81,0.06⟩ stageReceipt38)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨24.7125,26.275⟩⟩ 0.98 (17/5) 1000 ⟨24,18,0.05⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.35,0.533333⟩,⟨23.15,26.275⟩⟩ 0.98 (17/5) 1000 ⟨64,47,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.533333,0.9⟩,⟨23.15,26.275⟩⟩ 0.98 (17/5) 1000 ⟨16,12,0.04⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨(1/6),0.258333⟩,⟨26.275,29.4⟩⟩ 0.98 (17/5) 1000 ⟨192,170,0.05⟩ stageReceipt42)
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.258333,0.35⟩,⟨26.275,29.4⟩⟩ 0.98 (17/5) 1000 ⟨32,25,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.35,0.533333⟩,⟨26.275,29.4⟩⟩ 0.98 (17/5) 1000 ⟨32,24,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.13,0.14⟩,⟨0.533333,0.9⟩,⟨26.275,29.4⟩⟩ 0.98 (17/5) 1000 ⟨16,13,0.04⟩ (by decide +kernel)))))

end Borcea.InnerSignedAnnulus
