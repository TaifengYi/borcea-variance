import Borcea.EndpointInnerStageOrdinaryCover
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨22.5,22.99688⟩⟩

private theorem stageReceipt1Part0 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 12 = 81897 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=81897) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 24 = 257248 :=
  section_step (off:=12) (len:=12) (v:=81897) (w:=175351) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 36 = 448839 :=
  section_step (off:=24) (len:=12) (v:=257248) (w:=191591) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 48 = 613749 :=
  section_step (off:=36) (len:=12) (v:=448839) (w:=164910) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 60 = 735771 :=
  section_step (off:=48) (len:=12) (v:=613749) (w:=122022) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 72 = 817325 :=
  section_step (off:=60) (len:=12) (v:=735771) (w:=81554) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 84 = 870885 :=
  section_step (off:=72) (len:=12) (v:=817325) (w:=53560) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 96 = 904022 :=
  section_step (off:=84) (len:=12) (v:=870885) (w:=33137) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount (massRow stageRow1 0.974) 0.974 (17/5) 128 108 = 924551 :=
  section_step (off:=96) (len:=12) (v:=904022) (w:=20529) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1 : 0<stageRow1.mass.lo ∧ 0<stageRow1.ratio.lo ∧ ordinaryGood stageRow1 0.974 (17/5) 1000 ⟨128,108,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt1Part8]
  decide +kernel

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨22.99688,23.49375⟩⟩

private theorem stageReceipt2Part0 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 12 = 137356 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=137356) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 24 = 392018 :=
  section_step (off:=12) (len:=12) (v:=137356) (w:=254662) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 36 = 618874 :=
  section_step (off:=24) (len:=12) (v:=392018) (w:=226856) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 48 = 769292 :=
  section_step (off:=36) (len:=12) (v:=618874) (w:=150418) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 60 = 855101 :=
  section_step (off:=48) (len:=12) (v:=769292) (w:=85809) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 72 = 900996 :=
  section_step (off:=60) (len:=12) (v:=855101) (w:=45895) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2Part6 : prefixAmount (massRow stageRow2 0.974) 0.974 (17/5) 96 83 = 923411 :=
  section_step (off:=72) (len:=11) (v:=900996) (w:=22415) stageReceipt2Part5 (by decide +kernel)

private theorem stageReceipt2 : 0<stageRow2.mass.lo ∧ 0<stageRow2.ratio.lo ∧ ordinaryGood stageRow2 0.974 (17/5) 1000 ⟨96,83,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt2Part6]
  decide +kernel

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.2125,0.258333⟩,⟨22.5,23.49375⟩⟩

private theorem stageReceipt3Part0 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 12 = 129991 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=129991) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 24 = 361200 :=
  section_step (off:=12) (len:=12) (v:=129991) (w:=231209) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 36 = 569534 :=
  section_step (off:=24) (len:=12) (v:=361200) (w:=208334) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 48 = 718342 :=
  section_step (off:=36) (len:=12) (v:=569534) (w:=148808) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 60 = 815908 :=
  section_step (off:=48) (len:=12) (v:=718342) (w:=97566) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 72 = 879672 :=
  section_step (off:=60) (len:=12) (v:=815908) (w:=63764) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3Part6 : prefixAmount (massRow stageRow3 0.974) 0.974 (17/5) 96 75 = 891738 :=
  section_step (off:=72) (len:=3) (v:=879672) (w:=12066) stageReceipt3Part5 (by decide +kernel)

private theorem stageReceipt3 : 0<stageRow3.mass.lo ∧ 0<stageRow3.ratio.lo ∧ ordinaryGood stageRow3 0.974 (17/5) 1000 ⟨96,75,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt3Part6]
  decide +kernel

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨23.49375,24.4875⟩⟩

private theorem stageReceipt4Part0 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 12 = 86375 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=86375) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 24 = 268496 :=
  section_step (off:=12) (len:=12) (v:=86375) (w:=182121) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 36 = 463700 :=
  section_step (off:=24) (len:=12) (v:=268496) (w:=195204) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 48 = 628060 :=
  section_step (off:=36) (len:=12) (v:=463700) (w:=164360) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 60 = 746683 :=
  section_step (off:=48) (len:=12) (v:=628060) (w:=118623) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 72 = 823830 :=
  section_step (off:=60) (len:=12) (v:=746683) (w:=77147) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4Part6 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 84 = 873169 :=
  section_step (off:=72) (len:=12) (v:=823830) (w:=49339) stageReceipt4Part5 (by decide +kernel)

private theorem stageReceipt4Part7 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 96 = 902849 :=
  section_step (off:=84) (len:=12) (v:=873169) (w:=29680) stageReceipt4Part6 (by decide +kernel)

private theorem stageReceipt4Part8 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 108 = 920740 :=
  section_step (off:=96) (len:=12) (v:=902849) (w:=17891) stageReceipt4Part7 (by decide +kernel)

private theorem stageReceipt4Part9 : prefixAmount (massRow stageRow4 0.974) 0.974 (17/5) 128 113 = 926134 :=
  section_step (off:=108) (len:=5) (v:=920740) (w:=5394) stageReceipt4Part8 (by decide +kernel)

private theorem stageReceipt4 : 0<stageRow4.mass.lo ∧ 0<stageRow4.ratio.lo ∧ ordinaryGood stageRow4 0.974 (17/5) 1000 ⟨128,113,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt4Part9]
  decide +kernel

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨22.5,23.49375⟩⟩

private theorem stageReceipt6Part0 : prefixAmount (massRow stageRow6 0.974) 0.974 (17/5) 96 12 = 122295 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=122295) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount (massRow stageRow6 0.974) 0.974 (17/5) 96 24 = 328688 :=
  section_step (off:=12) (len:=12) (v:=122295) (w:=206393) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount (massRow stageRow6 0.974) 0.974 (17/5) 96 36 = 514213 :=
  section_step (off:=24) (len:=12) (v:=328688) (w:=185525) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount (massRow stageRow6 0.974) 0.974 (17/5) 96 48 = 654729 :=
  section_step (off:=36) (len:=12) (v:=514213) (w:=140516) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount (massRow stageRow6 0.974) 0.974 (17/5) 96 60 = 766074 :=
  section_step (off:=48) (len:=12) (v:=654729) (w:=111345) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount (massRow stageRow6 0.974) 0.974 (17/5) 96 69 = 845251 :=
  section_step (off:=60) (len:=9) (v:=766074) (w:=79177) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6 : 0<stageRow6.mass.lo ∧ 0<stageRow6.ratio.lo ∧ ordinaryGood stageRow6 0.974 (17/5) 1000 ⟨96,69,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt6Part5]
  decide +kernel

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨22.5,24.4875⟩⟩

private theorem stageReceipt8Part0 : prefixAmount (massRow stageRow8 0.974) 0.974 (17/5) 96 12 = 112997 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=112997) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount (massRow stageRow8 0.974) 0.974 (17/5) 96 24 = 284474 :=
  section_step (off:=12) (len:=12) (v:=112997) (w:=171477) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount (massRow stageRow8 0.974) 0.974 (17/5) 96 36 = 437865 :=
  section_step (off:=24) (len:=12) (v:=284474) (w:=153391) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount (massRow stageRow8 0.974) 0.974 (17/5) 96 48 = 568727 :=
  section_step (off:=36) (len:=12) (v:=437865) (w:=130862) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount (massRow stageRow8 0.974) 0.974 (17/5) 96 60 = 705471 :=
  section_step (off:=48) (len:=12) (v:=568727) (w:=136744) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount (massRow stageRow8 0.974) 0.974 (17/5) 96 69 = 804946 :=
  section_step (off:=60) (len:=9) (v:=705471) (w:=99475) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8 : 0<stageRow8.mass.lo ∧ 0<stageRow8.ratio.lo ∧ ordinaryGood stageRow8 0.974 (17/5) 1000 ⟨96,69,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt8Part5]
  decide +kernel

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨24.4875,26.475⟩⟩

private theorem stageReceipt9Part0 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 12 = 6881 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=6881) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 24 = 25879 :=
  section_step (off:=12) (len:=12) (v:=6881) (w:=18998) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 36 = 54703 :=
  section_step (off:=24) (len:=12) (v:=25879) (w:=28824) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 48 = 91266 :=
  section_step (off:=36) (len:=12) (v:=54703) (w:=36563) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 60 = 133697 :=
  section_step (off:=48) (len:=12) (v:=91266) (w:=42431) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 72 = 180327 :=
  section_step (off:=60) (len:=12) (v:=133697) (w:=46630) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9Part6 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 84 = 229688 :=
  section_step (off:=72) (len:=12) (v:=180327) (w:=49361) stageReceipt9Part5 (by decide +kernel)

private theorem stageReceipt9Part7 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 96 = 280506 :=
  section_step (off:=84) (len:=12) (v:=229688) (w:=50818) stageReceipt9Part6 (by decide +kernel)

private theorem stageReceipt9Part8 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 108 = 331691 :=
  section_step (off:=96) (len:=12) (v:=280506) (w:=51185) stageReceipt9Part7 (by decide +kernel)

private theorem stageReceipt9Part9 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 120 = 382331 :=
  section_step (off:=108) (len:=12) (v:=331691) (w:=50640) stageReceipt9Part8 (by decide +kernel)

private theorem stageReceipt9Part10 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 132 = 431668 :=
  section_step (off:=120) (len:=12) (v:=382331) (w:=49337) stageReceipt9Part9 (by decide +kernel)

private theorem stageReceipt9Part11 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 144 = 479105 :=
  section_step (off:=132) (len:=12) (v:=431668) (w:=47437) stageReceipt9Part10 (by decide +kernel)

private theorem stageReceipt9Part12 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 156 = 524177 :=
  section_step (off:=144) (len:=12) (v:=479105) (w:=45072) stageReceipt9Part11 (by decide +kernel)

private theorem stageReceipt9Part13 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 168 = 566546 :=
  section_step (off:=156) (len:=12) (v:=524177) (w:=42369) stageReceipt9Part12 (by decide +kernel)

private theorem stageReceipt9Part14 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 180 = 605979 :=
  section_step (off:=168) (len:=12) (v:=566546) (w:=39433) stageReceipt9Part13 (by decide +kernel)

private theorem stageReceipt9Part15 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 192 = 642340 :=
  section_step (off:=180) (len:=12) (v:=605979) (w:=36361) stageReceipt9Part14 (by decide +kernel)

private theorem stageReceipt9Part16 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 204 = 675579 :=
  section_step (off:=192) (len:=12) (v:=642340) (w:=33239) stageReceipt9Part15 (by decide +kernel)

private theorem stageReceipt9Part17 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 216 = 705710 :=
  section_step (off:=204) (len:=12) (v:=675579) (w:=30131) stageReceipt9Part16 (by decide +kernel)

private theorem stageReceipt9Part18 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 228 = 732809 :=
  section_step (off:=216) (len:=12) (v:=705710) (w:=27099) stageReceipt9Part17 (by decide +kernel)

private theorem stageReceipt9Part19 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 240 = 756991 :=
  section_step (off:=228) (len:=12) (v:=732809) (w:=24182) stageReceipt9Part18 (by decide +kernel)

private theorem stageReceipt9Part20 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 252 = 778411 :=
  section_step (off:=240) (len:=12) (v:=756991) (w:=21420) stageReceipt9Part19 (by decide +kernel)

private theorem stageReceipt9Part21 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 264 = 797370 :=
  section_step (off:=252) (len:=12) (v:=778411) (w:=18959) stageReceipt9Part20 (by decide +kernel)

private theorem stageReceipt9Part22 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 276 = 814359 :=
  section_step (off:=264) (len:=12) (v:=797370) (w:=16989) stageReceipt9Part21 (by decide +kernel)

private theorem stageReceipt9Part23 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 288 = 829531 :=
  section_step (off:=276) (len:=12) (v:=814359) (w:=15172) stageReceipt9Part22 (by decide +kernel)

private theorem stageReceipt9Part24 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 300 = 843019 :=
  section_step (off:=288) (len:=12) (v:=829531) (w:=13488) stageReceipt9Part23 (by decide +kernel)

private theorem stageReceipt9Part25 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 312 = 854956 :=
  section_step (off:=300) (len:=12) (v:=843019) (w:=11937) stageReceipt9Part24 (by decide +kernel)

private theorem stageReceipt9Part26 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 324 = 865472 :=
  section_step (off:=312) (len:=12) (v:=854956) (w:=10516) stageReceipt9Part25 (by decide +kernel)

private theorem stageReceipt9Part27 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 336 = 874698 :=
  section_step (off:=324) (len:=12) (v:=865472) (w:=9226) stageReceipt9Part26 (by decide +kernel)

private theorem stageReceipt9Part28 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 348 = 882758 :=
  section_step (off:=336) (len:=12) (v:=874698) (w:=8060) stageReceipt9Part27 (by decide +kernel)

private theorem stageReceipt9Part29 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 360 = 889767 :=
  section_step (off:=348) (len:=12) (v:=882758) (w:=7009) stageReceipt9Part28 (by decide +kernel)

private theorem stageReceipt9Part30 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 372 = 895841 :=
  section_step (off:=360) (len:=12) (v:=889767) (w:=6074) stageReceipt9Part29 (by decide +kernel)

private theorem stageReceipt9Part31 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 384 = 901078 :=
  section_step (off:=372) (len:=12) (v:=895841) (w:=5237) stageReceipt9Part30 (by decide +kernel)

private theorem stageReceipt9Part32 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 396 = 905652 :=
  section_step (off:=384) (len:=12) (v:=901078) (w:=4574) stageReceipt9Part31 (by decide +kernel)

private theorem stageReceipt9Part33 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 408 = 909714 :=
  section_step (off:=396) (len:=12) (v:=905652) (w:=4062) stageReceipt9Part32 (by decide +kernel)

private theorem stageReceipt9Part34 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 420 = 913322 :=
  section_step (off:=408) (len:=12) (v:=909714) (w:=3608) stageReceipt9Part33 (by decide +kernel)

private theorem stageReceipt9Part35 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 432 = 916529 :=
  section_step (off:=420) (len:=12) (v:=913322) (w:=3207) stageReceipt9Part34 (by decide +kernel)

private theorem stageReceipt9Part36 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 444 = 919381 :=
  section_step (off:=432) (len:=12) (v:=916529) (w:=2852) stageReceipt9Part35 (by decide +kernel)

private theorem stageReceipt9Part37 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 456 = 921917 :=
  section_step (off:=444) (len:=12) (v:=919381) (w:=2536) stageReceipt9Part36 (by decide +kernel)

private theorem stageReceipt9Part38 : prefixAmount (massRow stageRow9 0.974) 0.974 (17/5) 512 467 = 923999 :=
  section_step (off:=456) (len:=11) (v:=921917) (w:=2082) stageReceipt9Part37 (by decide +kernel)

private theorem stageReceipt9 : 0<stageRow9.mass.lo ∧ 0<stageRow9.ratio.lo ∧ ordinaryGood stageRow9 0.974 (17/5) 1000 ⟨512,467,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt9Part38]
  decide +kernel

private abbrev stageRow10 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.2125,0.258333⟩,⟨24.4875,26.475⟩⟩

private theorem stageReceipt10Part0 : prefixAmount (massRow stageRow10 0.974) 0.974 (17/5) 64 12 = 265958 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=265958) (by rfl) (by decide +kernel)

private theorem stageReceipt10Part1 : prefixAmount (massRow stageRow10 0.974) 0.974 (17/5) 64 24 = 597437 :=
  section_step (off:=12) (len:=12) (v:=265958) (w:=331479) stageReceipt10Part0 (by decide +kernel)

private theorem stageReceipt10Part2 : prefixAmount (massRow stageRow10 0.974) 0.974 (17/5) 64 36 = 785944 :=
  section_step (off:=24) (len:=12) (v:=597437) (w:=188507) stageReceipt10Part1 (by decide +kernel)

private theorem stageReceipt10Part3 : prefixAmount (massRow stageRow10 0.974) 0.974 (17/5) 64 48 = 877614 :=
  section_step (off:=36) (len:=12) (v:=785944) (w:=91670) stageReceipt10Part2 (by decide +kernel)

private theorem stageReceipt10Part4 : prefixAmount (massRow stageRow10 0.974) 0.974 (17/5) 64 55 = 908402 :=
  section_step (off:=48) (len:=7) (v:=877614) (w:=30788) stageReceipt10Part3 (by decide +kernel)

private theorem stageReceipt10 : 0<stageRow10.mass.lo ∧ 0<stageRow10.ratio.lo ∧ ordinaryGood stageRow10 0.974 (17/5) 1000 ⟨64,55,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt10Part4]
  decide +kernel

private abbrev stageRow11 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨24.4875,26.475⟩⟩

private theorem stageReceipt11Part0 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 12 = 83165 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=83165) (by rfl) (by decide +kernel)

private theorem stageReceipt11Part1 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 24 = 238070 :=
  section_step (off:=12) (len:=12) (v:=83165) (w:=154905) stageReceipt11Part0 (by decide +kernel)

private theorem stageReceipt11Part2 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 36 = 392694 :=
  section_step (off:=24) (len:=12) (v:=238070) (w:=154624) stageReceipt11Part1 (by decide +kernel)

private theorem stageReceipt11Part3 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 48 = 522894 :=
  section_step (off:=36) (len:=12) (v:=392694) (w:=130200) stageReceipt11Part2 (by decide +kernel)

private theorem stageReceipt11Part4 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 60 = 623959 :=
  section_step (off:=48) (len:=12) (v:=522894) (w:=101065) stageReceipt11Part3 (by decide +kernel)

private theorem stageReceipt11Part5 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 72 = 701840 :=
  section_step (off:=60) (len:=12) (v:=623959) (w:=77881) stageReceipt11Part4 (by decide +kernel)

private theorem stageReceipt11Part6 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 84 = 772219 :=
  section_step (off:=72) (len:=12) (v:=701840) (w:=70379) stageReceipt11Part5 (by decide +kernel)

private theorem stageReceipt11Part7 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 96 = 839607 :=
  section_step (off:=84) (len:=12) (v:=772219) (w:=67388) stageReceipt11Part6 (by decide +kernel)

private theorem stageReceipt11Part8 : prefixAmount (massRow stageRow11 0.974) 0.974 (17/5) 128 98 = 850904 :=
  section_step (off:=96) (len:=2) (v:=839607) (w:=11297) stageReceipt11Part7 (by decide +kernel)

private theorem stageReceipt11 : 0<stageRow11.mass.lo ∧ 0<stageRow11.ratio.lo ∧ ordinaryGood stageRow11 0.974 (17/5) 1000 ⟨128,98,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt11Part8]
  decide +kernel

private abbrev stageRow12 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨24.4875,26.475⟩⟩

private theorem stageReceipt12Part0 : prefixAmount (massRow stageRow12 0.974) 0.974 (17/5) 64 12 = 205961 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=205961) (by rfl) (by decide +kernel)

private theorem stageReceipt12Part1 : prefixAmount (massRow stageRow12 0.974) 0.974 (17/5) 64 24 = 431227 :=
  section_step (off:=12) (len:=12) (v:=205961) (w:=225266) stageReceipt12Part0 (by decide +kernel)

private theorem stageReceipt12Part2 : prefixAmount (massRow stageRow12 0.974) 0.974 (17/5) 64 36 = 606623 :=
  section_step (off:=24) (len:=12) (v:=431227) (w:=175396) stageReceipt12Part1 (by decide +kernel)

private theorem stageReceipt12Part3 : prefixAmount (massRow stageRow12 0.974) 0.974 (17/5) 64 48 = 804217 :=
  section_step (off:=36) (len:=12) (v:=606623) (w:=197594) stageReceipt12Part2 (by decide +kernel)

private theorem stageReceipt12 : 0<stageRow12.mass.lo ∧ 0<stageRow12.ratio.lo ∧ ordinaryGood stageRow12 0.974 (17/5) 1000 ⟨64,48,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt12Part3]
  decide +kernel

private abbrev stageRow14 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.258333⟩,⟨26.475,28.4625⟩⟩

private theorem stageReceipt14Part0 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 12 = 47186 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=47186) (by rfl) (by decide +kernel)

private theorem stageReceipt14Part1 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 24 = 157021 :=
  section_step (off:=12) (len:=12) (v:=47186) (w:=109835) stageReceipt14Part0 (by decide +kernel)

private theorem stageReceipt14Part2 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 36 = 291992 :=
  section_step (off:=24) (len:=12) (v:=157021) (w:=134971) stageReceipt14Part1 (by decide +kernel)

private theorem stageReceipt14Part3 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 48 = 426838 :=
  section_step (off:=36) (len:=12) (v:=291992) (w:=134846) stageReceipt14Part2 (by decide +kernel)

private theorem stageReceipt14Part4 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 60 = 546638 :=
  section_step (off:=48) (len:=12) (v:=426838) (w:=119800) stageReceipt14Part3 (by decide +kernel)

private theorem stageReceipt14Part5 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 72 = 644503 :=
  section_step (off:=60) (len:=12) (v:=546638) (w:=97865) stageReceipt14Part4 (by decide +kernel)

private theorem stageReceipt14Part6 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 84 = 719170 :=
  section_step (off:=72) (len:=12) (v:=644503) (w:=74667) stageReceipt14Part5 (by decide +kernel)

private theorem stageReceipt14Part7 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 96 = 772821 :=
  section_step (off:=84) (len:=12) (v:=719170) (w:=53651) stageReceipt14Part6 (by decide +kernel)

private theorem stageReceipt14Part8 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 108 = 812091 :=
  section_step (off:=96) (len:=12) (v:=772821) (w:=39270) stageReceipt14Part7 (by decide +kernel)

private theorem stageReceipt14Part9 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 120 = 842478 :=
  section_step (off:=108) (len:=12) (v:=812091) (w:=30387) stageReceipt14Part8 (by decide +kernel)

private theorem stageReceipt14Part10 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 132 = 865651 :=
  section_step (off:=120) (len:=12) (v:=842478) (w:=23173) stageReceipt14Part9 (by decide +kernel)

private theorem stageReceipt14Part11 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 144 = 883080 :=
  section_step (off:=132) (len:=12) (v:=865651) (w:=17429) stageReceipt14Part10 (by decide +kernel)

private theorem stageReceipt14Part12 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 156 = 896687 :=
  section_step (off:=144) (len:=12) (v:=883080) (w:=13607) stageReceipt14Part11 (by decide +kernel)

private theorem stageReceipt14Part13 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 168 = 908023 :=
  section_step (off:=156) (len:=12) (v:=896687) (w:=11336) stageReceipt14Part12 (by decide +kernel)

private theorem stageReceipt14Part14 : prefixAmount (massRow stageRow14 0.974) 0.974 (17/5) 192 172 = 911406 :=
  section_step (off:=168) (len:=4) (v:=908023) (w:=3383) stageReceipt14Part13 (by decide +kernel)

private theorem stageReceipt14 : 0<stageRow14.mass.lo ∧ 0<stageRow14.ratio.lo ∧ ordinaryGood stageRow14 0.974 (17/5) 1000 ⟨192,172,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt14Part14]
  decide +kernel

private abbrev stageRow18 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨26.475,30.45⟩⟩

private theorem stageReceipt18Part0 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 12 = 42934 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=42934) (by rfl) (by decide +kernel)

private theorem stageReceipt18Part1 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 24 = 125475 :=
  section_step (off:=12) (len:=12) (v:=42934) (w:=82541) stageReceipt18Part0 (by decide +kernel)

private theorem stageReceipt18Part2 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 36 = 213158 :=
  section_step (off:=24) (len:=12) (v:=125475) (w:=87683) stageReceipt18Part1 (by decide +kernel)

private theorem stageReceipt18Part3 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 48 = 294409 :=
  section_step (off:=36) (len:=12) (v:=213158) (w:=81251) stageReceipt18Part2 (by decide +kernel)

private theorem stageReceipt18Part4 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 60 = 366427 :=
  section_step (off:=48) (len:=12) (v:=294409) (w:=72018) stageReceipt18Part3 (by decide +kernel)

private theorem stageReceipt18Part5 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 72 = 429597 :=
  section_step (off:=60) (len:=12) (v:=366427) (w:=63170) stageReceipt18Part4 (by decide +kernel)

private theorem stageReceipt18Part6 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 84 = 485304 :=
  section_step (off:=72) (len:=12) (v:=429597) (w:=55707) stageReceipt18Part5 (by decide +kernel)

private theorem stageReceipt18Part7 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 96 = 535103 :=
  section_step (off:=84) (len:=12) (v:=485304) (w:=49799) stageReceipt18Part6 (by decide +kernel)

private theorem stageReceipt18Part8 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 108 = 588914 :=
  section_step (off:=96) (len:=12) (v:=535103) (w:=53811) stageReceipt18Part7 (by decide +kernel)

private theorem stageReceipt18Part9 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 120 = 651928 :=
  section_step (off:=108) (len:=12) (v:=588914) (w:=63014) stageReceipt18Part8 (by decide +kernel)

private theorem stageReceipt18Part10 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 132 = 714193 :=
  section_step (off:=120) (len:=12) (v:=651928) (w:=62265) stageReceipt18Part9 (by decide +kernel)

private theorem stageReceipt18Part11 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 144 = 776825 :=
  section_step (off:=132) (len:=12) (v:=714193) (w:=62632) stageReceipt18Part10 (by decide +kernel)

private theorem stageReceipt18Part12 : prefixAmount (massRow stageRow18 0.974) 0.974 (17/5) 192 150 = 808650 :=
  section_step (off:=144) (len:=6) (v:=776825) (w:=31825) stageReceipt18Part11 (by decide +kernel)

private theorem stageReceipt18 : 0<stageRow18.mass.lo ∧ 0<stageRow18.ratio.lo ∧ ordinaryGood stageRow18 0.974 (17/5) 1000 ⟨192,150,0.04⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt18Part12]
  decide +kernel

private abbrev stageRow20 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.258333⟩,⟨30.45,34.425⟩⟩

private theorem stageReceipt20Part0 : prefixAmount (massRow stageRow20 0.974) 0.974 (17/5) 64 12 = 336836 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=336836) (by rfl) (by decide +kernel)

private theorem stageReceipt20Part1 : prefixAmount (massRow stageRow20 0.974) 0.974 (17/5) 64 24 = 694406 :=
  section_step (off:=12) (len:=12) (v:=336836) (w:=357570) stageReceipt20Part0 (by decide +kernel)

private theorem stageReceipt20Part2 : prefixAmount (massRow stageRow20 0.974) 0.974 (17/5) 64 36 = 836043 :=
  section_step (off:=24) (len:=12) (v:=694406) (w:=141637) stageReceipt20Part1 (by decide +kernel)

private theorem stageReceipt20Part3 : prefixAmount (massRow stageRow20 0.974) 0.974 (17/5) 64 48 = 885433 :=
  section_step (off:=36) (len:=12) (v:=836043) (w:=49390) stageReceipt20Part2 (by decide +kernel)

private theorem stageReceipt20Part4 : prefixAmount (massRow stageRow20 0.974) 0.974 (17/5) 64 60 = 906077 :=
  section_step (off:=48) (len:=12) (v:=885433) (w:=20644) stageReceipt20Part3 (by decide +kernel)

private theorem stageReceipt20 : 0<stageRow20.mass.lo ∧ 0<stageRow20.ratio.lo ∧ ordinaryGood stageRow20 0.974 (17/5) 1000 ⟨64,60,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt20Part4]
  decide +kernel

private abbrev stageRow23 : Borcea.InnerRatioGrid.Row := ⟨⟨0.15,0.16⟩,⟨(1/6),0.35⟩,⟨34.425,38.4⟩⟩

private theorem stageReceipt23Part0 : prefixAmount (massRow stageRow23 0.974) 0.974 (17/5) 64 12 = 348877 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=348877) (by rfl) (by decide +kernel)

private theorem stageReceipt23Part1 : prefixAmount (massRow stageRow23 0.974) 0.974 (17/5) 64 24 = 673058 :=
  section_step (off:=12) (len:=12) (v:=348877) (w:=324181) stageReceipt23Part0 (by decide +kernel)

private theorem stageReceipt23Part2 : prefixAmount (massRow stageRow23 0.974) 0.974 (17/5) 64 36 = 781329 :=
  section_step (off:=24) (len:=12) (v:=673058) (w:=108271) stageReceipt23Part1 (by decide +kernel)

private theorem stageReceipt23Part3 : prefixAmount (massRow stageRow23 0.974) 0.974 (17/5) 64 48 = 835323 :=
  section_step (off:=36) (len:=12) (v:=781329) (w:=53994) stageReceipt23Part2 (by decide +kernel)

private theorem stageReceipt23Part4 : prefixAmount (massRow stageRow23 0.974) 0.974 (17/5) 64 57 = 878576 :=
  section_step (off:=48) (len:=9) (v:=835323) (w:=43253) stageReceipt23Part3 (by decide +kernel)

private theorem stageReceipt23 : 0<stageRow23.mass.lo ∧ 0<stageRow23.ratio.lo ∧ ordinaryGood stageRow23 0.974 (17/5) 1000 ⟨64,57,0.04⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt23Part4]
  decide +kernel

theorem stage1000Small5 : OrdinaryCovered ⟨⟨0.15,0.16⟩,⟨(1/6),0.9⟩,⟨22.5,38.4⟩⟩ 0.974 (17/5) 1000 :=
  (ordinaryMass _ _ _ 30.45 _ _ _ _
    (ordinaryMass _ _ _ 26.475 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 24.4875 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 23.49375 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinaryMass _ _ _ 22.99688 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨22.5,22.99688⟩⟩ 0.974 (17/5) 1000 ⟨128,108,0.075⟩ stageReceipt1)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨22.99688,23.49375⟩⟩ 0.974 (17/5) 1000 ⟨96,83,0.075⟩ stageReceipt2))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.2125,0.258333⟩,⟨22.5,23.49375⟩⟩ 0.974 (17/5) 1000 ⟨96,75,0.06⟩ stageReceipt3))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨23.49375,24.4875⟩⟩ 0.974 (17/5) 1000 ⟨128,113,0.075⟩ stageReceipt4)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.2125,0.258333⟩,⟨23.49375,24.4875⟩⟩ 0.974 (17/5) 1000 ⟨48,39,0.06⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 23.49375 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨22.5,23.49375⟩⟩ 0.974 (17/5) 1000 ⟨96,69,0.06⟩ stageReceipt6)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨23.49375,24.4875⟩⟩ 0.974 (17/5) 1000 ⟨64,47,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨22.5,24.4875⟩⟩ 0.974 (17/5) 1000 ⟨96,69,0.05⟩ stageReceipt8))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.2125⟩,⟨24.4875,26.475⟩⟩ 0.974 (17/5) 1000 ⟨512,467,0.06⟩ stageReceipt9)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.2125,0.258333⟩,⟨24.4875,26.475⟩⟩ 0.974 (17/5) 1000 ⟨64,55,0.06⟩ stageReceipt10))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨24.4875,26.475⟩⟩ 0.974 (17/5) 1000 ⟨128,98,0.05⟩ stageReceipt11))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨24.4875,26.475⟩⟩ 0.974 (17/5) 1000 ⟨64,48,0.05⟩ stageReceipt12)))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.533333,0.9⟩,⟨22.5,26.475⟩⟩ 0.974 (17/5) 1000 ⟨16,12,0.04⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 28.4625 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.258333⟩,⟨26.475,28.4625⟩⟩ 0.974 (17/5) 1000 ⟨192,172,0.06⟩ stageReceipt14)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.258333⟩,⟨28.4625,30.45⟩⟩ 0.974 (17/5) 1000 ⟨48,44,0.05⟩ (by decide +kernel)))
    (ordinaryMass _ _ _ 28.4625 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨26.475,28.4625⟩⟩ 0.974 (17/5) 1000 ⟨48,38,0.05⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨28.4625,30.45⟩⟩ 0.974 (17/5) 1000 ⟨24,20,0.04⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨26.475,30.45⟩⟩ 0.974 (17/5) 1000 ⟨192,150,0.04⟩ stageReceipt18))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.533333,0.9⟩,⟨26.475,30.45⟩⟩ 0.974 (17/5) 1000 ⟨16,13,0.04⟩ (by decide +kernel))))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 34.425 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.258333⟩,⟨30.45,34.425⟩⟩ 0.974 (17/5) 1000 ⟨64,60,0.05⟩ stageReceipt20)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.258333,0.35⟩,⟨30.45,34.425⟩⟩ 0.974 (17/5) 1000 ⟨24,20,0.04⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨30.45,34.425⟩⟩ 0.974 (17/5) 1000 ⟨32,25,0.04⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨(1/6),0.35⟩,⟨34.425,38.4⟩⟩ 0.974 (17/5) 1000 ⟨64,57,0.04⟩ stageReceipt23)
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.35,0.533333⟩,⟨34.425,38.4⟩⟩ 0.974 (17/5) 1000 ⟨24,19,0.04⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.15,0.16⟩,⟨0.533333,0.9⟩,⟨30.45,38.4⟩⟩ 0.974 (17/5) 1000 ⟨16,13,0.025⟩ (by decide +kernel))))

end Borcea.InnerSignedAnnulus
