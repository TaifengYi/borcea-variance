import Borcea.EndpointInnerStageOrdinaryCover
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨16.45313,17.1375⟩⟩

private theorem stageReceipt5Part0 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 12 = 30223 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=30223) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 24 = 107575 :=
  section_step (off:=12) (len:=12) (v:=30223) (w:=77352) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 36 = 214060 :=
  section_step (off:=24) (len:=12) (v:=107575) (w:=106485) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 48 = 334630 :=
  section_step (off:=36) (len:=12) (v:=214060) (w:=120570) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 60 = 457445 :=
  section_step (off:=48) (len:=12) (v:=334630) (w:=122815) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 72 = 573879 :=
  section_step (off:=60) (len:=12) (v:=457445) (w:=116434) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5Part6 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 84 = 678306 :=
  section_step (off:=72) (len:=12) (v:=573879) (w:=104427) stageReceipt5Part5 (by decide +kernel)

private theorem stageReceipt5Part7 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 96 = 767703 :=
  section_step (off:=84) (len:=12) (v:=678306) (w:=89397) stageReceipt5Part6 (by decide +kernel)

private theorem stageReceipt5Part8 : prefixAmount (massRow stageRow5 0.983) 0.983 (17/5) 192 102 = 807258 :=
  section_step (off:=96) (len:=6) (v:=767703) (w:=39555) stageReceipt5Part7 (by decide +kernel)

private theorem stageReceipt5 : 0<stageRow5.mass.lo ∧ 0<stageRow5.ratio.lo ∧ ordinaryGood stageRow5 0.983 (17/5) 1000 ⟨192,102,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt5Part8]
  decide +kernel

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨17.1375,17.82187⟩⟩

private theorem stageReceipt9Part0 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 12 = 31287 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=31287) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 24 = 110823 :=
  section_step (off:=12) (len:=12) (v:=31287) (w:=79536) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 36 = 219411 :=
  section_step (off:=24) (len:=12) (v:=110823) (w:=108588) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 48 = 341241 :=
  section_step (off:=36) (len:=12) (v:=219411) (w:=121830) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 60 = 464104 :=
  section_step (off:=48) (len:=12) (v:=341241) (w:=122863) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 72 = 579323 :=
  section_step (off:=60) (len:=12) (v:=464104) (w:=115219) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9Part6 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 84 = 681451 :=
  section_step (off:=72) (len:=12) (v:=579323) (w:=102128) stageReceipt9Part5 (by decide +kernel)

private theorem stageReceipt9Part7 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 96 = 767771 :=
  section_step (off:=84) (len:=12) (v:=681451) (w:=86320) stageReceipt9Part6 (by decide +kernel)

private theorem stageReceipt9Part8 : prefixAmount (massRow stageRow9 0.983) 0.983 (17/5) 192 107 = 833926 :=
  section_step (off:=96) (len:=11) (v:=767771) (w:=66155) stageReceipt9Part7 (by decide +kernel)

private theorem stageReceipt9 : 0<stageRow9.mass.lo ∧ 0<stageRow9.ratio.lo ∧ ordinaryGood stageRow9 0.983 (17/5) 1000 ⟨192,107,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt9Part8]
  decide +kernel

private abbrev stageRow11 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨17.82187,18.50625⟩⟩

private theorem stageReceipt11Part0 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 12 = 4885 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=4885) (by rfl) (by decide +kernel)

private theorem stageReceipt11Part1 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 24 = 18667 :=
  section_step (off:=12) (len:=12) (v:=4885) (w:=13782) stageReceipt11Part0 (by decide +kernel)

private theorem stageReceipt11Part2 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 36 = 40103 :=
  section_step (off:=24) (len:=12) (v:=18667) (w:=21436) stageReceipt11Part1 (by decide +kernel)

private theorem stageReceipt11Part3 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 48 = 68009 :=
  section_step (off:=36) (len:=12) (v:=40103) (w:=27906) stageReceipt11Part2 (by decide +kernel)

private theorem stageReceipt11Part4 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 60 = 101279 :=
  section_step (off:=48) (len:=12) (v:=68009) (w:=33270) stageReceipt11Part3 (by decide +kernel)

private theorem stageReceipt11Part5 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 72 = 138873 :=
  section_step (off:=60) (len:=12) (v:=101279) (w:=37594) stageReceipt11Part4 (by decide +kernel)

private theorem stageReceipt11Part6 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 84 = 179829 :=
  section_step (off:=72) (len:=12) (v:=138873) (w:=40956) stageReceipt11Part5 (by decide +kernel)

private theorem stageReceipt11Part7 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 96 = 223266 :=
  section_step (off:=84) (len:=12) (v:=179829) (w:=43437) stageReceipt11Part6 (by decide +kernel)

private theorem stageReceipt11Part8 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 108 = 268378 :=
  section_step (off:=96) (len:=12) (v:=223266) (w:=45112) stageReceipt11Part7 (by decide +kernel)

private theorem stageReceipt11Part9 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 120 = 314445 :=
  section_step (off:=108) (len:=12) (v:=268378) (w:=46067) stageReceipt11Part8 (by decide +kernel)

private theorem stageReceipt11Part10 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 132 = 360821 :=
  section_step (off:=120) (len:=12) (v:=314445) (w:=46376) stageReceipt11Part9 (by decide +kernel)

private theorem stageReceipt11Part11 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 144 = 406940 :=
  section_step (off:=132) (len:=12) (v:=360821) (w:=46119) stageReceipt11Part10 (by decide +kernel)

private theorem stageReceipt11Part12 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 156 = 452315 :=
  section_step (off:=144) (len:=12) (v:=406940) (w:=45375) stageReceipt11Part11 (by decide +kernel)

private theorem stageReceipt11Part13 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 168 = 496529 :=
  section_step (off:=156) (len:=12) (v:=452315) (w:=44214) stageReceipt11Part12 (by decide +kernel)

private theorem stageReceipt11Part14 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 180 = 539236 :=
  section_step (off:=168) (len:=12) (v:=496529) (w:=42707) stageReceipt11Part13 (by decide +kernel)

private theorem stageReceipt11Part15 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 192 = 580154 :=
  section_step (off:=180) (len:=12) (v:=539236) (w:=40918) stageReceipt11Part14 (by decide +kernel)

private theorem stageReceipt11Part16 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 204 = 619066 :=
  section_step (off:=192) (len:=12) (v:=580154) (w:=38912) stageReceipt11Part15 (by decide +kernel)

private theorem stageReceipt11Part17 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 216 = 655806 :=
  section_step (off:=204) (len:=12) (v:=619066) (w:=36740) stageReceipt11Part16 (by decide +kernel)

private theorem stageReceipt11Part18 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 228 = 690266 :=
  section_step (off:=216) (len:=12) (v:=655806) (w:=34460) stageReceipt11Part17 (by decide +kernel)

private theorem stageReceipt11Part19 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 240 = 722379 :=
  section_step (off:=228) (len:=12) (v:=690266) (w:=32113) stageReceipt11Part18 (by decide +kernel)

private theorem stageReceipt11Part20 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 252 = 752121 :=
  section_step (off:=240) (len:=12) (v:=722379) (w:=29742) stageReceipt11Part19 (by decide +kernel)

private theorem stageReceipt11Part21 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 264 = 779622 :=
  section_step (off:=252) (len:=12) (v:=752121) (w:=27501) stageReceipt11Part20 (by decide +kernel)

private theorem stageReceipt11Part22 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 276 = 805277 :=
  section_step (off:=264) (len:=12) (v:=779622) (w:=25655) stageReceipt11Part21 (by decide +kernel)

private theorem stageReceipt11Part23 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 288 = 829140 :=
  section_step (off:=276) (len:=12) (v:=805277) (w:=23863) stageReceipt11Part22 (by decide +kernel)

private theorem stageReceipt11Part24 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 300 = 851256 :=
  section_step (off:=288) (len:=12) (v:=829140) (w:=22116) stageReceipt11Part23 (by decide +kernel)

private theorem stageReceipt11Part25 : prefixAmount (massRow stageRow11 0.983) 0.983 (17/5) 512 301 = 853021 :=
  section_step (off:=300) (len:=1) (v:=851256) (w:=1765) stageReceipt11Part24 (by decide +kernel)

private theorem stageReceipt11 : 0<stageRow11.mass.lo ∧ 0<stageRow11.ratio.lo ∧ ordinaryGood stageRow11 0.983 (17/5) 1000 ⟨512,301,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt11Part25]
  decide +kernel

private abbrev stageRow13 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨17.1375,18.50625⟩⟩

private theorem stageReceipt13Part0 : prefixAmount (massRow stageRow13 0.983) 0.983 (17/5) 96 12 = 105547 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=105547) (by rfl) (by decide +kernel)

private theorem stageReceipt13Part1 : prefixAmount (massRow stageRow13 0.983) 0.983 (17/5) 96 24 = 308356 :=
  section_step (off:=12) (len:=12) (v:=105547) (w:=202809) stageReceipt13Part0 (by decide +kernel)

private theorem stageReceipt13Part2 : prefixAmount (massRow stageRow13 0.983) 0.983 (17/5) 96 36 = 517660 :=
  section_step (off:=24) (len:=12) (v:=308356) (w:=209304) stageReceipt13Part1 (by decide +kernel)

private theorem stageReceipt13Part3 : prefixAmount (massRow stageRow13 0.983) 0.983 (17/5) 96 48 = 699368 :=
  section_step (off:=36) (len:=12) (v:=517660) (w:=181708) stageReceipt13Part2 (by decide +kernel)

private theorem stageReceipt13Part4 : prefixAmount (massRow stageRow13 0.983) 0.983 (17/5) 96 55 = 793282 :=
  section_step (off:=48) (len:=7) (v:=699368) (w:=93914) stageReceipt13Part3 (by decide +kernel)

private theorem stageReceipt13 : 0<stageRow13.mass.lo ∧ 0<stageRow13.ratio.lo ∧ ordinaryGood stageRow13 0.983 (17/5) 1000 ⟨96,55,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt13Part4]
  decide +kernel

private abbrev stageRow15 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨18.50625,19.19063⟩⟩

private theorem stageReceipt15Part0 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 12 = 5056 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5056) (by rfl) (by decide +kernel)

private theorem stageReceipt15Part1 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 24 = 19288 :=
  section_step (off:=12) (len:=12) (v:=5056) (w:=14232) stageReceipt15Part0 (by decide +kernel)

private theorem stageReceipt15Part2 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 36 = 41365 :=
  section_step (off:=24) (len:=12) (v:=19288) (w:=22077) stageReceipt15Part1 (by decide +kernel)

private theorem stageReceipt15Part3 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 48 = 70024 :=
  section_step (off:=36) (len:=12) (v:=41365) (w:=28659) stageReceipt15Part2 (by decide +kernel)

private theorem stageReceipt15Part4 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 60 = 104086 :=
  section_step (off:=48) (len:=12) (v:=70024) (w:=34062) stageReceipt15Part3 (by decide +kernel)

private theorem stageReceipt15Part5 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 72 = 142455 :=
  section_step (off:=60) (len:=12) (v:=104086) (w:=38369) stageReceipt15Part4 (by decide +kernel)

private theorem stageReceipt15Part6 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 84 = 184123 :=
  section_step (off:=72) (len:=12) (v:=142455) (w:=41668) stageReceipt15Part5 (by decide +kernel)

private theorem stageReceipt15Part7 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 96 = 228165 :=
  section_step (off:=84) (len:=12) (v:=184123) (w:=44042) stageReceipt15Part6 (by decide +kernel)

private theorem stageReceipt15Part8 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 108 = 273751 :=
  section_step (off:=96) (len:=12) (v:=228165) (w:=45586) stageReceipt15Part7 (by decide +kernel)

private theorem stageReceipt15Part9 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 120 = 320131 :=
  section_step (off:=108) (len:=12) (v:=273751) (w:=46380) stageReceipt15Part8 (by decide +kernel)

private theorem stageReceipt15Part10 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 132 = 366649 :=
  section_step (off:=120) (len:=12) (v:=320131) (w:=46518) stageReceipt15Part9 (by decide +kernel)

private theorem stageReceipt15Part11 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 144 = 412735 :=
  section_step (off:=132) (len:=12) (v:=366649) (w:=46086) stageReceipt15Part10 (by decide +kernel)

private theorem stageReceipt15Part12 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 156 = 457898 :=
  section_step (off:=144) (len:=12) (v:=412735) (w:=45163) stageReceipt15Part11 (by decide +kernel)

private theorem stageReceipt15Part13 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 168 = 501725 :=
  section_step (off:=156) (len:=12) (v:=457898) (w:=43827) stageReceipt15Part12 (by decide +kernel)

private theorem stageReceipt15Part14 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 180 = 543882 :=
  section_step (off:=168) (len:=12) (v:=501725) (w:=42157) stageReceipt15Part13 (by decide +kernel)

private theorem stageReceipt15Part15 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 192 = 584099 :=
  section_step (off:=180) (len:=12) (v:=543882) (w:=40217) stageReceipt15Part14 (by decide +kernel)

private theorem stageReceipt15Part16 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 204 = 622175 :=
  section_step (off:=192) (len:=12) (v:=584099) (w:=38076) stageReceipt15Part15 (by decide +kernel)

private theorem stageReceipt15Part17 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 216 = 657961 :=
  section_step (off:=204) (len:=12) (v:=622175) (w:=35786) stageReceipt15Part16 (by decide +kernel)

private theorem stageReceipt15Part18 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 228 = 691370 :=
  section_step (off:=216) (len:=12) (v:=657961) (w:=33409) stageReceipt15Part17 (by decide +kernel)

private theorem stageReceipt15Part19 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 240 = 722352 :=
  section_step (off:=228) (len:=12) (v:=691370) (w:=30982) stageReceipt15Part18 (by decide +kernel)

private theorem stageReceipt15Part20 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 252 = 750903 :=
  section_step (off:=240) (len:=12) (v:=722352) (w:=28551) stageReceipt15Part19 (by decide +kernel)

private theorem stageReceipt15Part21 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 264 = 777173 :=
  section_step (off:=252) (len:=12) (v:=750903) (w:=26270) stageReceipt15Part20 (by decide +kernel)

private theorem stageReceipt15Part22 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 276 = 801570 :=
  section_step (off:=264) (len:=12) (v:=777173) (w:=24397) stageReceipt15Part21 (by decide +kernel)

private theorem stageReceipt15Part23 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 288 = 824159 :=
  section_step (off:=276) (len:=12) (v:=801570) (w:=22589) stageReceipt15Part22 (by decide +kernel)

private theorem stageReceipt15Part24 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 300 = 844993 :=
  section_step (off:=288) (len:=12) (v:=824159) (w:=20834) stageReceipt15Part23 (by decide +kernel)

private theorem stageReceipt15Part25 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 312 = 864138 :=
  section_step (off:=300) (len:=12) (v:=844993) (w:=19145) stageReceipt15Part24 (by decide +kernel)

private theorem stageReceipt15Part26 : prefixAmount (massRow stageRow15 0.983) 0.983 (17/5) 512 317 = 871633 :=
  section_step (off:=312) (len:=5) (v:=864138) (w:=7495) stageReceipt15Part25 (by decide +kernel)

private theorem stageReceipt15 : 0<stageRow15.mass.lo ∧ 0<stageRow15.ratio.lo ∧ ordinaryGood stageRow15 0.983 (17/5) 1000 ⟨512,317,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt15Part26]
  decide +kernel

private abbrev stageRow17 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨19.19063,19.875⟩⟩

private theorem stageReceipt17Part0 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 12 = 19971 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=19971) (by rfl) (by decide +kernel)

private theorem stageReceipt17Part1 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 24 = 72252 :=
  section_step (off:=12) (len:=12) (v:=19971) (w:=52281) stageReceipt17Part0 (by decide +kernel)

private theorem stageReceipt17Part2 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 36 = 146472 :=
  section_step (off:=24) (len:=12) (v:=72252) (w:=74220) stageReceipt17Part1 (by decide +kernel)

private theorem stageReceipt17Part3 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 48 = 233756 :=
  section_step (off:=36) (len:=12) (v:=146472) (w:=87284) stageReceipt17Part2 (by decide +kernel)

private theorem stageReceipt17Part4 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 60 = 326790 :=
  section_step (off:=48) (len:=12) (v:=233756) (w:=93034) stageReceipt17Part3 (by decide +kernel)

private theorem stageReceipt17Part5 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 72 = 419808 :=
  section_step (off:=60) (len:=12) (v:=326790) (w:=93018) stageReceipt17Part4 (by decide +kernel)

private theorem stageReceipt17Part6 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 84 = 508522 :=
  section_step (off:=72) (len:=12) (v:=419808) (w:=88714) stageReceipt17Part5 (by decide +kernel)

private theorem stageReceipt17Part7 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 96 = 589980 :=
  section_step (off:=84) (len:=12) (v:=508522) (w:=81458) stageReceipt17Part6 (by decide +kernel)

private theorem stageReceipt17Part8 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 108 = 662397 :=
  section_step (off:=96) (len:=12) (v:=589980) (w:=72417) stageReceipt17Part7 (by decide +kernel)

private theorem stageReceipt17Part9 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 120 = 724955 :=
  section_step (off:=108) (len:=12) (v:=662397) (w:=62558) stageReceipt17Part8 (by decide +kernel)

private theorem stageReceipt17Part10 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 132 = 777697 :=
  section_step (off:=120) (len:=12) (v:=724955) (w:=52742) stageReceipt17Part9 (by decide +kernel)

private theorem stageReceipt17Part11 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 144 = 822462 :=
  section_step (off:=132) (len:=12) (v:=777697) (w:=44765) stageReceipt17Part10 (by decide +kernel)

private theorem stageReceipt17Part12 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 156 = 860209 :=
  section_step (off:=144) (len:=12) (v:=822462) (w:=37747) stageReceipt17Part11 (by decide +kernel)

private theorem stageReceipt17Part13 : prefixAmount (massRow stageRow17 0.983) 0.983 (17/5) 256 167 = 889177 :=
  section_step (off:=156) (len:=11) (v:=860209) (w:=28968) stageReceipt17Part12 (by decide +kernel)

private theorem stageReceipt17 : 0<stageRow17.mass.lo ∧ 0<stageRow17.ratio.lo ∧ ordinaryGood stageRow17 0.983 (17/5) 1000 ⟨256,167,0.09⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt17Part13]
  decide +kernel

private abbrev stageRow19 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨18.50625,19.875⟩⟩

private theorem stageReceipt19Part0 : prefixAmount (massRow stageRow19 0.983) 0.983 (17/5) 96 12 = 110515 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=110515) (by rfl) (by decide +kernel)

private theorem stageReceipt19Part1 : prefixAmount (massRow stageRow19 0.983) 0.983 (17/5) 96 24 = 315257 :=
  section_step (off:=12) (len:=12) (v:=110515) (w:=204742) stageReceipt19Part0 (by decide +kernel)

private theorem stageReceipt19Part2 : prefixAmount (massRow stageRow19 0.983) 0.983 (17/5) 96 36 = 518354 :=
  section_step (off:=24) (len:=12) (v:=315257) (w:=203097) stageReceipt19Part1 (by decide +kernel)

private theorem stageReceipt19Part3 : prefixAmount (massRow stageRow19 0.983) 0.983 (17/5) 96 48 = 687850 :=
  section_step (off:=36) (len:=12) (v:=518354) (w:=169496) stageReceipt19Part2 (by decide +kernel)

private theorem stageReceipt19Part4 : prefixAmount (massRow stageRow19 0.983) 0.983 (17/5) 96 59 = 820776 :=
  section_step (off:=48) (len:=11) (v:=687850) (w:=132926) stageReceipt19Part3 (by decide +kernel)

private theorem stageReceipt19 : 0<stageRow19.mass.lo ∧ 0<stageRow19.ratio.lo ∧ ordinaryGood stageRow19 0.983 (17/5) 1000 ⟨96,59,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt19Part4]
  decide +kernel

private abbrev stageRow22 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨19.875,20.55938⟩⟩

private theorem stageReceipt22Part0 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 12 = 74777 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=74777) (by rfl) (by decide +kernel)

private theorem stageReceipt22Part1 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 24 = 240250 :=
  section_step (off:=12) (len:=12) (v:=74777) (w:=165473) stageReceipt22Part0 (by decide +kernel)

private theorem stageReceipt22Part2 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 36 = 428512 :=
  section_step (off:=24) (len:=12) (v:=240250) (w:=188262) stageReceipt22Part1 (by decide +kernel)

private theorem stageReceipt22Part3 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 48 = 598250 :=
  section_step (off:=36) (len:=12) (v:=428512) (w:=169738) stageReceipt22Part2 (by decide +kernel)

private theorem stageReceipt22Part4 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 60 = 730702 :=
  section_step (off:=48) (len:=12) (v:=598250) (w:=132452) stageReceipt22Part3 (by decide +kernel)

private theorem stageReceipt22Part5 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 72 = 824583 :=
  section_step (off:=60) (len:=12) (v:=730702) (w:=93881) stageReceipt22Part4 (by decide +kernel)

private theorem stageReceipt22Part6 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 84 = 889891 :=
  section_step (off:=72) (len:=12) (v:=824583) (w:=65308) stageReceipt22Part5 (by decide +kernel)

private theorem stageReceipt22Part7 : prefixAmount (massRow stageRow22 0.983) 0.983 (17/5) 128 87 = 902493 :=
  section_step (off:=84) (len:=3) (v:=889891) (w:=12602) stageReceipt22Part6 (by decide +kernel)

private theorem stageReceipt22 : 0<stageRow22.mass.lo ∧ 0<stageRow22.ratio.lo ∧ ordinaryGood stageRow22 0.983 (17/5) 1000 ⟨128,87,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt22Part7]
  decide +kernel

private abbrev stageRow24 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨20.55938,21.24375⟩⟩

private theorem stageReceipt24Part0 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 12 = 5570 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=5570) (by rfl) (by decide +kernel)

private theorem stageReceipt24Part1 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 24 = 21136 :=
  section_step (off:=12) (len:=12) (v:=5570) (w:=15566) stageReceipt24Part0 (by decide +kernel)

private theorem stageReceipt24Part2 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 36 = 45077 :=
  section_step (off:=24) (len:=12) (v:=21136) (w:=23941) stageReceipt24Part1 (by decide +kernel)

private theorem stageReceipt24Part3 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 48 = 75889 :=
  section_step (off:=36) (len:=12) (v:=45077) (w:=30812) stageReceipt24Part2 (by decide +kernel)

private theorem stageReceipt24Part4 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 60 = 112180 :=
  section_step (off:=48) (len:=12) (v:=75889) (w:=36291) stageReceipt24Part3 (by decide +kernel)

private theorem stageReceipt24Part5 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 72 = 152677 :=
  section_step (off:=60) (len:=12) (v:=112180) (w:=40497) stageReceipt24Part4 (by decide +kernel)

private theorem stageReceipt24Part6 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 84 = 196228 :=
  section_step (off:=72) (len:=12) (v:=152677) (w:=43551) stageReceipt24Part5 (by decide +kernel)

private theorem stageReceipt24Part7 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 96 = 241801 :=
  section_step (off:=84) (len:=12) (v:=196228) (w:=45573) stageReceipt24Part6 (by decide +kernel)

private theorem stageReceipt24Part8 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 108 = 288481 :=
  section_step (off:=96) (len:=12) (v:=241801) (w:=46680) stageReceipt24Part7 (by decide +kernel)

private theorem stageReceipt24Part9 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 120 = 335469 :=
  section_step (off:=108) (len:=12) (v:=288481) (w:=46988) stageReceipt24Part8 (by decide +kernel)

private theorem stageReceipt24Part10 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 132 = 382077 :=
  section_step (off:=120) (len:=12) (v:=335469) (w:=46608) stageReceipt24Part9 (by decide +kernel)

private theorem stageReceipt24Part11 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 144 = 427726 :=
  section_step (off:=132) (len:=12) (v:=382077) (w:=45649) stageReceipt24Part10 (by decide +kernel)

private theorem stageReceipt24Part12 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 156 = 471935 :=
  section_step (off:=144) (len:=12) (v:=427726) (w:=44209) stageReceipt24Part11 (by decide +kernel)

private theorem stageReceipt24Part13 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 168 = 514316 :=
  section_step (off:=156) (len:=12) (v:=471935) (w:=42381) stageReceipt24Part12 (by decide +kernel)

private theorem stageReceipt24Part14 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 180 = 554572 :=
  section_step (off:=168) (len:=12) (v:=514316) (w:=40256) stageReceipt24Part13 (by decide +kernel)

private theorem stageReceipt24Part15 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 192 = 592482 :=
  section_step (off:=180) (len:=12) (v:=554572) (w:=37910) stageReceipt24Part14 (by decide +kernel)

private theorem stageReceipt24Part16 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 204 = 627897 :=
  section_step (off:=192) (len:=12) (v:=592482) (w:=35415) stageReceipt24Part15 (by decide +kernel)

private theorem stageReceipt24Part17 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 216 = 660731 :=
  section_step (off:=204) (len:=12) (v:=627897) (w:=32834) stageReceipt24Part16 (by decide +kernel)

private theorem stageReceipt24Part18 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 228 = 690952 :=
  section_step (off:=216) (len:=12) (v:=660731) (w:=30221) stageReceipt24Part17 (by decide +kernel)

private theorem stageReceipt24Part19 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 240 = 718577 :=
  section_step (off:=228) (len:=12) (v:=690952) (w:=27625) stageReceipt24Part18 (by decide +kernel)

private theorem stageReceipt24Part20 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 252 = 743655 :=
  section_step (off:=240) (len:=12) (v:=718577) (w:=25078) stageReceipt24Part19 (by decide +kernel)

private theorem stageReceipt24Part21 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 264 = 766505 :=
  section_step (off:=252) (len:=12) (v:=743655) (w:=22850) stageReceipt24Part20 (by decide +kernel)

private theorem stageReceipt24Part22 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 276 = 787900 :=
  section_step (off:=264) (len:=12) (v:=766505) (w:=21395) stageReceipt24Part21 (by decide +kernel)

private theorem stageReceipt24Part23 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 288 = 807937 :=
  section_step (off:=276) (len:=12) (v:=787900) (w:=20037) stageReceipt24Part22 (by decide +kernel)

private theorem stageReceipt24Part24 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 300 = 826664 :=
  section_step (off:=288) (len:=12) (v:=807937) (w:=18727) stageReceipt24Part23 (by decide +kernel)

private theorem stageReceipt24Part25 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 312 = 844132 :=
  section_step (off:=300) (len:=12) (v:=826664) (w:=17468) stageReceipt24Part24 (by decide +kernel)

private theorem stageReceipt24Part26 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 324 = 860396 :=
  section_step (off:=312) (len:=12) (v:=844132) (w:=16264) stageReceipt24Part25 (by decide +kernel)

private theorem stageReceipt24Part27 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 336 = 875511 :=
  section_step (off:=324) (len:=12) (v:=860396) (w:=15115) stageReceipt24Part26 (by decide +kernel)

private theorem stageReceipt24Part28 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 348 = 889531 :=
  section_step (off:=336) (len:=12) (v:=875511) (w:=14020) stageReceipt24Part27 (by decide +kernel)

private theorem stageReceipt24Part29 : prefixAmount (massRow stageRow24 0.983) 0.983 (17/5) 512 352 = 893972 :=
  section_step (off:=348) (len:=4) (v:=889531) (w:=4441) stageReceipt24Part28 (by decide +kernel)

private theorem stageReceipt24 : 0<stageRow24.mass.lo ∧ 0<stageRow24.ratio.lo ∧ ordinaryGood stageRow24 0.983 (17/5) 1000 ⟨512,352,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt24Part29]
  decide +kernel

private abbrev stageRow26 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨21.24375,21.92813⟩⟩

private theorem stageReceipt26Part0 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 12 = 37485 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=37485) (by rfl) (by decide +kernel)

private theorem stageReceipt26Part1 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 24 = 128922 :=
  section_step (off:=12) (len:=12) (v:=37485) (w:=91437) stageReceipt26Part0 (by decide +kernel)

private theorem stageReceipt26Part2 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 36 = 247721 :=
  section_step (off:=24) (len:=12) (v:=128922) (w:=118799) stageReceipt26Part1 (by decide +kernel)

private theorem stageReceipt26Part3 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 48 = 373892 :=
  section_step (off:=36) (len:=12) (v:=247721) (w:=126171) stageReceipt26Part2 (by decide +kernel)

private theorem stageReceipt26Part4 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 60 = 493722 :=
  section_step (off:=48) (len:=12) (v:=373892) (w:=119830) stageReceipt26Part3 (by decide +kernel)

private theorem stageReceipt26Part5 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 72 = 598997 :=
  section_step (off:=60) (len:=12) (v:=493722) (w:=105275) stageReceipt26Part4 (by decide +kernel)

private theorem stageReceipt26Part6 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 84 = 685942 :=
  section_step (off:=72) (len:=12) (v:=598997) (w:=86945) stageReceipt26Part5 (by decide +kernel)

private theorem stageReceipt26Part7 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 96 = 754033 :=
  section_step (off:=84) (len:=12) (v:=685942) (w:=68091) stageReceipt26Part6 (by decide +kernel)

private theorem stageReceipt26Part8 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 108 = 807953 :=
  section_step (off:=96) (len:=12) (v:=754033) (w:=53920) stageReceipt26Part7 (by decide +kernel)

private theorem stageReceipt26Part9 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 120 = 852539 :=
  section_step (off:=108) (len:=12) (v:=807953) (w:=44586) stageReceipt26Part8 (by decide +kernel)

private theorem stageReceipt26Part10 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 132 = 888917 :=
  section_step (off:=120) (len:=12) (v:=852539) (w:=36378) stageReceipt26Part9 (by decide +kernel)

private theorem stageReceipt26Part11 : prefixAmount (massRow stageRow26 0.983) 0.983 (17/5) 192 137 = 901924 :=
  section_step (off:=132) (len:=5) (v:=888917) (w:=13007) stageReceipt26Part10 (by decide +kernel)

private theorem stageReceipt26 : 0<stageRow26.mass.lo ∧ 0<stageRow26.ratio.lo ∧ ordinaryGood stageRow26 0.983 (17/5) 1000 ⟨192,137,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt26Part11]
  decide +kernel

private abbrev stageRow27 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨21.92813,22.6125⟩⟩

private theorem stageReceipt27Part0 : prefixAmount (massRow stageRow27 0.983) 0.983 (17/5) 96 12 = 133203 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=133203) (by rfl) (by decide +kernel)

private theorem stageReceipt27Part1 : prefixAmount (massRow stageRow27 0.983) 0.983 (17/5) 96 24 = 382940 :=
  section_step (off:=12) (len:=12) (v:=133203) (w:=249737) stageReceipt27Part0 (by decide +kernel)

private theorem stageReceipt27Part2 : prefixAmount (massRow stageRow27 0.983) 0.983 (17/5) 96 36 = 608477 :=
  section_step (off:=24) (len:=12) (v:=382940) (w:=225537) stageReceipt27Part1 (by decide +kernel)

private theorem stageReceipt27Part3 : prefixAmount (massRow stageRow27 0.983) 0.983 (17/5) 96 48 = 760626 :=
  section_step (off:=36) (len:=12) (v:=608477) (w:=152149) stageReceipt27Part2 (by decide +kernel)

private theorem stageReceipt27Part4 : prefixAmount (massRow stageRow27 0.983) 0.983 (17/5) 96 60 = 854715 :=
  section_step (off:=48) (len:=12) (v:=760626) (w:=94089) stageReceipt27Part3 (by decide +kernel)

private theorem stageReceipt27Part5 : prefixAmount (massRow stageRow27 0.983) 0.983 (17/5) 96 71 = 912117 :=
  section_step (off:=60) (len:=11) (v:=854715) (w:=57402) stageReceipt27Part4 (by decide +kernel)

private theorem stageReceipt27 : 0<stageRow27.mass.lo ∧ 0<stageRow27.ratio.lo ∧ ordinaryGood stageRow27 0.983 (17/5) 1000 ⟨96,71,0.075⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt27Part5]
  decide +kernel

private abbrev stageRow31 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨22.6125,23.98125⟩⟩

private theorem stageReceipt31Part0 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 12 = 23702 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=23702) (by rfl) (by decide +kernel)

private theorem stageReceipt31Part1 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 24 = 84208 :=
  section_step (off:=12) (len:=12) (v:=23702) (w:=60506) stageReceipt31Part0 (by decide +kernel)

private theorem stageReceipt31Part2 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 36 = 167592 :=
  section_step (off:=24) (len:=12) (v:=84208) (w:=83384) stageReceipt31Part1 (by decide +kernel)

private theorem stageReceipt31Part3 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 48 = 262552 :=
  section_step (off:=36) (len:=12) (v:=167592) (w:=94960) stageReceipt31Part2 (by decide +kernel)

private theorem stageReceipt31Part4 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 60 = 360337 :=
  section_step (off:=48) (len:=12) (v:=262552) (w:=97785) stageReceipt31Part3 (by decide +kernel)

private theorem stageReceipt31Part5 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 72 = 454571 :=
  section_step (off:=60) (len:=12) (v:=360337) (w:=94234) stageReceipt31Part4 (by decide +kernel)

private theorem stageReceipt31Part6 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 84 = 540985 :=
  section_step (off:=72) (len:=12) (v:=454571) (w:=86414) stageReceipt31Part5 (by decide +kernel)

private theorem stageReceipt31Part7 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 96 = 617087 :=
  section_step (off:=84) (len:=12) (v:=540985) (w:=76102) stageReceipt31Part6 (by decide +kernel)

private theorem stageReceipt31Part8 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 108 = 681812 :=
  section_step (off:=96) (len:=12) (v:=617087) (w:=64725) stageReceipt31Part7 (by decide +kernel)

private theorem stageReceipt31Part9 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 120 = 735165 :=
  section_step (off:=108) (len:=12) (v:=681812) (w:=53353) stageReceipt31Part8 (by decide +kernel)

private theorem stageReceipt31Part10 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 132 = 778081 :=
  section_step (off:=120) (len:=12) (v:=735165) (w:=42916) stageReceipt31Part9 (by decide +kernel)

private theorem stageReceipt31Part11 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 144 = 814241 :=
  section_step (off:=132) (len:=12) (v:=778081) (w:=36160) stageReceipt31Part10 (by decide +kernel)

private theorem stageReceipt31Part12 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 156 = 845129 :=
  section_step (off:=144) (len:=12) (v:=814241) (w:=30888) stageReceipt31Part11 (by decide +kernel)

private theorem stageReceipt31Part13 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 168 = 871310 :=
  section_step (off:=156) (len:=12) (v:=845129) (w:=26181) stageReceipt31Part12 (by decide +kernel)

private theorem stageReceipt31Part14 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 180 = 893341 :=
  section_step (off:=168) (len:=12) (v:=871310) (w:=22031) stageReceipt31Part13 (by decide +kernel)

private theorem stageReceipt31Part15 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 192 = 911751 :=
  section_step (off:=180) (len:=12) (v:=893341) (w:=18410) stageReceipt31Part14 (by decide +kernel)

private theorem stageReceipt31Part16 : prefixAmount (massRow stageRow31 0.983) 0.983 (17/5) 256 197 = 918543 :=
  section_step (off:=192) (len:=5) (v:=911751) (w:=6792) stageReceipt31Part15 (by decide +kernel)

private theorem stageReceipt31 : 0<stageRow31.mass.lo ∧ 0<stageRow31.ratio.lo ∧ ordinaryGood stageRow31 0.983 (17/5) 1000 ⟨256,197,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt31Part16]
  decide +kernel

private abbrev stageRow32 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨23.98125,25.35⟩⟩

private theorem stageReceipt32Part0 : prefixAmount (massRow stageRow32 0.983) 0.983 (17/5) 64 12 = 277677 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=277677) (by rfl) (by decide +kernel)

private theorem stageReceipt32Part1 : prefixAmount (massRow stageRow32 0.983) 0.983 (17/5) 64 24 = 637293 :=
  section_step (off:=12) (len:=12) (v:=277677) (w:=359616) stageReceipt32Part0 (by decide +kernel)

private theorem stageReceipt32Part2 : prefixAmount (massRow stageRow32 0.983) 0.983 (17/5) 64 36 = 825332 :=
  section_step (off:=24) (len:=12) (v:=637293) (w:=188039) stageReceipt32Part1 (by decide +kernel)

private theorem stageReceipt32Part3 : prefixAmount (massRow stageRow32 0.983) 0.983 (17/5) 64 48 = 911911 :=
  section_step (off:=36) (len:=12) (v:=825332) (w:=86579) stageReceipt32Part2 (by decide +kernel)

private theorem stageReceipt32Part4 : prefixAmount (massRow stageRow32 0.983) 0.983 (17/5) 64 52 = 929364 :=
  section_step (off:=48) (len:=4) (v:=911911) (w:=17453) stageReceipt32Part3 (by decide +kernel)

private theorem stageReceipt32 : 0<stageRow32.mass.lo ∧ 0<stageRow32.ratio.lo ∧ ordinaryGood stageRow32 0.983 (17/5) 1000 ⟨64,52,0.06⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt32Part4]
  decide +kernel

private abbrev stageRow33 : Borcea.InnerRatioGrid.Row := ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨22.6125,25.35⟩⟩

private theorem stageReceipt33Part0 : prefixAmount (massRow stageRow33 0.983) 0.983 (17/5) 96 12 = 130717 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=130717) (by rfl) (by decide +kernel)

private theorem stageReceipt33Part1 : prefixAmount (massRow stageRow33 0.983) 0.983 (17/5) 96 24 = 347801 :=
  section_step (off:=12) (len:=12) (v:=130717) (w:=217084) stageReceipt33Part0 (by decide +kernel)

private theorem stageReceipt33Part2 : prefixAmount (massRow stageRow33 0.983) 0.983 (17/5) 96 36 = 539035 :=
  section_step (off:=24) (len:=12) (v:=347801) (w:=191234) stageReceipt33Part1 (by decide +kernel)

private theorem stageReceipt33Part3 : prefixAmount (massRow stageRow33 0.983) 0.983 (17/5) 96 48 = 680816 :=
  section_step (off:=36) (len:=12) (v:=539035) (w:=141781) stageReceipt33Part2 (by decide +kernel)

private theorem stageReceipt33Part4 : prefixAmount (massRow stageRow33 0.983) 0.983 (17/5) 96 60 = 790773 :=
  section_step (off:=48) (len:=12) (v:=680816) (w:=109957) stageReceipt33Part3 (by decide +kernel)

private theorem stageReceipt33Part5 : prefixAmount (massRow stageRow33 0.983) 0.983 (17/5) 96 69 = 867900 :=
  section_step (off:=60) (len:=9) (v:=790773) (w:=77127) stageReceipt33Part4 (by decide +kernel)

private theorem stageReceipt33 : 0<stageRow33.mass.lo ∧ 0<stageRow33.ratio.lo ∧ ordinaryGood stageRow33 0.983 (17/5) 1000 ⟨96,69,0.05⟩ := by
  unfold ordinaryGood
  simp only [OrdinaryTrial.nodes, OrdinaryTrial.last, OrdinaryTrial.disk]
  rw [stageReceipt33Part5]
  decide +kernel

theorem stage1000Small2 : OrdinaryCovered ⟨⟨0.12,0.13⟩,⟨(1/6),0.9⟩,⟨14.4,25.35⟩⟩ 0.983 (17/5) 1000 :=
  (ordinaryMass _ _ _ 19.875 _ _ _ _
    (ordinaryMass _ _ _ 17.1375 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 15.76875 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨14.4,15.76875⟩⟩ 0.983 (17/5) 1000 ⟨48,21,0.1⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨14.4,15.76875⟩⟩ 0.983 (17/5) 1000 ⟨16,7,0.09⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨14.4,15.76875⟩⟩ 0.983 (17/5) 1000 ⟨16,8,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 16.45313 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨15.76875,16.45313⟩⟩ 0.983 (17/5) 1000 ⟨64,32,0.09⟩ (by decide +kernel))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨16.45313,17.1375⟩⟩ 0.983 (17/5) 1000 ⟨192,102,0.09⟩ stageReceipt5))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨15.76875,17.1375⟩⟩ 0.983 (17/5) 1000 ⟨48,25,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨15.76875,17.1375⟩⟩ 0.983 (17/5) 1000 ⟨16,9,0.075⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨14.4,17.1375⟩⟩ 0.983 (17/5) 1000 ⟨16,10,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryMass _ _ _ 18.50625 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 17.82187 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨17.1375,17.82187⟩⟩ 0.983 (17/5) 1000 ⟨192,107,0.09⟩ stageReceipt9)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.2125,0.258333⟩,⟨17.1375,17.82187⟩⟩ 0.983 (17/5) 1000 ⟨48,27,0.09⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨17.82187,18.50625⟩⟩ 0.983 (17/5) 1000 ⟨512,301,0.09⟩ stageReceipt11)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.2125,0.258333⟩,⟨17.82187,18.50625⟩⟩ 0.983 (17/5) 1000 ⟨48,28,0.09⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨17.1375,18.50625⟩⟩ 0.983 (17/5) 1000 ⟨96,55,0.075⟩ stageReceipt13))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨17.1375,18.50625⟩⟩ 0.983 (17/5) 1000 ⟨24,14,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 19.19063 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨18.50625,19.19063⟩⟩ 0.983 (17/5) 1000 ⟨512,317,0.09⟩ stageReceipt15)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.2125,0.258333⟩,⟨18.50625,19.19063⟩⟩ 0.983 (17/5) 1000 ⟨48,29,0.075⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨19.19063,19.875⟩⟩ 0.983 (17/5) 1000 ⟨256,167,0.09⟩ stageReceipt17)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.2125,0.258333⟩,⟨19.19063,19.875⟩⟩ 0.983 (17/5) 1000 ⟨48,30,0.075⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨18.50625,19.875⟩⟩ 0.983 (17/5) 1000 ⟨96,59,0.075⟩ stageReceipt19))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨18.50625,19.875⟩⟩ 0.983 (17/5) 1000 ⟨24,15,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨17.1375,19.875⟩⟩ 0.983 (17/5) 1000 ⟨16,11,0.06⟩ (by decide +kernel))))
    (ordinaryMass _ _ _ 22.6125 _ _ _ _
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryMass _ _ _ 21.24375 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 20.55938 _ _ _ _
    (ordinaryRatio _ _ _ 0.2125 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.2125⟩,⟨19.875,20.55938⟩⟩ 0.983 (17/5) 1000 ⟨128,87,0.075⟩ stageReceipt22)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.2125,0.258333⟩,⟨19.875,20.55938⟩⟩ 0.983 (17/5) 1000 ⟨48,31,0.075⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨20.55938,21.24375⟩⟩ 0.983 (17/5) 1000 ⟨512,352,0.075⟩ stageReceipt24))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨19.875,21.24375⟩⟩ 0.983 (17/5) 1000 ⟨64,41,0.06⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 21.92813 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨21.24375,21.92813⟩⟩ 0.983 (17/5) 1000 ⟨192,137,0.075⟩ stageReceipt26)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨21.92813,22.6125⟩⟩ 0.983 (17/5) 1000 ⟨96,71,0.075⟩ stageReceipt27))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨21.24375,22.6125⟩⟩ 0.983 (17/5) 1000 ⟨48,32,0.06⟩ (by decide +kernel))))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨19.875,22.6125⟩⟩ 0.983 (17/5) 1000 ⟨64,43,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨19.875,22.6125⟩⟩ 0.983 (17/5) 1000 ⟨16,12,0.05⟩ (by decide +kernel)))
    (ordinaryRatio _ _ _ 0.533333 _ _ _ _
    (ordinaryRatio _ _ _ 0.35 _ _ _ _
    (ordinaryRatio _ _ _ 0.258333 _ _ _ _
    (ordinaryMass _ _ _ 23.98125 _ _ _ _
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨22.6125,23.98125⟩⟩ 0.983 (17/5) 1000 ⟨256,197,0.06⟩ stageReceipt31)
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨(1/6),0.258333⟩,⟨23.98125,25.35⟩⟩ 0.983 (17/5) 1000 ⟨64,52,0.06⟩ stageReceipt32))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.258333,0.35⟩,⟨22.6125,25.35⟩⟩ 0.983 (17/5) 1000 ⟨96,69,0.05⟩ stageReceipt33))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.35,0.533333⟩,⟨22.6125,25.35⟩⟩ 0.983 (17/5) 1000 ⟨32,22,0.05⟩ (by decide +kernel)))
    (ordinarySingle ⟨⟨0.12,0.13⟩,⟨0.533333,0.9⟩,⟨22.6125,25.35⟩⟩ 0.983 (17/5) 1000 ⟨16,12,0.04⟩ (by decide +kernel)))))

end Borcea.InnerSignedAnnulus
