import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l239R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.2725⟩⟩ 0.973).row

private theorem l239P16 : massPrefix l239R 0.973 4.14 128 16 ≤ 135143 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=135143) (by decide +kernel) (by decide +kernel)

private theorem l239P32 : massPrefix l239R 0.973 4.14 128 32 ≤ 267858 :=
  mass_block_step (off:=16) (len:=16) (v:=135143) (w:=132715) l239P16 (by decide +kernel)

private theorem l239P48 : massPrefix l239R 0.973 4.14 128 48 ≤ 364023 :=
  mass_block_step (off:=32) (len:=16) (v:=267858) (w:=96165) l239P32 (by decide +kernel)

private theorem l239P64 : massPrefix l239R 0.973 4.14 128 64 ≤ 438308 :=
  mass_block_step (off:=48) (len:=16) (v:=364023) (w:=74285) l239P48 (by decide +kernel)

private theorem l239P80 : massPrefix l239R 0.973 4.14 128 80 ≤ 526986 :=
  mass_block_step (off:=64) (len:=16) (v:=438308) (w:=88678) l239P64 (by decide +kernel)

private theorem l239P96 : massPrefix l239R 0.973 4.14 128 96 ≤ 697776 :=
  mass_block_step (off:=80) (len:=16) (v:=526986) (w:=170790) l239P80 (by decide +kernel)

private theorem l239P106 : massPrefix l239R 0.973 4.14 128 106 ≤ 844045 :=
  mass_block_step (off:=96) (len:=10) (v:=697776) (w:=146269) l239P96 (by decide +kernel)

private theorem l239 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.973 4.14 0.1559 0.917 4 128 106 844045 (by decide +kernel) (by decide +kernel) l239P106
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.075 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l240R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l240P16 : massPrefix l240R 0.986 3.5 32 16 ≤ 489645 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=489645) (by decide +kernel) (by decide +kernel)

private theorem l240P25 : massPrefix l240R 0.986 3.5 32 25 ≤ 865767 :=
  mass_block_step (off:=16) (len:=9) (v:=489645) (w:=376122) l240P16 (by decide +kernel)

private theorem l240 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1341 0.917 2 32 25 865767 (by decide +kernel) (by decide +kernel) l240P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s161 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l239 l240

private abbrev l241R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l241P16 : massPrefix l241R 0.993 2.84 64 16 ≤ 278975 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=278975) (by decide +kernel) (by decide +kernel)

private theorem l241P32 : massPrefix l241R 0.993 2.84 64 32 ≤ 444776 :=
  mass_block_step (off:=16) (len:=16) (v:=278975) (w:=165801) l241P16 (by decide +kernel)

private theorem l241P48 : massPrefix l241R 0.993 2.84 64 48 ≤ 700862 :=
  mass_block_step (off:=32) (len:=16) (v:=444776) (w:=256086) l241P32 (by decide +kernel)

private theorem l241P50 : massPrefix l241R 0.993 2.84 64 50 ≤ 785364 :=
  mass_block_step (off:=48) (len:=2) (v:=700862) (w:=84502) l241P48 (by decide +kernel)

private theorem l241 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2145 0.917 1 64 50 785364 (by decide +kernel) (by decide +kernel) l241P50
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s162 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 s161 l241

private abbrev l242R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l242P16 : massPrefix l242R 0.983 3.07 32 16 ≤ 321425 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=321425) (by decide +kernel) (by decide +kernel)

private theorem l242P27 : massPrefix l242R 0.983 3.07 32 27 ≤ 692060 :=
  mass_block_step (off:=16) (len:=11) (v:=321425) (w:=370635) l242P16 (by decide +kernel)

private theorem l242 : MassCovered ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.3078 0.917 4 32 27 692060 (by decide +kernel) (by decide +kernel) l242P27
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s163 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 475.5 s162 l242

theorem CoupledTwentyC159 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ := s163




private abbrev l243R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l243P16 : massPrefix l243R 0.973 3.5 128 16 ≤ 110769 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=110769) (by decide +kernel) (by decide +kernel)

private theorem l243P32 : massPrefix l243R 0.973 3.5 128 32 ≤ 206404 :=
  mass_block_step (off:=16) (len:=16) (v:=110769) (w:=95635) l243P16 (by decide +kernel)

private theorem l243P48 : massPrefix l243R 0.973 3.5 128 48 ≤ 275908 :=
  mass_block_step (off:=32) (len:=16) (v:=206404) (w:=69504) l243P32 (by decide +kernel)

private theorem l243P64 : massPrefix l243R 0.973 3.5 128 64 ≤ 341785 :=
  mass_block_step (off:=48) (len:=16) (v:=275908) (w:=65877) l243P48 (by decide +kernel)

private theorem l243P80 : massPrefix l243R 0.973 3.5 128 80 ≤ 448861 :=
  mass_block_step (off:=64) (len:=16) (v:=341785) (w:=107076) l243P64 (by decide +kernel)

private theorem l243P96 : massPrefix l243R 0.973 3.5 128 96 ≤ 593973 :=
  mass_block_step (off:=80) (len:=16) (v:=448861) (w:=145112) l243P80 (by decide +kernel)

private theorem l243P112 : massPrefix l243R 0.973 3.5 128 112 ≤ 777353 :=
  mass_block_step (off:=96) (len:=16) (v:=593973) (w:=183380) l243P96 (by decide +kernel)

private theorem l243P113 : massPrefix l243R 0.973 3.5 128 113 ≤ 791379 :=
  mass_block_step (off:=112) (len:=1) (v:=777353) (w:=14026) l243P112 (by decide +kernel)

private theorem l243 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.2085 0.904 4 128 113 791379 (by decide +kernel) (by decide +kernel) l243P113
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.05 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l244R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.515⟩⟩ 0.983).row

private theorem l244P14 : massPrefix l244R 0.983 3.73 16 14 ≤ 805310 :=
  mass_block_step (off:=0) (len:=14) (v:=0) (w:=805310) (by decide +kernel) (by decide +kernel)

private theorem l244 : MassCovered ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.983 3.73 0.1946 0.904 4 16 14 805310 (by decide +kernel) (by decide +kernel) l244P14
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s164 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .degree 475.5 l243 l244

private abbrev l245R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.3575⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l245P16 : massPrefix l245R 0.993 2.84 32 16 ≤ 370496 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=370496) (by decide +kernel) (by decide +kernel)

private theorem l245P26 : massPrefix l245R 0.993 2.84 32 26 ≤ 787859 :=
  mass_block_step (off:=16) (len:=10) (v:=370496) (w:=417363) l245P16 (by decide +kernel)

private theorem l245 : MassCovered ⟨⟨0.335,0.3575⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.212 0.915 1 32 26 787859 (by decide +kernel) (by decide +kernel) l245P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l246R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.3575,0.38⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l246P16 : massPrefix l246R 0.993 2.84 32 16 ≤ 331080 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=331080) (by decide +kernel) (by decide +kernel)

private theorem l246P26 : massPrefix l246R 0.993 2.84 32 26 ≤ 789116 :=
  mass_block_step (off:=16) (len:=10) (v:=331080) (w:=458036) l246P16 (by decide +kernel)

private theorem l246 : MassCovered ⟨⟨0.3575,0.38⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2108 0.904 1 32 26 789116 (by decide +kernel) (by decide +kernel) l246P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s165 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.3575 l245 l246

private abbrev l247R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l247P13 : massPrefix l247R 0.995 3.07 16 13 ≤ 758476 :=
  mass_block_step (off:=0) (len:=13) (v:=0) (w:=758476) (by decide +kernel) (by decide +kernel)

private theorem l247 : MassCovered ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2414 0.904 1 16 13 758476 (by decide +kernel) (by decide +kernel) l247P13
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s166 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 475.5 s165 l247

private theorem s167 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 s164 s166

theorem CoupledTwentyC160 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,1⟩⟩ := s167




private abbrev l248R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l248P16 : massPrefix l248R 0.987 3.23 128 16 ≤ 137112 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=137112) (by decide +kernel) (by decide +kernel)

private theorem l248P32 : massPrefix l248R 0.987 3.23 128 32 ≤ 209131 :=
  mass_block_step (off:=16) (len:=16) (v:=137112) (w:=72019) l248P16 (by decide +kernel)

private theorem l248P48 : massPrefix l248R 0.987 3.23 128 48 ≤ 238433 :=
  mass_block_step (off:=32) (len:=16) (v:=209131) (w:=29302) l248P32 (by decide +kernel)

private theorem l248P64 : massPrefix l248R 0.987 3.23 128 64 ≤ 253266 :=
  mass_block_step (off:=48) (len:=16) (v:=238433) (w:=14833) l248P48 (by decide +kernel)

private theorem l248P80 : massPrefix l248R 0.987 3.23 128 80 ≤ 269474 :=
  mass_block_step (off:=64) (len:=16) (v:=253266) (w:=16208) l248P64 (by decide +kernel)

private theorem l248P96 : massPrefix l248R 0.987 3.23 128 96 ≤ 313598 :=
  mass_block_step (off:=80) (len:=16) (v:=269474) (w:=44124) l248P80 (by decide +kernel)

private theorem l248P112 : massPrefix l248R 0.987 3.23 128 112 ≤ 671781 :=
  mass_block_step (off:=96) (len:=16) (v:=313598) (w:=358183) l248P96 (by decide +kernel)

private theorem l248P113 : massPrefix l248R 0.987 3.23 128 113 ≤ 714803 :=
  mass_block_step (off:=112) (len:=1) (v:=671781) (w:=43022) l248P112 (by decide +kernel)

private theorem l248 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.35,0.441666⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.2851 0.917 4 128 113 714803 (by decide +kernel) (by decide +kernel) l248P113
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.015 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l249R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.441666,0.533333⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l249P16 : massPrefix l249R 0.987 3.23 64 16 ≤ 165799 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=165799) (by decide +kernel) (by decide +kernel)

private theorem l249P32 : massPrefix l249R 0.987 3.23 64 32 ≤ 195678 :=
  mass_block_step (off:=16) (len:=16) (v:=165799) (w:=29879) l249P16 (by decide +kernel)

private theorem l249P48 : massPrefix l249R 0.987 3.23 64 48 ≤ 338681 :=
  mass_block_step (off:=32) (len:=16) (v:=195678) (w:=143003) l249P32 (by decide +kernel)

private theorem l249P59 : massPrefix l249R 0.987 3.23 64 59 ≤ 683910 :=
  mass_block_step (off:=48) (len:=11) (v:=338681) (w:=345229) l249P48 (by decide +kernel)

private theorem l249 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.441666,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.316 0.904 4 64 59 683910 (by decide +kernel) (by decide +kernel) l249P59
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.012 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s168 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 l248 l249

theorem CoupledTwentyC161 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := s168




private abbrev l250R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0,0.03⟩⟩ 0.738).row

private theorem l250P15 : massPrefix l250R 0.738 6.33 16 15 ≤ 892214 :=
  mass_block_step (off:=0) (len:=15) (v:=0) (w:=892214) (by decide +kernel) (by decide +kernel)

private theorem l250 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.738 6.33 0.1077 0.858 1000 16 15 892214 (by decide +kernel) (by decide +kernel) l250P15
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem CoupledTwentyC163 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0,0.03⟩⟩ := l250


end Borcea.InnerRadial
