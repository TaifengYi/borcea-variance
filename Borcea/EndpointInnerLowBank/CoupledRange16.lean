import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l183R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l183P16 : massPrefix l183R 0.983 3.07 32 16 ≤ 764053 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=764053) (by decide +kernel) (by decide +kernel)

private theorem l183P28 : massPrefix l183R 0.983 3.07 32 28 ≤ 882496 :=
  mass_block_step (off:=16) (len:=12) (v:=764053) (w:=118443) l183P16 (by decide +kernel)

private theorem l183 : MassCovered ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.1174 0.948 4 32 28 882496 (by decide +kernel) (by decide +kernel) l183P28
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l184R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l184P14 : massPrefix l184R 0.983 3.07 16 14 ≤ 917929 :=
  mass_block_step (off:=0) (len:=14) (v:=0) (w:=917929) (by decide +kernel) (by decide +kernel)

private theorem l184 : MassCovered ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.082 0.932 4 16 14 917929 (by decide +kernel) (by decide +kernel) l184P14
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s124 : MassCovered ⟨⟨0.29,0.38⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .radius 0.335 l183 l184

theorem CoupledTwentyC121 : MassCovered ⟨⟨0.29,0.38⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s124




private abbrev l185R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l185P16 : massPrefix l185R 0.987 3.23 32 16 ≤ 703581 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=703581) (by decide +kernel) (by decide +kernel)

private theorem l185P29 : massPrefix l185R 0.987 3.23 32 29 ≤ 784213 :=
  mass_block_step (off:=16) (len:=13) (v:=703581) (w:=80632) l185P16 (by decide +kernel)

private theorem l185 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.2157 0.932 4 32 29 784213 (by decide +kernel) (by decide +kernel) l185P29
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.009 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem CoupledTwentyC122 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := l185




private abbrev l186R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0,0.03⟩⟩ 0.817).row

private theorem l186P16 : massPrefix l186R 0.817 6.33 64 16 ≤ 333234 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=333234) (by decide +kernel) (by decide +kernel)

private theorem l186P32 : massPrefix l186R 0.817 6.33 64 32 ≤ 643825 :=
  mass_block_step (off:=16) (len:=16) (v:=333234) (w:=310591) l186P16 (by decide +kernel)

private theorem l186P48 : massPrefix l186R 0.817 6.33 64 48 ≤ 837179 :=
  mass_block_step (off:=32) (len:=16) (v:=643825) (w:=193354) l186P32 (by decide +kernel)

private theorem l186P59 : massPrefix l186R 0.817 6.33 64 59 ≤ 936880 :=
  mass_block_step (off:=48) (len:=11) (v:=837179) (w:=99701) l186P48 (by decide +kernel)

private theorem l186 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.817 6.33 0.063 0.904 1000 64 59 936880 (by decide +kernel) (by decide +kernel) l186P59
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem CoupledTwentyC124 : MassCovered ⟨⟨0.2,0.38⟩,⟨300,1001⟩,⟨0.35,0.533333⟩,⟨0,0.03⟩⟩ := l186




private abbrev l187R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l187P16 : massPrefix l187R 0.973 4.72 64 16 ≤ 298714 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=298714) (by decide +kernel) (by decide +kernel)

private theorem l187P32 : massPrefix l187R 0.973 4.72 64 32 ≤ 595604 :=
  mass_block_step (off:=16) (len:=16) (v:=298714) (w:=296890) l187P16 (by decide +kernel)

private theorem l187P48 : massPrefix l187R 0.973 4.72 64 48 ≤ 794327 :=
  mass_block_step (off:=32) (len:=16) (v:=595604) (w:=198723) l187P32 (by decide +kernel)

private theorem l187P56 : massPrefix l187R 0.973 4.72 64 56 ≤ 865932 :=
  mass_block_step (off:=48) (len:=8) (v:=794327) (w:=71605) l187P48 (by decide +kernel)

private theorem l187 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.134 0.953 4 64 56 865932 (by decide +kernel) (by decide +kernel) l187P56
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.019 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l188R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l188P16 : massPrefix l188R 0.986 4.14 256 16 ≤ 53423 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=53423) (by decide +kernel) (by decide +kernel)

private theorem l188P32 : massPrefix l188R 0.986 4.14 256 32 ≤ 126205 :=
  mass_block_step (off:=16) (len:=16) (v:=53423) (w:=72782) l188P16 (by decide +kernel)

private theorem l188P48 : massPrefix l188R 0.986 4.14 256 48 ≤ 202475 :=
  mass_block_step (off:=32) (len:=16) (v:=126205) (w:=76270) l188P32 (by decide +kernel)

private theorem l188P64 : massPrefix l188R 0.986 4.14 256 64 ≤ 282578 :=
  mass_block_step (off:=48) (len:=16) (v:=202475) (w:=80103) l188P48 (by decide +kernel)

private theorem l188P80 : massPrefix l188R 0.986 4.14 256 80 ≤ 363143 :=
  mass_block_step (off:=64) (len:=16) (v:=282578) (w:=80565) l188P64 (by decide +kernel)

private theorem l188P96 : massPrefix l188R 0.986 4.14 256 96 ≤ 441881 :=
  mass_block_step (off:=80) (len:=16) (v:=363143) (w:=78738) l188P80 (by decide +kernel)

private theorem l188P112 : massPrefix l188R 0.986 4.14 256 112 ≤ 517303 :=
  mass_block_step (off:=96) (len:=16) (v:=441881) (w:=75422) l188P96 (by decide +kernel)

private theorem l188P128 : massPrefix l188R 0.986 4.14 256 128 ≤ 588265 :=
  mass_block_step (off:=112) (len:=16) (v:=517303) (w:=70962) l188P112 (by decide +kernel)

private theorem l188P144 : massPrefix l188R 0.986 4.14 256 144 ≤ 654038 :=
  mass_block_step (off:=128) (len:=16) (v:=588265) (w:=65773) l188P128 (by decide +kernel)

private theorem l188P160 : massPrefix l188R 0.986 4.14 256 160 ≤ 714353 :=
  mass_block_step (off:=144) (len:=16) (v:=654038) (w:=60315) l188P144 (by decide +kernel)

private theorem l188P176 : massPrefix l188R 0.986 4.14 256 176 ≤ 769429 :=
  mass_block_step (off:=160) (len:=16) (v:=714353) (w:=55076) l188P160 (by decide +kernel)

private theorem l188P192 : massPrefix l188R 0.986 4.14 256 192 ≤ 820025 :=
  mass_block_step (off:=176) (len:=16) (v:=769429) (w:=50596) l188P176 (by decide +kernel)

private theorem l188P208 : massPrefix l188R 0.986 4.14 256 208 ≤ 867636 :=
  mass_block_step (off:=192) (len:=16) (v:=820025) (w:=47611) l188P192 (by decide +kernel)

private theorem l188P214 : massPrefix l188R 0.986 4.14 256 214 ≤ 885250 :=
  mass_block_step (off:=208) (len:=6) (v:=867636) (w:=17614) l188P208 (by decide +kernel)

private theorem l188 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.1147 0.953 2 256 214 885250 (by decide +kernel) (by decide +kernel) l188P214
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.075 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s125 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l187 l188

private abbrev l189R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.2725⟩⟩ 0.973).row

private theorem l189P16 : massPrefix l189R 0.973 4.14 32 16 ≤ 531133 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=531133) (by decide +kernel) (by decide +kernel)

private theorem l189P29 : massPrefix l189R 0.973 4.14 32 29 ≤ 825191 :=
  mass_block_step (off:=16) (len:=13) (v:=531133) (w:=294058) l189P16 (by decide +kernel)

private theorem l189 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.973 4.14 0.1747 0.944 4 32 29 825191 (by decide +kernel) (by decide +kernel) l189P29
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.019 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s126 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 s125 l189

theorem CoupledTwentyC129 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.2725⟩⟩ := s126




private abbrev l190R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l190P16 : massPrefix l190R 0.986 3.5 128 16 ≤ 110734 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=110734) (by decide +kernel) (by decide +kernel)

private theorem l190P32 : massPrefix l190R 0.986 3.5 128 32 ≤ 267217 :=
  mass_block_step (off:=16) (len:=16) (v:=110734) (w:=156483) l190P16 (by decide +kernel)

private theorem l190P48 : massPrefix l190R 0.986 3.5 128 48 ≤ 429627 :=
  mass_block_step (off:=32) (len:=16) (v:=267217) (w:=162410) l190P32 (by decide +kernel)

private theorem l190P64 : massPrefix l190R 0.986 3.5 128 64 ≤ 583404 :=
  mass_block_step (off:=48) (len:=16) (v:=429627) (w:=153777) l190P48 (by decide +kernel)

private theorem l190P80 : massPrefix l190R 0.986 3.5 128 80 ≤ 722044 :=
  mass_block_step (off:=64) (len:=16) (v:=583404) (w:=138640) l190P64 (by decide +kernel)

private theorem l190P96 : massPrefix l190R 0.986 3.5 128 96 ≤ 845440 :=
  mass_block_step (off:=80) (len:=16) (v:=722044) (w:=123396) l190P80 (by decide +kernel)

private theorem l190P99 : massPrefix l190R 0.986 3.5 128 99 ≤ 867484 :=
  mass_block_step (off:=96) (len:=3) (v:=845440) (w:=22044) l190P96 (by decide +kernel)

private theorem l190 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1324 0.967 2 128 99 867484 (by decide +kernel) (by decide +kernel) l190P99
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l191R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l191P16 : massPrefix l191R 0.986 3.5 32 16 ≤ 511278 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=511278) (by decide +kernel) (by decide +kernel)

private theorem l191P25 : massPrefix l191R 0.986 3.5 32 25 ≤ 752426 :=
  mass_block_step (off:=16) (len:=9) (v:=511278) (w:=241148) l191P16 (by decide +kernel)

private theorem l191 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.2475 0.961 2 32 25 752426 (by decide +kernel) (by decide +kernel) l191P25
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s127 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 l190 l191

private abbrev l192R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l192P16 : massPrefix l192R 0.991 3.73 64 16 ≤ 285300 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=285300) (by decide +kernel) (by decide +kernel)

private theorem l192P32 : massPrefix l192R 0.991 3.73 64 32 ≤ 583687 :=
  mass_block_step (off:=16) (len:=16) (v:=285300) (w:=298387) l192P16 (by decide +kernel)

private theorem l192P48 : massPrefix l192R 0.991 3.73 64 48 ≤ 831005 :=
  mass_block_step (off:=32) (len:=16) (v:=583687) (w:=247318) l192P32 (by decide +kernel)

private theorem l192P52 : massPrefix l192R 0.991 3.73 64 52 ≤ 884846 :=
  mass_block_step (off:=48) (len:=4) (v:=831005) (w:=53841) l192P48 (by decide +kernel)

private theorem l192 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.1151 0.961 2 64 52 884846 (by decide +kernel) (by decide +kernel) l192P52
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.075 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s128 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 475.5 s127 l192

theorem CoupledTwentyC131 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ := s128


end Borcea.InnerRadial
