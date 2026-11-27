import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l193R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l193P16 : massPrefix l193R 0.986 3.5 128 16 ≤ 117071 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=117071) (by decide +kernel) (by decide +kernel)

private theorem l193P32 : massPrefix l193R 0.986 3.5 128 32 ≤ 273710 :=
  mass_block_step (off:=16) (len:=16) (v:=117071) (w:=156639) l193P16 (by decide +kernel)

private theorem l193P48 : massPrefix l193R 0.986 3.5 128 48 ≤ 432996 :=
  mass_block_step (off:=32) (len:=16) (v:=273710) (w:=159286) l193P32 (by decide +kernel)

private theorem l193P64 : massPrefix l193R 0.986 3.5 128 64 ≤ 586467 :=
  mass_block_step (off:=48) (len:=16) (v:=432996) (w:=153471) l193P48 (by decide +kernel)

private theorem l193P80 : massPrefix l193R 0.986 3.5 128 80 ≤ 732536 :=
  mass_block_step (off:=64) (len:=16) (v:=586467) (w:=146069) l193P64 (by decide +kernel)

private theorem l193P96 : massPrefix l193R 0.986 3.5 128 96 ≤ 865638 :=
  mass_block_step (off:=80) (len:=16) (v:=732536) (w:=133102) l193P80 (by decide +kernel)

private theorem l193P97 : massPrefix l193R 0.986 3.5 128 97 ≤ 873674 :=
  mass_block_step (off:=96) (len:=1) (v:=865638) (w:=8036) l193P96 (by decide +kernel)

private theorem l193 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1262 0.96 2 128 97 873674 (by decide +kernel) (by decide +kernel) l193P97
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l194R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l194P16 : massPrefix l194R 0.986 3.5 64 16 ≤ 286027 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=286027) (by decide +kernel) (by decide +kernel)

private theorem l194P32 : massPrefix l194R 0.986 3.5 64 32 ≤ 566859 :=
  mass_block_step (off:=16) (len:=16) (v:=286027) (w:=280832) l194P16 (by decide +kernel)

private theorem l194P48 : massPrefix l194R 0.986 3.5 64 48 ≤ 863470 :=
  mass_block_step (off:=32) (len:=16) (v:=566859) (w:=296611) l194P32 (by decide +kernel)

private theorem l194P49 : massPrefix l194R 0.986 3.5 64 49 ≤ 882160 :=
  mass_block_step (off:=48) (len:=1) (v:=863470) (w:=18690) l194P48 (by decide +kernel)

private theorem l194 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1177 0.953 2 64 49 882160 (by decide +kernel) (by decide +kernel) l194P49
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s129 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.2675 l193 l194

private abbrev l195R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l195P16 : massPrefix l195R 0.986 3.5 32 16 ≤ 525655 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=525655) (by decide +kernel) (by decide +kernel)

private theorem l195P26 : massPrefix l195R 0.986 3.5 32 26 ≤ 818817 :=
  mass_block_step (off:=16) (len:=10) (v:=525655) (w:=293162) l195P16 (by decide +kernel)

private theorem l195 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1811 0.944 2 32 26 818817 (by decide +kernel) (by decide +kernel) l195P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s130 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 s129 l195

private abbrev l196R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l196P16 : massPrefix l196R 0.991 3.73 32 16 ≤ 513287 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=513287) (by decide +kernel) (by decide +kernel)

private theorem l196P26 : massPrefix l196R 0.991 3.73 32 26 ≤ 849249 :=
  mass_block_step (off:=16) (len:=10) (v:=513287) (w:=335962) l196P16 (by decide +kernel)

private theorem l196 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.1507 0.944 2 32 26 849249 (by decide +kernel) (by decide +kernel) l196P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s131 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 475.5 s130 l196

theorem CoupledTwentyC132 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ := s131




private abbrev l197R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l197P16 : massPrefix l197R 0.993 2.84 64 16 ≤ 244876 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=244876) (by decide +kernel) (by decide +kernel)

private theorem l197P32 : massPrefix l197R 0.993 2.84 64 32 ≤ 589022 :=
  mass_block_step (off:=16) (len:=16) (v:=244876) (w:=344146) l197P16 (by decide +kernel)

private theorem l197P39 : massPrefix l197R 0.993 2.84 64 39 ≤ 735534 :=
  mass_block_step (off:=32) (len:=7) (v:=589022) (w:=146512) l197P32 (by decide +kernel)

private theorem l197 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2644 0.973 1 64 39 735534 (by decide +kernel) (by decide +kernel) l197P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l198R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l198P16 : massPrefix l198R 0.994 2.91 128 16 ≤ 92780 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=92780) (by decide +kernel) (by decide +kernel)

private theorem l198P32 : massPrefix l198R 0.994 2.91 128 32 ≤ 247664 :=
  mass_block_step (off:=16) (len:=16) (v:=92780) (w:=154884) l198P16 (by decide +kernel)

private theorem l198P48 : massPrefix l198R 0.994 2.91 128 48 ≤ 414850 :=
  mass_block_step (off:=32) (len:=16) (v:=247664) (w:=167186) l198P32 (by decide +kernel)

private theorem l198P64 : massPrefix l198R 0.994 2.91 128 64 ≤ 580574 :=
  mass_block_step (off:=48) (len:=16) (v:=414850) (w:=165724) l198P48 (by decide +kernel)

private theorem l198P80 : massPrefix l198R 0.994 2.91 128 80 ≤ 739077 :=
  mass_block_step (off:=64) (len:=16) (v:=580574) (w:=158503) l198P64 (by decide +kernel)

private theorem l198P82 : massPrefix l198R 0.994 2.91 128 82 ≤ 758329 :=
  mass_block_step (off:=80) (len:=2) (v:=739077) (w:=19252) l198P80 (by decide +kernel)

private theorem l198 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.2416 0.973 1 128 82 758329 (by decide +kernel) (by decide +kernel) l198P82
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s132 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 344 l197 l198

theorem CoupledTwentyC138 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := s132




private abbrev l199R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l199P16 : massPrefix l199R 0.993 2.84 256 16 ≤ 28630 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=28630) (by decide +kernel) (by decide +kernel)

private theorem l199P32 : massPrefix l199R 0.993 2.84 256 32 ≤ 90673 :=
  mass_block_step (off:=16) (len:=16) (v:=28630) (w:=62043) l199P16 (by decide +kernel)

private theorem l199P48 : massPrefix l199R 0.993 2.84 256 48 ≤ 165265 :=
  mass_block_step (off:=32) (len:=16) (v:=90673) (w:=74592) l199P32 (by decide +kernel)

private theorem l199P64 : massPrefix l199R 0.993 2.84 256 64 ≤ 244399 :=
  mass_block_step (off:=48) (len:=16) (v:=165265) (w:=79134) l199P48 (by decide +kernel)

private theorem l199P80 : massPrefix l199R 0.993 2.84 256 80 ≤ 326733 :=
  mass_block_step (off:=64) (len:=16) (v:=244399) (w:=82334) l199P64 (by decide +kernel)

private theorem l199P96 : massPrefix l199R 0.993 2.84 256 96 ≤ 410467 :=
  mass_block_step (off:=80) (len:=16) (v:=326733) (w:=83734) l199P80 (by decide +kernel)

private theorem l199P112 : massPrefix l199R 0.993 2.84 256 112 ≤ 494724 :=
  mass_block_step (off:=96) (len:=16) (v:=410467) (w:=84257) l199P96 (by decide +kernel)

private theorem l199P128 : massPrefix l199R 0.993 2.84 256 128 ≤ 578506 :=
  mass_block_step (off:=112) (len:=16) (v:=494724) (w:=83782) l199P112 (by decide +kernel)

private theorem l199P144 : massPrefix l199R 0.993 2.84 256 144 ≤ 660972 :=
  mass_block_step (off:=128) (len:=16) (v:=578506) (w:=82466) l199P128 (by decide +kernel)

private theorem l199P160 : massPrefix l199R 0.993 2.84 256 160 ≤ 741898 :=
  mass_block_step (off:=144) (len:=16) (v:=660972) (w:=80926) l199P144 (by decide +kernel)

private theorem l199P174 : massPrefix l199R 0.993 2.84 256 174 ≤ 811688 :=
  mass_block_step (off:=160) (len:=14) (v:=741898) (w:=69790) l199P160 (by decide +kernel)

private theorem l199 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1882 0.97 1 256 174 811688 (by decide +kernel) (by decide +kernel) l199P174
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l200R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l200P16 : massPrefix l200R 0.993 2.84 256 16 ≤ 30718 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=30718) (by decide +kernel) (by decide +kernel)

private theorem l200P32 : massPrefix l200R 0.993 2.84 256 32 ≤ 95218 :=
  mass_block_step (off:=16) (len:=16) (v:=30718) (w:=64500) l200P16 (by decide +kernel)

private theorem l200P48 : massPrefix l200R 0.993 2.84 256 48 ≤ 170497 :=
  mass_block_step (off:=32) (len:=16) (v:=95218) (w:=75279) l200P32 (by decide +kernel)

private theorem l200P64 : massPrefix l200R 0.993 2.84 256 64 ≤ 249679 :=
  mass_block_step (off:=48) (len:=16) (v:=170497) (w:=79182) l200P48 (by decide +kernel)

private theorem l200P80 : massPrefix l200R 0.993 2.84 256 80 ≤ 330682 :=
  mass_block_step (off:=64) (len:=16) (v:=249679) (w:=81003) l200P64 (by decide +kernel)

private theorem l200P96 : massPrefix l200R 0.993 2.84 256 96 ≤ 411624 :=
  mass_block_step (off:=80) (len:=16) (v:=330682) (w:=80942) l200P80 (by decide +kernel)

private theorem l200P112 : massPrefix l200R 0.993 2.84 256 112 ≤ 491861 :=
  mass_block_step (off:=96) (len:=16) (v:=411624) (w:=80237) l200P96 (by decide +kernel)

private theorem l200P128 : massPrefix l200R 0.993 2.84 256 128 ≤ 571460 :=
  mass_block_step (off:=112) (len:=16) (v:=491861) (w:=79599) l200P112 (by decide +kernel)

private theorem l200P144 : massPrefix l200R 0.993 2.84 256 144 ≤ 654277 :=
  mass_block_step (off:=128) (len:=16) (v:=571460) (w:=82817) l200P128 (by decide +kernel)

private theorem l200P160 : massPrefix l200R 0.993 2.84 256 160 ≤ 737401 :=
  mass_block_step (off:=144) (len:=16) (v:=654277) (w:=83124) l200P144 (by decide +kernel)

private theorem l200P176 : massPrefix l200R 0.993 2.84 256 176 ≤ 819650 :=
  mass_block_step (off:=160) (len:=16) (v:=737401) (w:=82249) l200P160 (by decide +kernel)

private theorem l200 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1803 0.967 1 256 176 819650 (by decide +kernel) (by decide +kernel) l200P176
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s133 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.23375 l199 l200

private abbrev l201R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l201P16 : massPrefix l201R 0.994 2.91 64 16 ≤ 258838 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=258838) (by decide +kernel) (by decide +kernel)

private theorem l201P32 : massPrefix l201R 0.994 2.91 64 32 ≤ 576674 :=
  mass_block_step (off:=16) (len:=16) (v:=258838) (w:=317836) l201P16 (by decide +kernel)

private theorem l201P44 : massPrefix l201R 0.994 2.91 64 44 ≤ 820997 :=
  mass_block_step (off:=32) (len:=12) (v:=576674) (w:=244323) l201P32 (by decide +kernel)

private theorem l201 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1789 0.97 1 64 44 820997 (by decide +kernel) (by decide +kernel) l201P44
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l202R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l202P16 : massPrefix l202R 0.994 2.91 32 16 ≤ 585660 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=585660) (by decide +kernel) (by decide +kernel)

private theorem l202P22 : massPrefix l202R 0.994 2.91 32 22 ≤ 834718 :=
  mass_block_step (off:=16) (len:=6) (v:=585660) (w:=249058) l202P16 (by decide +kernel)

private theorem l202 : MassCovered ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1652 0.967 1 32 22 834718 (by decide +kernel) (by decide +kernel) l202P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s134 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.23375 l201 l202

private theorem s135 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 344 s133 s134

theorem CoupledTwentyC139 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := s135




private abbrev l203R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l203P16 : massPrefix l203R 0.993 2.84 64 16 ≤ 225443 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=225443) (by decide +kernel) (by decide +kernel)

private theorem l203P32 : massPrefix l203R 0.993 2.84 64 32 ≤ 497965 :=
  mass_block_step (off:=16) (len:=16) (v:=225443) (w:=272522) l203P16 (by decide +kernel)

private theorem l203P48 : massPrefix l203R 0.993 2.84 64 48 ≤ 756973 :=
  mass_block_step (off:=32) (len:=16) (v:=497965) (w:=259008) l203P32 (by decide +kernel)

private theorem l203 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2429 0.961 1 64 48 756973 (by decide +kernel) (by decide +kernel) l203P48
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem CoupledTwentyC140 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ := l203


end Borcea.InnerRadial
