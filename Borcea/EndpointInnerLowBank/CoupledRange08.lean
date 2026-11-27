import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l92R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l92P16 : massPrefix l92R 0.994 2.91 128 16 ≤ 123821 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=123821) (by decide +kernel) (by decide +kernel)

private theorem l92P32 : massPrefix l92R 0.994 2.91 128 32 ≤ 358280 :=
  mass_block_step (off:=16) (len:=16) (v:=123821) (w:=234459) l92P16 (by decide +kernel)

private theorem l92P48 : massPrefix l92R 0.994 2.91 128 48 ≤ 584739 :=
  mass_block_step (off:=32) (len:=16) (v:=358280) (w:=226459) l92P32 (by decide +kernel)

private theorem l92P64 : massPrefix l92R 0.994 2.91 128 64 ≤ 765280 :=
  mass_block_step (off:=48) (len:=16) (v:=584739) (w:=180541) l92P48 (by decide +kernel)

private theorem l92P80 : massPrefix l92R 0.994 2.91 128 80 ≤ 892325 :=
  mass_block_step (off:=64) (len:=16) (v:=765280) (w:=127045) l92P64 (by decide +kernel)

private theorem l92P83 : massPrefix l92R 0.994 2.91 128 83 ≤ 911098 :=
  mass_block_step (off:=80) (len:=3) (v:=892325) (w:=18773) l92P80 (by decide +kernel)

private theorem l92 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.0888 0.985 1 128 83 911098 (by decide +kernel) (by decide +kernel) l92P83
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l93R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l93P16 : massPrefix l93R 0.994 2.91 64 16 ≤ 333155 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=333155) (by decide +kernel) (by decide +kernel)

private theorem l93P32 : massPrefix l93R 0.994 2.91 64 32 ≤ 720210 :=
  mass_block_step (off:=16) (len:=16) (v:=333155) (w:=387055) l93P16 (by decide +kernel)

private theorem l93P42 : massPrefix l93R 0.994 2.91 64 42 ≤ 885662 :=
  mass_block_step (off:=32) (len:=10) (v:=720210) (w:=165452) l93P32 (by decide +kernel)

private theorem l93 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1142 0.982 1 64 42 885662 (by decide +kernel) (by decide +kernel) l93P42
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s62 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l92 l93

private abbrev l94R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l94P16 : massPrefix l94R 0.994 2.91 128 16 ≤ 132396 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=132396) (by decide +kernel) (by decide +kernel)

private theorem l94P32 : massPrefix l94R 0.994 2.91 128 32 ≤ 372701 :=
  mass_block_step (off:=16) (len:=16) (v:=132396) (w:=240305) l94P16 (by decide +kernel)

private theorem l94P48 : massPrefix l94R 0.994 2.91 128 48 ≤ 597304 :=
  mass_block_step (off:=32) (len:=16) (v:=372701) (w:=224603) l94P32 (by decide +kernel)

private theorem l94P64 : massPrefix l94R 0.994 2.91 128 64 ≤ 767224 :=
  mass_block_step (off:=48) (len:=16) (v:=597304) (w:=169920) l94P48 (by decide +kernel)

private theorem l94P80 : massPrefix l94R 0.994 2.91 128 80 ≤ 887004 :=
  mass_block_step (off:=64) (len:=16) (v:=767224) (w:=119780) l94P64 (by decide +kernel)

private theorem l94P86 : massPrefix l94R 0.994 2.91 128 86 ≤ 923268 :=
  mass_block_step (off:=80) (len:=6) (v:=887004) (w:=36264) l94P80 (by decide +kernel)

private theorem l94 : MassCovered ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.0766 0.98 1 128 86 923268 (by decide +kernel) (by decide +kernel) l94P86
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s63 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.23375 s62 l94

theorem CoupledTwentyC068 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s63




private abbrev l95R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l95P16 : massPrefix l95R 0.994 2.97 128 16 ≤ 151395 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=151395) (by decide +kernel) (by decide +kernel)

private theorem l95P32 : massPrefix l95R 0.994 2.97 128 32 ≤ 398955 :=
  mass_block_step (off:=16) (len:=16) (v:=151395) (w:=247560) l95P16 (by decide +kernel)

private theorem l95P48 : massPrefix l95R 0.994 2.97 128 48 ≤ 622411 :=
  mass_block_step (off:=32) (len:=16) (v:=398955) (w:=223456) l95P32 (by decide +kernel)

private theorem l95P64 : massPrefix l95R 0.994 2.97 128 64 ≤ 789126 :=
  mass_block_step (off:=48) (len:=16) (v:=622411) (w:=166715) l95P48 (by decide +kernel)

private theorem l95P80 : massPrefix l95R 0.994 2.97 128 80 ≤ 898130 :=
  mass_block_step (off:=64) (len:=16) (v:=789126) (w:=109004) l95P64 (by decide +kernel)

private theorem l95P92 : massPrefix l95R 0.994 2.97 128 92 ≤ 951522 :=
  mass_block_step (off:=80) (len:=12) (v:=898130) (w:=53392) l95P80 (by decide +kernel)

private theorem l95 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.0484 0.983 1 128 92 951522 (by decide +kernel) (by decide +kernel) l95P92
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l96R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l96P16 : massPrefix l96R 0.994 2.97 64 16 ≤ 365435 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=365435) (by decide +kernel) (by decide +kernel)

private theorem l96P32 : massPrefix l96R 0.994 2.97 64 32 ≤ 734157 :=
  mass_block_step (off:=16) (len:=16) (v:=365435) (w:=368722) l96P16 (by decide +kernel)

private theorem l96P46 : massPrefix l96R 0.994 2.97 64 46 ≤ 919029 :=
  mass_block_step (off:=32) (len:=14) (v:=734157) (w:=184872) l96P32 (by decide +kernel)

private theorem l96 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.0809 0.98 1 64 46 919029 (by decide +kernel) (by decide +kernel) l96P46
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s64 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l95 l96

theorem CoupledTwentyC069 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s64




private abbrev l97R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l97P16 : massPrefix l97R 0.993 2.84 128 16 ≤ 88770 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=88770) (by decide +kernel) (by decide +kernel)

private theorem l97P32 : massPrefix l97R 0.993 2.84 128 32 ≤ 266053 :=
  mass_block_step (off:=16) (len:=16) (v:=88770) (w:=177283) l97P16 (by decide +kernel)

private theorem l97P48 : massPrefix l97R 0.993 2.84 128 48 ≤ 460642 :=
  mass_block_step (off:=32) (len:=16) (v:=266053) (w:=194589) l97P32 (by decide +kernel)

private theorem l97P64 : massPrefix l97R 0.993 2.84 128 64 ≤ 653803 :=
  mass_block_step (off:=48) (len:=16) (v:=460642) (w:=193161) l97P48 (by decide +kernel)

private theorem l97P69 : massPrefix l97R 0.993 2.84 128 69 ≤ 712932 :=
  mass_block_step (off:=64) (len:=5) (v:=653803) (w:=59129) l97P64 (by decide +kernel)

private theorem l97 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.287 0.981 1 128 69 712932 (by decide +kernel) (by decide +kernel) l97P69
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l98R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.258333,0.35⟩,⟨0.515,0.7575⟩⟩ 0.993).row

private theorem l98P16 : massPrefix l98R 0.993 3.12 32 16 ≤ 682276 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=682276) (by decide +kernel) (by decide +kernel)

private theorem l98P17 : massPrefix l98R 0.993 3.12 32 17 ≤ 728454 :=
  mass_block_step (off:=16) (len:=1) (v:=682276) (w:=46178) l98P16 (by decide +kernel)

private theorem l98 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.258333,0.35⟩,⟨0.515,0.7575⟩⟩ :=
  MassCovered.row _ 0.993 3.12 0.2714 0.978 1 32 17 728454 (by decide +kernel) (by decide +kernel) l98P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l99R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.258333,0.35⟩,⟨0.7575,1⟩⟩ 0.993).row

private theorem l99P16 : massPrefix l99R 0.993 2.84 256 16 ≤ 26511 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=26511) (by decide +kernel) (by decide +kernel)

private theorem l99P32 : massPrefix l99R 0.993 2.84 256 32 ≤ 90467 :=
  mass_block_step (off:=16) (len:=16) (v:=26511) (w:=63956) l99P16 (by decide +kernel)

private theorem l99P48 : massPrefix l99R 0.993 2.84 256 48 ≤ 174867 :=
  mass_block_step (off:=32) (len:=16) (v:=90467) (w:=84400) l99P32 (by decide +kernel)

private theorem l99P64 : massPrefix l99R 0.993 2.84 256 64 ≤ 268697 :=
  mass_block_step (off:=48) (len:=16) (v:=174867) (w:=93830) l99P48 (by decide +kernel)

private theorem l99P80 : massPrefix l99R 0.993 2.84 256 80 ≤ 365258 :=
  mass_block_step (off:=64) (len:=16) (v:=268697) (w:=96561) l99P64 (by decide +kernel)

private theorem l99P96 : massPrefix l99R 0.993 2.84 256 96 ≤ 462478 :=
  mass_block_step (off:=80) (len:=16) (v:=365258) (w:=97220) l99P80 (by decide +kernel)

private theorem l99P112 : massPrefix l99R 0.993 2.84 256 112 ≤ 558000 :=
  mass_block_step (off:=96) (len:=16) (v:=462478) (w:=95522) l99P96 (by decide +kernel)

private theorem l99P128 : massPrefix l99R 0.993 2.84 256 128 ≤ 649705 :=
  mass_block_step (off:=112) (len:=16) (v:=558000) (w:=91705) l99P112 (by decide +kernel)

private theorem l99P144 : massPrefix l99R 0.993 2.84 256 144 ≤ 740081 :=
  mass_block_step (off:=128) (len:=16) (v:=649705) (w:=90376) l99P128 (by decide +kernel)

private theorem l99P156 : massPrefix l99R 0.993 2.84 256 156 ≤ 809144 :=
  mass_block_step (off:=144) (len:=12) (v:=740081) (w:=69063) l99P144 (by decide +kernel)

private theorem l99 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.258333,0.35⟩,⟨0.7575,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1908 0.978 1 256 156 809144 (by decide +kernel) (by decide +kernel) l99P156
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s65 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .det 0.7575 l98 l99

private abbrev l100R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨322,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l100P16 : massPrefix l100R 0.993 2.88 128 16 ≤ 95424 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=95424) (by decide +kernel) (by decide +kernel)

private theorem l100P32 : massPrefix l100R 0.993 2.88 128 32 ≤ 277978 :=
  mass_block_step (off:=16) (len:=16) (v:=95424) (w:=182554) l100P16 (by decide +kernel)

private theorem l100P48 : massPrefix l100R 0.993 2.88 128 48 ≤ 472183 :=
  mass_block_step (off:=32) (len:=16) (v:=277978) (w:=194205) l100P32 (by decide +kernel)

private theorem l100P64 : massPrefix l100R 0.993 2.88 128 64 ≤ 655175 :=
  mass_block_step (off:=48) (len:=16) (v:=472183) (w:=182992) l100P48 (by decide +kernel)

private theorem l100P80 : massPrefix l100R 0.993 2.88 128 80 ≤ 829515 :=
  mass_block_step (off:=64) (len:=16) (v:=655175) (w:=174340) l100P64 (by decide +kernel)

private theorem l100 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨322,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.1704 0.978 1 128 80 829515 (by decide +kernel) (by decide +kernel) l100P80
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s66 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 322 s65 l100

private theorem s67 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.21125 l97 s66

theorem CoupledTwentyC073 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := s67




private abbrev l101R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨344,366⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l101P16 : massPrefix l101R 0.994 2.91 128 16 ≤ 92699 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=92699) (by decide +kernel) (by decide +kernel)

private theorem l101P32 : massPrefix l101R 0.994 2.91 128 32 ≤ 273045 :=
  mass_block_step (off:=16) (len:=16) (v:=92699) (w:=180346) l101P16 (by decide +kernel)

private theorem l101P48 : massPrefix l101R 0.994 2.91 128 48 ≤ 466950 :=
  mass_block_step (off:=32) (len:=16) (v:=273045) (w:=193905) l101P32 (by decide +kernel)

private theorem l101P64 : massPrefix l101R 0.994 2.91 128 64 ≤ 651903 :=
  mass_block_step (off:=48) (len:=16) (v:=466950) (w:=184953) l101P48 (by decide +kernel)

private theorem l101P78 : massPrefix l101R 0.994 2.91 128 78 ≤ 807060 :=
  mass_block_step (off:=64) (len:=14) (v:=651903) (w:=155157) l101P64 (by decide +kernel)

private theorem l101 : MassCovered ⟨⟨0.2,0.21125⟩,⟨344,366⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1928 0.981 1 128 78 807060 (by decide +kernel) (by decide +kernel) l101P78
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l102R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨366,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l102P16 : massPrefix l102R 0.994 2.94 64 16 ≤ 284043 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=284043) (by decide +kernel) (by decide +kernel)

private theorem l102P32 : massPrefix l102R 0.994 2.94 64 32 ≤ 661991 :=
  mass_block_step (off:=16) (len:=16) (v:=284043) (w:=377948) l102P16 (by decide +kernel)

private theorem l102P40 : massPrefix l102R 0.994 2.94 64 40 ≤ 832768 :=
  mass_block_step (off:=32) (len:=8) (v:=661991) (w:=170777) l102P32 (by decide +kernel)

private theorem l102 : MassCovered ⟨⟨0.2,0.21125⟩,⟨366,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.94 0.1671 0.981 1 64 40 832768 (by decide +kernel) (by decide +kernel) l102P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s68 : MassCovered ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 366 l101 l102

private abbrev l103R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l103P16 : massPrefix l103R 0.994 2.91 256 16 ≤ 30944 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=30944) (by decide +kernel) (by decide +kernel)

private theorem l103P32 : massPrefix l103R 0.994 2.91 256 32 ≤ 102320 :=
  mass_block_step (off:=16) (len:=16) (v:=30944) (w:=71376) l103P16 (by decide +kernel)

private theorem l103P48 : massPrefix l103R 0.994 2.91 256 48 ≤ 192063 :=
  mass_block_step (off:=32) (len:=16) (v:=102320) (w:=89743) l103P32 (by decide +kernel)

private theorem l103P64 : massPrefix l103R 0.994 2.91 256 64 ≤ 287355 :=
  mass_block_step (off:=48) (len:=16) (v:=192063) (w:=95292) l103P48 (by decide +kernel)

private theorem l103P80 : massPrefix l103R 0.994 2.91 256 80 ≤ 383734 :=
  mass_block_step (off:=64) (len:=16) (v:=287355) (w:=96379) l103P64 (by decide +kernel)

private theorem l103P96 : massPrefix l103R 0.994 2.91 256 96 ≤ 478763 :=
  mass_block_step (off:=80) (len:=16) (v:=383734) (w:=95029) l103P80 (by decide +kernel)

private theorem l103P112 : massPrefix l103R 0.994 2.91 256 112 ≤ 569558 :=
  mass_block_step (off:=96) (len:=16) (v:=478763) (w:=90795) l103P96 (by decide +kernel)

private theorem l103P128 : massPrefix l103R 0.994 2.91 256 128 ≤ 654323 :=
  mass_block_step (off:=112) (len:=16) (v:=569558) (w:=84765) l103P112 (by decide +kernel)

private theorem l103P144 : massPrefix l103R 0.994 2.91 256 144 ≤ 736072 :=
  mass_block_step (off:=128) (len:=16) (v:=654323) (w:=81749) l103P128 (by decide +kernel)

private theorem l103P160 : massPrefix l103R 0.994 2.91 256 160 ≤ 818459 :=
  mass_block_step (off:=144) (len:=16) (v:=736072) (w:=82387) l103P144 (by decide +kernel)

private theorem l103P164 : massPrefix l103R 0.994 2.91 256 164 ≤ 839241 :=
  mass_block_step (off:=160) (len:=4) (v:=818459) (w:=20782) l103P160 (by decide +kernel)

private theorem l103 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1607 0.978 1 256 164 839241 (by decide +kernel) (by decide +kernel) l103P164
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s69 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.21125 s68 l103

theorem CoupledTwentyC074 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := s69


end Borcea.InnerRadial
