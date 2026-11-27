import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l204R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,432⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l204P16 : massPrefix l204R 0.994 2.97 128 16 ≤ 98043 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=98043) (by decide +kernel) (by decide +kernel)

private theorem l204P32 : massPrefix l204R 0.994 2.97 128 32 ≤ 253421 :=
  mass_block_step (off:=16) (len:=16) (v:=98043) (w:=155378) l204P16 (by decide +kernel)

private theorem l204P48 : massPrefix l204R 0.994 2.97 128 48 ≤ 417559 :=
  mass_block_step (off:=32) (len:=16) (v:=253421) (w:=164138) l204P32 (by decide +kernel)

private theorem l204P64 : massPrefix l204R 0.994 2.97 128 64 ≤ 580298 :=
  mass_block_step (off:=48) (len:=16) (v:=417559) (w:=162739) l204P48 (by decide +kernel)

private theorem l204P80 : massPrefix l204R 0.994 2.97 128 80 ≤ 735674 :=
  mass_block_step (off:=64) (len:=16) (v:=580298) (w:=155376) l204P64 (by decide +kernel)

private theorem l204P90 : massPrefix l204R 0.994 2.97 128 90 ≤ 828594 :=
  mass_block_step (off:=80) (len:=10) (v:=735674) (w:=92920) l204P80 (by decide +kernel)

private theorem l204 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,432⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1713 0.973 1 128 90 828594 (by decide +kernel) (by decide +kernel) l204P90
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l205R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨432,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l205P16 : massPrefix l205R 0.995 3.02 64 16 ≤ 263910 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=263910) (by decide +kernel) (by decide +kernel)

private theorem l205P32 : massPrefix l205R 0.995 3.02 64 32 ≤ 576182 :=
  mass_block_step (off:=16) (len:=16) (v:=263910) (w:=312272) l205P16 (by decide +kernel)

private theorem l205P45 : massPrefix l205R 0.995 3.02 64 45 ≤ 824842 :=
  mass_block_step (off:=32) (len:=13) (v:=576182) (w:=248660) l205P32 (by decide +kernel)

private theorem l205 : MassCovered ⟨⟨0.2,0.2225⟩,⟨432,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.1751 0.973 1 64 45 824842 (by decide +kernel) (by decide +kernel) l205P45
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s136 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 l204 l205

private abbrev l206R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l206P16 : massPrefix l206R 0.994 2.97 32 16 ≤ 505125 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=505125) (by decide +kernel) (by decide +kernel)

private theorem l206P25 : massPrefix l206R 0.994 2.97 32 25 ≤ 782108 :=
  mass_block_step (off:=16) (len:=9) (v:=505125) (w:=276983) l206P16 (by decide +kernel)

private theorem l206 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.2178 0.968 1 32 25 782108 (by decide +kernel) (by decide +kernel) l206P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s137 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 s136 l206

private abbrev l207R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l207P16 : massPrefix l207R 0.994 2.97 128 16 ≤ 110708 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=110708) (by decide +kernel) (by decide +kernel)

private theorem l207P32 : massPrefix l207R 0.994 2.97 128 32 ≤ 265412 :=
  mass_block_step (off:=16) (len:=16) (v:=110708) (w:=154704) l207P16 (by decide +kernel)

private theorem l207P48 : massPrefix l207R 0.994 2.97 128 48 ≤ 416346 :=
  mass_block_step (off:=32) (len:=16) (v:=265412) (w:=150934) l207P32 (by decide +kernel)

private theorem l207P64 : massPrefix l207R 0.994 2.97 128 64 ≤ 555957 :=
  mass_block_step (off:=48) (len:=16) (v:=416346) (w:=139611) l207P48 (by decide +kernel)

private theorem l207P80 : massPrefix l207R 0.994 2.97 128 80 ≤ 705626 :=
  mass_block_step (off:=64) (len:=16) (v:=555957) (w:=149669) l207P64 (by decide +kernel)

private theorem l207P94 : massPrefix l207R 0.994 2.97 128 94 ≤ 843493 :=
  mass_block_step (off:=80) (len:=14) (v:=705626) (w:=137867) l207P80 (by decide +kernel)

private theorem l207 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1564 0.967 1 128 94 843493 (by decide +kernel) (by decide +kernel) l207P94
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l208R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l208P16 : massPrefix l208R 0.994 2.97 32 16 ≤ 495088 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=495088) (by decide +kernel) (by decide +kernel)

private theorem l208P25 : massPrefix l208R 0.994 2.97 32 25 ≤ 771860 :=
  mass_block_step (off:=16) (len:=9) (v:=495088) (w:=276772) l208P16 (by decide +kernel)

private theorem l208 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.228 0.961 1 32 25 771860 (by decide +kernel) (by decide +kernel) l208P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s138 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 l207 l208

private theorem s139 : MassCovered ⟨⟨0.2,0.245⟩,⟨388,475.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.2225 s137 s138

theorem CoupledTwentyC141 : MassCovered ⟨⟨0.2,0.245⟩,⟨388,475.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := s139




private abbrev l209R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l209P16 : massPrefix l209R 0.995 3.07 128 16 ≤ 114861 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=114861) (by decide +kernel) (by decide +kernel)

private theorem l209P32 : massPrefix l209R 0.995 3.07 128 32 ≤ 268847 :=
  mass_block_step (off:=16) (len:=16) (v:=114861) (w:=153986) l209P16 (by decide +kernel)

private theorem l209P48 : massPrefix l209R 0.995 3.07 128 48 ≤ 418665 :=
  mass_block_step (off:=32) (len:=16) (v:=268847) (w:=149818) l209P32 (by decide +kernel)

private theorem l209P64 : massPrefix l209R 0.995 3.07 128 64 ≤ 556470 :=
  mass_block_step (off:=48) (len:=16) (v:=418665) (w:=137805) l209P48 (by decide +kernel)

private theorem l209P80 : massPrefix l209R 0.995 3.07 128 80 ≤ 698231 :=
  mass_block_step (off:=64) (len:=16) (v:=556470) (w:=141761) l209P64 (by decide +kernel)

private theorem l209P96 : massPrefix l209R 0.995 3.07 128 96 ≤ 838880 :=
  mass_block_step (off:=80) (len:=16) (v:=698231) (w:=140649) l209P80 (by decide +kernel)

private theorem l209P98 : massPrefix l209R 0.995 3.07 128 98 ≤ 856284 :=
  mass_block_step (off:=96) (len:=2) (v:=838880) (w:=17404) l209P96 (by decide +kernel)

private theorem l209 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1436 0.973 1 128 98 856284 (by decide +kernel) (by decide +kernel) l209P98
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l210R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l210P16 : massPrefix l210R 0.995 3.07 32 16 ≤ 550339 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=550339) (by decide +kernel) (by decide +kernel)

private theorem l210P24 : massPrefix l210R 0.995 3.07 32 24 ≤ 825305 :=
  mass_block_step (off:=16) (len:=8) (v:=550339) (w:=274966) l210P16 (by decide +kernel)

private theorem l210 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1746 0.967 1 32 24 825305 (by decide +kernel) (by decide +kernel) l210P24
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s140 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.2225 l209 l210

private abbrev l211R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l211P16 : massPrefix l211R 0.995 3.07 32 16 ≤ 505815 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=505815) (by decide +kernel) (by decide +kernel)

private theorem l211P26 : massPrefix l211R 0.995 3.07 32 26 ≤ 804382 :=
  mass_block_step (off:=16) (len:=10) (v:=505815) (w:=298567) l211P16 (by decide +kernel)

private theorem l211 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1955 0.961 1 32 26 804382 (by decide +kernel) (by decide +kernel) l211P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.075 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s141 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 s140 l211

theorem CoupledTwentyC142 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := s141




private abbrev l212R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l212P16 : massPrefix l212R 0.993 2.84 128 16 ≤ 104761 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=104761) (by decide +kernel) (by decide +kernel)

private theorem l212P32 : massPrefix l212R 0.993 2.84 128 32 ≤ 261128 :=
  mass_block_step (off:=16) (len:=16) (v:=104761) (w:=156367) l212P16 (by decide +kernel)

private theorem l212P48 : massPrefix l212R 0.993 2.84 128 48 ≤ 419486 :=
  mass_block_step (off:=32) (len:=16) (v:=261128) (w:=158358) l212P32 (by decide +kernel)

private theorem l212P64 : massPrefix l212R 0.993 2.84 128 64 ≤ 571431 :=
  mass_block_step (off:=48) (len:=16) (v:=419486) (w:=151945) l212P48 (by decide +kernel)

private theorem l212P80 : massPrefix l212R 0.993 2.84 128 80 ≤ 730092 :=
  mass_block_step (off:=64) (len:=16) (v:=571431) (w:=158661) l212P64 (by decide +kernel)

private theorem l212P89 : massPrefix l212R 0.993 2.84 128 89 ≤ 830038 :=
  mass_block_step (off:=80) (len:=9) (v:=730092) (w:=99946) l212P80 (by decide +kernel)

private theorem l212 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1699 0.964 1 128 89 830038 (by decide +kernel) (by decide +kernel) l212P89
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l213R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l213P16 : massPrefix l213R 0.994 2.91 32 16 ≤ 578229 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=578229) (by decide +kernel) (by decide +kernel)

private theorem l213P22 : massPrefix l213R 0.994 2.91 32 22 ≤ 790746 :=
  mass_block_step (off:=16) (len:=6) (v:=578229) (w:=212517) l213P16 (by decide +kernel)

private theorem l213 : MassCovered ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.2092 0.964 1 32 22 790746 (by decide +kernel) (by decide +kernel) l213P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s142 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 344 l212 l213

private abbrev l214R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.395833,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l214P16 : massPrefix l214R 0.993 2.84 128 16 ≤ 102028 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=102028) (by decide +kernel) (by decide +kernel)

private theorem l214P32 : massPrefix l214R 0.993 2.84 128 32 ≤ 243896 :=
  mass_block_step (off:=16) (len:=16) (v:=102028) (w:=141868) l214P16 (by decide +kernel)

private theorem l214P48 : massPrefix l214R 0.993 2.84 128 48 ≤ 388466 :=
  mass_block_step (off:=32) (len:=16) (v:=243896) (w:=144570) l214P32 (by decide +kernel)

private theorem l214P64 : massPrefix l214R 0.993 2.84 128 64 ≤ 533934 :=
  mass_block_step (off:=48) (len:=16) (v:=388466) (w:=145468) l214P48 (by decide +kernel)

private theorem l214P80 : massPrefix l214R 0.993 2.84 128 80 ≤ 681181 :=
  mass_block_step (off:=64) (len:=16) (v:=533934) (w:=147247) l214P64 (by decide +kernel)

private theorem l214P95 : massPrefix l214R 0.993 2.84 128 95 ≤ 822412 :=
  mass_block_step (off:=80) (len:=15) (v:=681181) (w:=141231) l214P80 (by decide +kernel)

private theorem l214 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.395833,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1775 0.96 1 128 95 822412 (by decide +kernel) (by decide +kernel) l214P95
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s143 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.395833 s142 l214

private abbrev l215R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l215P16 : massPrefix l215R 0.994 2.97 32 16 ≤ 553725 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=553725) (by decide +kernel) (by decide +kernel)

private theorem l215P23 : massPrefix l215R 0.994 2.97 32 23 ≤ 807334 :=
  mass_block_step (off:=16) (len:=7) (v:=553725) (w:=253609) l215P16 (by decide +kernel)

private theorem l215 : MassCovered ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1926 0.96 1 32 23 807334 (by decide +kernel) (by decide +kernel) l215P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s144 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 388 s143 l215

theorem CoupledTwentyC146 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := s144


end Borcea.InnerRadial
