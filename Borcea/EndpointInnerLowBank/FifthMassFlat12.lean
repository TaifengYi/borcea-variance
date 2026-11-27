import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l93R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l93P16 : massPrefix l93R 0.987 3.89 128 16 ≤ 164903 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=164903) (by decide +kernel) (by decide +kernel)

private theorem l93P32 : massPrefix l93R 0.987 3.89 128 32 ≤ 412588 :=
  mass_block_step (off:=16) (len:=16) (v:=164903) (w:=247685) l93P16 (by decide +kernel)

private theorem l93P48 : massPrefix l93R 0.987 3.89 128 48 ≤ 626995 :=
  mass_block_step (off:=32) (len:=16) (v:=412588) (w:=214407) l93P32 (by decide +kernel)

private theorem l93P64 : massPrefix l93R 0.987 3.89 128 64 ≤ 776019 :=
  mass_block_step (off:=48) (len:=16) (v:=626995) (w:=149024) l93P48 (by decide +kernel)

private theorem l93P80 : massPrefix l93R 0.987 3.89 128 80 ≤ 869316 :=
  mass_block_step (off:=64) (len:=16) (v:=776019) (w:=93297) l93P64 (by decide +kernel)

private theorem l93P96 : massPrefix l93R 0.987 3.89 128 96 ≤ 927697 :=
  mass_block_step (off:=80) (len:=16) (v:=869316) (w:=58381) l93P80 (by decide +kernel)

private theorem l93P105 : massPrefix l93R 0.987 3.89 128 105 ≤ 950437 :=
  mass_block_step (off:=96) (len:=9) (v:=927697) (w:=22740) l93P96 (by decide +kernel)

private theorem l93 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.987 3.89 0.0495 0.988 4 128 105 950437 (by decide +kernel) (by decide +kernel) l93P105
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l94R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l94P16 : massPrefix l94R 0.996 3.23 64 16 ≤ 422570 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=422570) (by decide +kernel) (by decide +kernel)

private theorem l94P32 : massPrefix l94R 0.996 3.23 64 32 ≤ 791521 :=
  mass_block_step (off:=16) (len:=16) (v:=422570) (w:=368951) l94P16 (by decide +kernel)

private theorem l94P48 : massPrefix l94R 0.996 3.23 64 48 ≤ 943123 :=
  mass_block_step (off:=32) (len:=16) (v:=791521) (w:=151602) l94P32 (by decide +kernel)

private theorem l94 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.0568 0.988 1 64 48 943123 (by decide +kernel) (by decide +kernel) l94P48
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s62 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l93 l94

private abbrev l95R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l95P16 : massPrefix l95R 0.987 3.23 256 16 ≤ 47551 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=47551) (by decide +kernel) (by decide +kernel)

private theorem l95P32 : massPrefix l95R 0.987 3.23 256 32 ≤ 140437 :=
  mass_block_step (off:=16) (len:=16) (v:=47551) (w:=92886) l95P16 (by decide +kernel)

private theorem l95P48 : massPrefix l95R 0.987 3.23 256 48 ≤ 239484 :=
  mass_block_step (off:=32) (len:=16) (v:=140437) (w:=99047) l95P32 (by decide +kernel)

private theorem l95P64 : massPrefix l95R 0.987 3.23 256 64 ≤ 338167 :=
  mass_block_step (off:=48) (len:=16) (v:=239484) (w:=98683) l95P48 (by decide +kernel)

private theorem l95P80 : massPrefix l95R 0.987 3.23 256 80 ≤ 432077 :=
  mass_block_step (off:=64) (len:=16) (v:=338167) (w:=93910) l95P64 (by decide +kernel)

private theorem l95P96 : massPrefix l95R 0.987 3.23 256 96 ≤ 516830 :=
  mass_block_step (off:=80) (len:=16) (v:=432077) (w:=84753) l95P80 (by decide +kernel)

private theorem l95P112 : massPrefix l95R 0.987 3.23 256 112 ≤ 590491 :=
  mass_block_step (off:=96) (len:=16) (v:=516830) (w:=73661) l95P96 (by decide +kernel)

private theorem l95P128 : massPrefix l95R 0.987 3.23 256 128 ≤ 652659 :=
  mass_block_step (off:=112) (len:=16) (v:=590491) (w:=62168) l95P112 (by decide +kernel)

private theorem l95P144 : massPrefix l95R 0.987 3.23 256 144 ≤ 706611 :=
  mass_block_step (off:=128) (len:=16) (v:=652659) (w:=53952) l95P128 (by decide +kernel)

private theorem l95P160 : massPrefix l95R 0.987 3.23 256 160 ≤ 755542 :=
  mass_block_step (off:=144) (len:=16) (v:=706611) (w:=48931) l95P144 (by decide +kernel)

private theorem l95P176 : massPrefix l95R 0.987 3.23 256 176 ≤ 800077 :=
  mass_block_step (off:=160) (len:=16) (v:=755542) (w:=44535) l95P160 (by decide +kernel)

private theorem l95P192 : massPrefix l95R 0.987 3.23 256 192 ≤ 840798 :=
  mass_block_step (off:=176) (len:=16) (v:=800077) (w:=40721) l95P176 (by decide +kernel)

private theorem l95P208 : massPrefix l95R 0.987 3.23 256 208 ≤ 880282 :=
  mass_block_step (off:=192) (len:=16) (v:=840798) (w:=39484) l95P192 (by decide +kernel)

private theorem l95P213 : massPrefix l95R 0.987 3.23 256 213 ≤ 892969 :=
  mass_block_step (off:=208) (len:=5) (v:=880282) (w:=12687) l95P208 (by decide +kernel)

private theorem l95 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.1069 0.984 4 256 213 892969 (by decide +kernel) (by decide +kernel) l95P213
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.1 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s63 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s62 l95

private abbrev l96R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l96P16 : massPrefix l96R 0.99 3.35 64 16 ≤ 442650 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=442650) (by decide +kernel) (by decide +kernel)

private theorem l96P32 : massPrefix l96R 0.99 3.35 64 32 ≤ 751181 :=
  mass_block_step (off:=16) (len:=16) (v:=442650) (w:=308531) l96P16 (by decide +kernel)

private theorem l96P48 : massPrefix l96R 0.99 3.35 64 48 ≤ 864048 :=
  mass_block_step (off:=32) (len:=16) (v:=751181) (w:=112867) l96P32 (by decide +kernel)

private theorem l96P55 : massPrefix l96R 0.99 3.35 64 55 ≤ 901110 :=
  mass_block_step (off:=48) (len:=7) (v:=864048) (w:=37062) l96P48 (by decide +kernel)

private theorem l96 : MassCovered ⟨⟨0.18,0.2⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.99 3.35 0.0988 0.984 4 64 55 901110 (by decide +kernel) (by decide +kernel) l96P55
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.015 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s64 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 826 s63 l96

theorem FifthMassRootC064 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := s64




private abbrev l97R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l97P16 : massPrefix l97R 0.987 3.89 32 16 ≤ 643072 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=643072) (by decide +kernel) (by decide +kernel)

private theorem l97P23 : massPrefix l97R 0.987 3.89 32 23 ≤ 867487 :=
  mass_block_step (off:=16) (len:=7) (v:=643072) (w:=224415) l97P16 (by decide +kernel)

private theorem l97 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.987 3.89 0.1324 0.982 4 32 23 867487 (by decide +kernel) (by decide +kernel) l97P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l98R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l98P16 : massPrefix l98R 0.996 3.23 128 16 ≤ 114394 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=114394) (by decide +kernel) (by decide +kernel)

private theorem l98P32 : massPrefix l98R 0.996 3.23 128 32 ≤ 281442 :=
  mass_block_step (off:=16) (len:=16) (v:=114394) (w:=167048) l98P16 (by decide +kernel)

private theorem l98P48 : massPrefix l98R 0.996 3.23 128 48 ≤ 449907 :=
  mass_block_step (off:=32) (len:=16) (v:=281442) (w:=168465) l98P32 (by decide +kernel)

private theorem l98P64 : massPrefix l98R 0.996 3.23 128 64 ≤ 605143 :=
  mass_block_step (off:=48) (len:=16) (v:=449907) (w:=155236) l98P48 (by decide +kernel)

private theorem l98P80 : massPrefix l98R 0.996 3.23 128 80 ≤ 754994 :=
  mass_block_step (off:=64) (len:=16) (v:=605143) (w:=149851) l98P64 (by decide +kernel)

private theorem l98P94 : massPrefix l98R 0.996 3.23 128 94 ≤ 875019 :=
  mass_block_step (off:=80) (len:=14) (v:=754994) (w:=120025) l98P80 (by decide +kernel)

private theorem l98 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.1249 0.982 1 128 94 875019 (by decide +kernel) (by decide +kernel) l98P94
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.1 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s65 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l97 l98

private abbrev l99R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l99P16 : massPrefix l99R 0.99 3.35 128 16 ≤ 122970 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=122970) (by decide +kernel) (by decide +kernel)

private theorem l99P32 : massPrefix l99R 0.99 3.35 128 32 ≤ 287753 :=
  mass_block_step (off:=16) (len:=16) (v:=122970) (w:=164783) l99P16 (by decide +kernel)

private theorem l99P48 : massPrefix l99R 0.99 3.35 128 48 ≤ 437417 :=
  mass_block_step (off:=32) (len:=16) (v:=287753) (w:=149664) l99P32 (by decide +kernel)

private theorem l99P64 : massPrefix l99R 0.99 3.35 128 64 ≤ 560837 :=
  mass_block_step (off:=48) (len:=16) (v:=437417) (w:=123420) l99P48 (by decide +kernel)

private theorem l99P80 : massPrefix l99R 0.99 3.35 128 80 ≤ 685005 :=
  mass_block_step (off:=64) (len:=16) (v:=560837) (w:=124168) l99P64 (by decide +kernel)

private theorem l99P96 : massPrefix l99R 0.99 3.35 128 96 ≤ 813180 :=
  mass_block_step (off:=80) (len:=16) (v:=685005) (w:=128175) l99P80 (by decide +kernel)

private theorem l99P98 : massPrefix l99R 0.99 3.35 128 98 ≤ 828496 :=
  mass_block_step (off:=96) (len:=2) (v:=813180) (w:=15316) l99P96 (by decide +kernel)

private theorem l99 : MassCovered ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.99 3.35 0.1714 0.982 4 128 98 828496 (by decide +kernel) (by decide +kernel) l99P98
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s66 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 826 s65 l99

theorem FifthMassRootC066 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ := s66


end Borcea.InnerRadial
