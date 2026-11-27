import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l76R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l76P16 : massPrefix l76R 0.995 3.07 64 16 ≤ 309999 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=309999) (by decide +kernel) (by decide +kernel)

private theorem l76P32 : massPrefix l76R 0.995 3.07 64 32 ≤ 687036 :=
  mass_block_step (off:=16) (len:=16) (v:=309999) (w:=377037) l76P16 (by decide +kernel)

private theorem l76P39 : massPrefix l76R 0.995 3.07 64 39 ≤ 822144 :=
  mass_block_step (off:=32) (len:=7) (v:=687036) (w:=135108) l76P32 (by decide +kernel)

private theorem l76 : MassCovered ⟨⟨0.18,0.19⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1778 0.986 1 64 39 822144 (by decide +kernel) (by decide +kernel) l76P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l77R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l77P16 : massPrefix l77R 0.995 3.07 32 16 ≤ 710387 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=710387) (by decide +kernel) (by decide +kernel)

private theorem l77P21 : massPrefix l77R 0.995 3.07 32 21 ≤ 884699 :=
  mass_block_step (off:=16) (len:=5) (v:=710387) (w:=174312) l77P16 (by decide +kernel)

private theorem l77 : MassCovered ⟨⟨0.19,0.2⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1152 0.984 1 32 21 884699 (by decide +kernel) (by decide +kernel) l77P21
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s50 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.19 l76 l77

private abbrev l78R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l78P16 : massPrefix l78R 0.996 3.16 64 16 ≤ 333709 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=333709) (by decide +kernel) (by decide +kernel)

private theorem l78P32 : massPrefix l78R 0.996 3.16 64 32 ≤ 686270 :=
  mass_block_step (off:=16) (len:=16) (v:=333709) (w:=352561) l78P16 (by decide +kernel)

private theorem l78P45 : massPrefix l78R 0.996 3.16 64 45 ≤ 885391 :=
  mass_block_step (off:=32) (len:=13) (v:=686270) (w:=199121) l78P32 (by decide +kernel)

private theorem l78 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.1145 0.984 1 64 45 885391 (by decide +kernel) (by decide +kernel) l78P45
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s51 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 563 s50 l78

theorem FifthMassRootC055 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ := s51




private abbrev l79R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l79P16 : massPrefix l79R 0.995 3.07 64 16 ≤ 263631 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=263631) (by decide +kernel) (by decide +kernel)

private theorem l79P32 : massPrefix l79R 0.995 3.07 64 32 ≤ 621007 :=
  mass_block_step (off:=16) (len:=16) (v:=263631) (w:=357376) l79P16 (by decide +kernel)

private theorem l79P39 : massPrefix l79R 0.995 3.07 64 39 ≤ 765976 :=
  mass_block_step (off:=32) (len:=7) (v:=621007) (w:=144969) l79P32 (by decide +kernel)

private theorem l79 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2339 0.982 1 64 39 765976 (by decide +kernel) (by decide +kernel) l79P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l80R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l80P16 : massPrefix l80R 0.996 3.16 128 16 ≤ 101922 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=101922) (by decide +kernel) (by decide +kernel)

private theorem l80P32 : massPrefix l80R 0.996 3.16 128 32 ≤ 268326 :=
  mass_block_step (off:=16) (len:=16) (v:=101922) (w:=166404) l80P16 (by decide +kernel)

private theorem l80P48 : massPrefix l80R 0.996 3.16 128 48 ≤ 443072 :=
  mass_block_step (off:=32) (len:=16) (v:=268326) (w:=174746) l80P32 (by decide +kernel)

private theorem l80P64 : massPrefix l80R 0.996 3.16 128 64 ≤ 612852 :=
  mass_block_step (off:=48) (len:=16) (v:=443072) (w:=169780) l80P48 (by decide +kernel)

private theorem l80P80 : massPrefix l80R 0.996 3.16 128 80 ≤ 768180 :=
  mass_block_step (off:=64) (len:=16) (v:=612852) (w:=155328) l80P64 (by decide +kernel)

private theorem l80P83 : massPrefix l80R 0.996 3.16 128 83 ≤ 795554 :=
  mass_block_step (off:=80) (len:=3) (v:=768180) (w:=27374) l80P80 (by decide +kernel)

private theorem l80 : MassCovered ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.2044 0.982 1 128 83 795554 (by decide +kernel) (by decide +kernel) l80P83
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s52 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 563 l79 l80

private abbrev l81R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l81P16 : massPrefix l81R 0.995 3.07 128 16 ≤ 99963 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=99963) (by decide +kernel) (by decide +kernel)

private theorem l81P32 : massPrefix l81R 0.995 3.07 128 32 ≤ 266404 :=
  mass_block_step (off:=16) (len:=16) (v:=99963) (w:=166441) l81P16 (by decide +kernel)

private theorem l81P48 : massPrefix l81R 0.995 3.07 128 48 ≤ 439541 :=
  mass_block_step (off:=32) (len:=16) (v:=266404) (w:=173137) l81P32 (by decide +kernel)

private theorem l81P64 : massPrefix l81R 0.995 3.07 128 64 ≤ 604794 :=
  mass_block_step (off:=48) (len:=16) (v:=439541) (w:=165253) l81P48 (by decide +kernel)

private theorem l81P80 : massPrefix l81R 0.995 3.07 128 80 ≤ 766249 :=
  mass_block_step (off:=64) (len:=16) (v:=604794) (w:=161455) l81P64 (by decide +kernel)

private theorem l81P87 : massPrefix l81R 0.995 3.07 128 87 ≤ 833251 :=
  mass_block_step (off:=80) (len:=7) (v:=766249) (w:=67002) l81P80 (by decide +kernel)

private theorem l81 : MassCovered ⟨⟨0.18,0.19⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1667 0.98 1 128 87 833251 (by decide +kernel) (by decide +kernel) l81P87
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l82R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l82P16 : massPrefix l82R 0.995 3.07 128 16 ≤ 105620 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=105620) (by decide +kernel) (by decide +kernel)

private theorem l82P32 : massPrefix l82R 0.995 3.07 128 32 ≤ 272962 :=
  mass_block_step (off:=16) (len:=16) (v:=105620) (w:=167342) l82P16 (by decide +kernel)

private theorem l82P48 : massPrefix l82R 0.995 3.07 128 48 ≤ 441155 :=
  mass_block_step (off:=32) (len:=16) (v:=272962) (w:=168193) l82P32 (by decide +kernel)

private theorem l82P64 : massPrefix l82R 0.995 3.07 128 64 ≤ 595152 :=
  mass_block_step (off:=48) (len:=16) (v:=441155) (w:=153997) l82P48 (by decide +kernel)

private theorem l82P80 : massPrefix l82R 0.995 3.07 128 80 ≤ 753243 :=
  mass_block_step (off:=64) (len:=16) (v:=595152) (w:=158091) l82P64 (by decide +kernel)

private theorem l82P88 : massPrefix l82R 0.995 3.07 128 88 ≤ 831477 :=
  mass_block_step (off:=80) (len:=8) (v:=753243) (w:=78234) l82P80 (by decide +kernel)

private theorem l82 : MassCovered ⟨⟨0.19,0.2⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1684 0.978 1 128 88 831477 (by decide +kernel) (by decide +kernel) l82P88
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s53 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.19 l81 l82

private abbrev l83R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l83P16 : massPrefix l83R 0.996 3.16 128 16 ≤ 113132 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=113132) (by decide +kernel) (by decide +kernel)

private theorem l83P32 : massPrefix l83R 0.996 3.16 128 32 ≤ 280477 :=
  mass_block_step (off:=16) (len:=16) (v:=113132) (w:=167345) l83P16 (by decide +kernel)

private theorem l83P48 : massPrefix l83R 0.996 3.16 128 48 ≤ 444318 :=
  mass_block_step (off:=32) (len:=16) (v:=280477) (w:=163841) l83P32 (by decide +kernel)

private theorem l83P64 : massPrefix l83R 0.996 3.16 128 64 ≤ 590212 :=
  mass_block_step (off:=48) (len:=16) (v:=444318) (w:=145894) l83P48 (by decide +kernel)

private theorem l83P80 : massPrefix l83R 0.996 3.16 128 80 ≤ 740112 :=
  mass_block_step (off:=64) (len:=16) (v:=590212) (w:=149900) l83P64 (by decide +kernel)

private theorem l83P92 : massPrefix l83R 0.996 3.16 128 92 ≤ 852006 :=
  mass_block_step (off:=80) (len:=12) (v:=740112) (w:=111894) l83P80 (by decide +kernel)

private theorem l83 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.1479 0.978 1 128 92 852006 (by decide +kernel) (by decide +kernel) l83P92
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s54 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 563 s53 l83

private theorem s55 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.18 s52 s54

theorem FifthMassRootC056 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ := s55


end Borcea.InnerRadial
