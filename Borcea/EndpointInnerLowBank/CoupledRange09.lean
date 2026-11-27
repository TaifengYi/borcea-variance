import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l104R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.258333,0.304167⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l104P16 : massPrefix l104R 0.994 2.97 64 16 ≤ 304321 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=304321) (by decide +kernel) (by decide +kernel)

private theorem l104P32 : massPrefix l104R 0.994 2.97 64 32 ≤ 675172 :=
  mass_block_step (off:=16) (len:=16) (v:=304321) (w:=370851) l104P16 (by decide +kernel)

private theorem l104P42 : massPrefix l104R 0.994 2.97 64 42 ≤ 865996 :=
  mass_block_step (off:=32) (len:=10) (v:=675172) (w:=190824) l104P32 (by decide +kernel)

private theorem l104 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.258333,0.304167⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1339 0.983 1 64 42 865996 (by decide +kernel) (by decide +kernel) l104P42
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l105R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.304167,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l105P16 : massPrefix l105R 0.994 2.97 64 16 ≤ 279761 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=279761) (by decide +kernel) (by decide +kernel)

private theorem l105P32 : massPrefix l105R 0.994 2.97 64 32 ≤ 628928 :=
  mass_block_step (off:=16) (len:=16) (v:=279761) (w:=349167) l105P16 (by decide +kernel)

private theorem l105P41 : massPrefix l105R 0.994 2.97 64 41 ≤ 811727 :=
  mass_block_step (off:=32) (len:=9) (v:=628928) (w:=182799) l105P32 (by decide +kernel)

private theorem l105 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.304167,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1882 0.981 1 64 41 811727 (by decide +kernel) (by decide +kernel) l105P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s70 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.304167 l104 l105

private abbrev l106R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l106P16 : massPrefix l106R 0.994 2.97 128 16 ≤ 116749 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=116749) (by decide +kernel) (by decide +kernel)

private theorem l106P32 : massPrefix l106R 0.994 2.97 128 32 ≤ 307235 :=
  mass_block_step (off:=16) (len:=16) (v:=116749) (w:=190486) l106P16 (by decide +kernel)

private theorem l106P48 : massPrefix l106R 0.994 2.97 128 48 ≤ 495372 :=
  mass_block_step (off:=32) (len:=16) (v:=307235) (w:=188137) l106P32 (by decide +kernel)

private theorem l106P64 : massPrefix l106R 0.994 2.97 128 64 ≤ 658709 :=
  mass_block_step (off:=48) (len:=16) (v:=495372) (w:=163337) l106P48 (by decide +kernel)

private theorem l106P80 : massPrefix l106R 0.994 2.97 128 80 ≤ 804498 :=
  mass_block_step (off:=64) (len:=16) (v:=658709) (w:=145789) l106P64 (by decide +kernel)

private theorem l106P87 : massPrefix l106R 0.994 2.97 128 87 ≤ 868318 :=
  mass_block_step (off:=80) (len:=7) (v:=804498) (w:=63820) l106P80 (by decide +kernel)

private theorem l106 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1316 0.978 1 128 87 868318 (by decide +kernel) (by decide +kernel) l106P87
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s71 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.21125 s70 l106

theorem CoupledTwentyC075 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := s71




private abbrev l107R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.258333,0.304167⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l107P16 : massPrefix l107R 0.993 2.84 128 16 ≤ 101888 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=101888) (by decide +kernel) (by decide +kernel)

private theorem l107P32 : massPrefix l107R 0.993 2.84 128 32 ≤ 288280 :=
  mass_block_step (off:=16) (len:=16) (v:=101888) (w:=186392) l107P16 (by decide +kernel)

private theorem l107P48 : massPrefix l107R 0.993 2.84 128 48 ≤ 482628 :=
  mass_block_step (off:=32) (len:=16) (v:=288280) (w:=194348) l107P32 (by decide +kernel)

private theorem l107P64 : massPrefix l107R 0.993 2.84 128 64 ≤ 663970 :=
  mass_block_step (off:=48) (len:=16) (v:=482628) (w:=181342) l107P48 (by decide +kernel)

private theorem l107P80 : massPrefix l107R 0.993 2.84 128 80 ≤ 827384 :=
  mass_block_step (off:=64) (len:=16) (v:=663970) (w:=163414) l107P64 (by decide +kernel)

private theorem l107P83 : massPrefix l107R 0.993 2.84 128 83 ≤ 856572 :=
  mass_block_step (off:=80) (len:=3) (v:=827384) (w:=29188) l107P80 (by decide +kernel)

private theorem l107 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.258333,0.304167⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1433 0.979 1 128 83 856572 (by decide +kernel) (by decide +kernel) l107P83
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l108R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.304167,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l108P16 : massPrefix l108R 0.993 2.84 64 16 ≤ 271508 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=271508) (by decide +kernel) (by decide +kernel)

private theorem l108P32 : massPrefix l108R 0.993 2.84 64 32 ≤ 631272 :=
  mass_block_step (off:=16) (len:=16) (v:=271508) (w:=359764) l108P16 (by decide +kernel)

private theorem l108P41 : massPrefix l108R 0.993 2.84 64 41 ≤ 826621 :=
  mass_block_step (off:=32) (len:=9) (v:=631272) (w:=195349) l108P32 (by decide +kernel)

private theorem l108 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.304167,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1733 0.976 1 64 41 826621 (by decide +kernel) (by decide +kernel) l108P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s72 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.304167 l107 l108

private abbrev l109R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.258333,0.304167⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l109P16 : massPrefix l109R 0.993 2.84 64 16 ≤ 303297 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=303297) (by decide +kernel) (by decide +kernel)

private theorem l109P32 : massPrefix l109R 0.993 2.84 64 32 ≤ 674039 :=
  mass_block_step (off:=16) (len:=16) (v:=303297) (w:=370742) l109P16 (by decide +kernel)

private theorem l109P43 : massPrefix l109R 0.993 2.84 64 43 ≤ 879530 :=
  mass_block_step (off:=32) (len:=11) (v:=674039) (w:=205491) l109P32 (by decide +kernel)

private theorem l109 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.258333,0.304167⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1204 0.977 1 64 43 879530 (by decide +kernel) (by decide +kernel) l109P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l110R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.304167,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l110P16 : massPrefix l110R 0.993 2.84 64 16 ≤ 279189 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=279189) (by decide +kernel) (by decide +kernel)

private theorem l110P32 : massPrefix l110R 0.993 2.84 64 32 ≤ 627398 :=
  mass_block_step (off:=16) (len:=16) (v:=279189) (w:=348209) l110P16 (by decide +kernel)

private theorem l110P43 : massPrefix l110R 0.993 2.84 64 43 ≤ 849318 :=
  mass_block_step (off:=32) (len:=11) (v:=627398) (w:=221920) l110P32 (by decide +kernel)

private theorem l110 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.304167,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1506 0.973 1 64 43 849318 (by decide +kernel) (by decide +kernel) l110P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s73 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.304167 l109 l110

private theorem s74 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.23375 s72 s73

theorem CoupledTwentyC078 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := s74




private abbrev l111R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l111P16 : massPrefix l111R 0.994 2.91 64 16 ≤ 305342 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=305342) (by decide +kernel) (by decide +kernel)

private theorem l111P32 : massPrefix l111R 0.994 2.91 64 32 ≤ 667701 :=
  mass_block_step (off:=16) (len:=16) (v:=305342) (w:=362359) l111P16 (by decide +kernel)

private theorem l111P42 : massPrefix l111R 0.994 2.91 64 42 ≤ 857809 :=
  mass_block_step (off:=32) (len:=10) (v:=667701) (w:=190108) l111P32 (by decide +kernel)

private theorem l111 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1421 0.976 1 64 42 857809 (by decide +kernel) (by decide +kernel) l111P42
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l112R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l112P16 : massPrefix l112R 0.994 2.91 32 16 ≤ 687233 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=687233) (by decide +kernel) (by decide +kernel)

private theorem l112P22 : massPrefix l112R 0.994 2.91 32 22 ≤ 896673 :=
  mass_block_step (off:=16) (len:=6) (v:=687233) (w:=209440) l112P16 (by decide +kernel)

private theorem l112 : MassCovered ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1032 0.973 1 32 22 896673 (by decide +kernel) (by decide +kernel) l112P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s75 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.23375 l111 l112

theorem CoupledTwentyC079 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := s75




private abbrev l113R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l113P16 : massPrefix l113R 0.994 2.97 128 16 ≤ 129244 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=129244) (by decide +kernel) (by decide +kernel)

private theorem l113P32 : massPrefix l113R 0.994 2.97 128 32 ≤ 321755 :=
  mass_block_step (off:=16) (len:=16) (v:=129244) (w:=192511) l113P16 (by decide +kernel)

private theorem l113P48 : massPrefix l113R 0.994 2.97 128 48 ≤ 505440 :=
  mass_block_step (off:=32) (len:=16) (v:=321755) (w:=183685) l113P32 (by decide +kernel)

private theorem l113P64 : massPrefix l113R 0.994 2.97 128 64 ≤ 657921 :=
  mass_block_step (off:=48) (len:=16) (v:=505440) (w:=152481) l113P48 (by decide +kernel)

private theorem l113P80 : massPrefix l113R 0.994 2.97 128 80 ≤ 790073 :=
  mass_block_step (off:=64) (len:=16) (v:=657921) (w:=132152) l113P64 (by decide +kernel)

private theorem l113P92 : massPrefix l113R 0.994 2.97 128 92 ≤ 888783 :=
  mass_block_step (off:=80) (len:=12) (v:=790073) (w:=98710) l113P80 (by decide +kernel)

private theorem l113 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1111 0.973 1 128 92 888783 (by decide +kernel) (by decide +kernel) l113P92
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem CoupledTwentyC080 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := l113


end Borcea.InnerRadial
