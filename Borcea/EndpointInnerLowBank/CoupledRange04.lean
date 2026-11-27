import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l47R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.03,0.15125⟩⟩ 0.979).row

private theorem l47P16 : massPrefix l47R 0.979 4.85 128 16 ≤ 151468 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=151468) (by decide +kernel) (by decide +kernel)

private theorem l47P32 : massPrefix l47R 0.979 4.85 128 32 ≤ 399413 :=
  mass_block_step (off:=16) (len:=16) (v:=151468) (w:=247945) l47P16 (by decide +kernel)

private theorem l47P48 : massPrefix l47R 0.979 4.85 128 48 ≤ 624186 :=
  mass_block_step (off:=32) (len:=16) (v:=399413) (w:=224773) l47P32 (by decide +kernel)

private theorem l47P64 : massPrefix l47R 0.979 4.85 128 64 ≤ 793816 :=
  mass_block_step (off:=48) (len:=16) (v:=624186) (w:=169630) l47P48 (by decide +kernel)

private theorem l47P80 : massPrefix l47R 0.979 4.85 128 80 ≤ 906170 :=
  mass_block_step (off:=64) (len:=16) (v:=793816) (w:=112354) l47P64 (by decide +kernel)

private theorem l47P85 : massPrefix l47R 0.979 4.85 128 85 ≤ 932021 :=
  mass_block_step (off:=80) (len:=5) (v:=906170) (w:=25851) l47P80 (by decide +kernel)

private theorem l47 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.979 4.85 0.0679 0.983 4 128 85 932021 (by decide +kernel) (by decide +kernel) l47P85
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l48R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.03,0.15125⟩⟩ 0.979).row

private theorem l48P16 : massPrefix l48R 0.979 4.85 64 16 ≤ 365832 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=365832) (by decide +kernel) (by decide +kernel)

private theorem l48P32 : massPrefix l48R 0.979 4.85 64 32 ≤ 738910 :=
  mass_block_step (off:=16) (len:=16) (v:=365832) (w:=373078) l48P16 (by decide +kernel)

private theorem l48P43 : massPrefix l48R 0.979 4.85 64 43 ≤ 897436 :=
  mass_block_step (off:=32) (len:=11) (v:=738910) (w:=158526) l48P32 (by decide +kernel)

private theorem l48 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.979 4.85 0.1025 0.98 4 64 43 897436 (by decide +kernel) (by decide +kernel) l48P43
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s29 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l47 l48

private abbrev l49R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.989).row

private theorem l49P16 : massPrefix l49R 0.989 4.27 128 16 ≤ 151455 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=151455) (by decide +kernel) (by decide +kernel)

private theorem l49P32 : massPrefix l49R 0.989 4.27 128 32 ≤ 399269 :=
  mass_block_step (off:=16) (len:=16) (v:=151455) (w:=247814) l49P16 (by decide +kernel)

private theorem l49P48 : massPrefix l49R 0.989 4.27 128 48 ≤ 623361 :=
  mass_block_step (off:=32) (len:=16) (v:=399269) (w:=224092) l49P32 (by decide +kernel)

private theorem l49P64 : massPrefix l49R 0.989 4.27 128 64 ≤ 791243 :=
  mass_block_step (off:=48) (len:=16) (v:=623361) (w:=167882) l49P48 (by decide +kernel)

private theorem l49P80 : massPrefix l49R 0.989 4.27 128 80 ≤ 908441 :=
  mass_block_step (off:=64) (len:=16) (v:=791243) (w:=117198) l49P64 (by decide +kernel)

private theorem l49P83 : massPrefix l49R 0.989 4.27 128 83 ≤ 926635 :=
  mass_block_step (off:=80) (len:=3) (v:=908441) (w:=18194) l49P80 (by decide +kernel)

private theorem l49 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.989 4.27 0.0733 0.98 2 128 83 926635 (by decide +kernel) (by decide +kernel) l49P83
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s30 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 s29 l49

private abbrev l50R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ 0.979).row

private theorem l50P16 : massPrefix l50R 0.979 4.27 128 16 ≤ 129305 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=129305) (by decide +kernel) (by decide +kernel)

private theorem l50P32 : massPrefix l50R 0.979 4.27 128 32 ≤ 322135 :=
  mass_block_step (off:=16) (len:=16) (v:=129305) (w:=192830) l50P16 (by decide +kernel)

private theorem l50P48 : massPrefix l50R 0.979 4.27 128 48 ≤ 507443 :=
  mass_block_step (off:=32) (len:=16) (v:=322135) (w:=185308) l50P32 (by decide +kernel)

private theorem l50P64 : massPrefix l50R 0.979 4.27 128 64 ≤ 662828 :=
  mass_block_step (off:=48) (len:=16) (v:=507443) (w:=155385) l50P48 (by decide +kernel)

private theorem l50P80 : massPrefix l50R 0.979 4.27 128 80 ≤ 798701 :=
  mass_block_step (off:=64) (len:=16) (v:=662828) (w:=135873) l50P64 (by decide +kernel)

private theorem l50P86 : massPrefix l50R 0.979 4.27 128 86 ≤ 849460 :=
  mass_block_step (off:=80) (len:=6) (v:=798701) (w:=50759) l50P80 (by decide +kernel)

private theorem l50 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.979 4.27 0.1504 0.973 4 128 86 849460 (by decide +kernel) (by decide +kernel) l50P86
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s31 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 s30 l50

theorem CoupledTwentyC044 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := s31




private abbrev l51R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l51P8 : massPrefix l51R 0.986 3.5 16 8 ≤ 811019 :=
  mass_block_step (off:=0) (len:=8) (v:=0) (w:=811019) (by decide +kernel) (by decide +kernel)

private theorem l51 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1889 0.985 2 16 8 811019 (by decide +kernel) (by decide +kernel) l51P8
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.012 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l52R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l52P16 : massPrefix l52R 0.986 3.5 64 16 ≤ 327479 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=327479) (by decide +kernel) (by decide +kernel)

private theorem l52P32 : massPrefix l52R 0.986 3.5 64 32 ≤ 763150 :=
  mass_block_step (off:=16) (len:=16) (v:=327479) (w:=435671) l52P16 (by decide +kernel)

private theorem l52P37 : massPrefix l52R 0.986 3.5 64 37 ≤ 872833 :=
  mass_block_step (off:=32) (len:=5) (v:=763150) (w:=109683) l52P32 (by decide +kernel)

private theorem l52 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1271 0.984 2 64 37 872833 (by decide +kernel) (by decide +kernel) l52P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s32 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.21125 l51 l52

private abbrev l53R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l53P16 : massPrefix l53R 0.986 3.5 32 16 ≤ 697452 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=697452) (by decide +kernel) (by decide +kernel)

private theorem l53P18 : massPrefix l53R 0.986 3.5 32 18 ≤ 795877 :=
  mass_block_step (off:=16) (len:=2) (v:=697452) (w:=98425) l53P16 (by decide +kernel)

private theorem l53 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.204 0.978 2 32 18 795877 (by decide +kernel) (by decide +kernel) l53P18
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s33 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 s32 l53

theorem CoupledTwentyC048 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,344⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := s33




private abbrev l54R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l54P16 : massPrefix l54R 0.988 3.57 64 16 ≤ 329899 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=329899) (by decide +kernel) (by decide +kernel)

private theorem l54P32 : massPrefix l54R 0.988 3.57 64 32 ≤ 761507 :=
  mass_block_step (off:=16) (len:=16) (v:=329899) (w:=431608) l54P16 (by decide +kernel)

private theorem l54P36 : massPrefix l54R 0.988 3.57 64 36 ≤ 847436 :=
  mass_block_step (off:=32) (len:=4) (v:=761507) (w:=85929) l54P32 (by decide +kernel)

private theorem l54 : MassCovered ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.1525 0.985 2 64 36 847436 (by decide +kernel) (by decide +kernel) l54P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l55R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l55P16 : massPrefix l55R 0.988 3.57 64 16 ≤ 348141 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=348141) (by decide +kernel) (by decide +kernel)

private theorem l55P32 : massPrefix l55R 0.988 3.57 64 32 ≤ 773803 :=
  mass_block_step (off:=16) (len:=16) (v:=348141) (w:=425662) l55P16 (by decide +kernel)

private theorem l55P37 : massPrefix l55R 0.988 3.57 64 37 ≤ 872385 :=
  mass_block_step (off:=32) (len:=5) (v:=773803) (w:=98582) l55P32 (by decide +kernel)

private theorem l55 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.1275 0.984 2 64 37 872385 (by decide +kernel) (by decide +kernel) l55P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s34 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.21125 l54 l55

private abbrev l56R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l56P16 : massPrefix l56R 0.988 3.57 32 16 ≤ 704151 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=704151) (by decide +kernel) (by decide +kernel)

private theorem l56P18 : massPrefix l56R 0.988 3.57 32 18 ≤ 795767 :=
  mass_block_step (off:=16) (len:=2) (v:=704151) (w:=91616) l56P16 (by decide +kernel)

private theorem l56 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.2041 0.978 2 32 18 795767 (by decide +kernel) (by decide +kernel) l56P18
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s35 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 s34 l56

theorem CoupledTwentyC049 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := s35


end Borcea.InnerRadial
