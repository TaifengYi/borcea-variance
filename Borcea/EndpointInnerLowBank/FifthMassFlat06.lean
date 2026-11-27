import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l47R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨388,432⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l47P15 : massPrefix l47R 0.994 2.97 32 15 ≤ 690800 :=
  mass_block_step (off:=0) (len:=15) (v:=0) (w:=690800) (by decide +kernel) (by decide +kernel)

private theorem l47 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,432⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.3091 0.987 1 32 15 690800 (by decide +kernel) (by decide +kernel) l47P15
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l48R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.17⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l48P7 : massPrefix l48R 0.995 3.02 16 7 ≤ 666611 :=
  mass_block_step (off:=0) (len:=7) (v:=0) (w:=666611) (by decide +kernel) (by decide +kernel)

private theorem l48 : MassCovered ⟨⟨0.16,0.17⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.3333 0.989 1 16 7 666611 (by decide +kernel) (by decide +kernel) l48P7
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l49R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨432,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l49P16 : massPrefix l49R 0.995 3.02 64 16 ≤ 308166 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=308166) (by decide +kernel) (by decide +kernel)

private theorem l49P32 : massPrefix l49R 0.995 3.02 64 32 ≤ 736806 :=
  mass_block_step (off:=16) (len:=16) (v:=308166) (w:=428640) l49P16 (by decide +kernel)

private theorem l49P36 : massPrefix l49R 0.995 3.02 64 36 ≤ 824707 :=
  mass_block_step (off:=32) (len:=4) (v:=736806) (w:=87901) l49P32 (by decide +kernel)

private theorem l49 : MassCovered ⟨⟨0.17,0.18⟩,⟨432,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.1752 0.99 1 64 36 824707 (by decide +kernel) (by decide +kernel) l49P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l50R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l50P16 : massPrefix l50R 0.995 3.02 32 16 ≤ 688670 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=688670) (by decide +kernel) (by decide +kernel)

private theorem l50P17 : massPrefix l50R 0.995 3.02 32 17 ≤ 734782 :=
  mass_block_step (off:=16) (len:=1) (v:=688670) (w:=46112) l50P16 (by decide +kernel)

private theorem l50 : MassCovered ⟨⟨0.17,0.18⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.2651 0.987 1 32 17 734782 (by decide +kernel) (by decide +kernel) l50P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s29 : MassCovered ⟨⟨0.17,0.18⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l49 l50

private theorem s30 : MassCovered ⟨⟨0.16,0.18⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.17 l48 s29

private theorem s31 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 l47 s30

private abbrev l51R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l51P16 : massPrefix l51R 0.994 2.97 32 16 ≤ 632105 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=632105) (by decide +kernel) (by decide +kernel)

private theorem l51P18 : massPrefix l51R 0.994 2.97 32 18 ≤ 723793 :=
  mass_block_step (off:=16) (len:=2) (v:=632105) (w:=91688) l51P16 (by decide +kernel)

private theorem l51 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.2761 0.982 1 32 18 723793 (by decide +kernel) (by decide +kernel) l51P18
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s32 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.3125 s31 l51

theorem FifthMassRootC040 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s32


end Borcea.InnerRadial
