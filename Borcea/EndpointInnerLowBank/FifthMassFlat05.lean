import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l40R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨344,366⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l40P16 : massPrefix l40R 0.994 2.91 64 16 ≤ 299727 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=299727) (by decide +kernel) (by decide +kernel)

private theorem l40P32 : massPrefix l40R 0.994 2.91 64 32 ≤ 731151 :=
  mass_block_step (off:=16) (len:=16) (v:=299727) (w:=431424) l40P16 (by decide +kernel)

private theorem l40P36 : massPrefix l40R 0.994 2.91 64 36 ≤ 820630 :=
  mass_block_step (off:=32) (len:=4) (v:=731151) (w:=89479) l40P32 (by decide +kernel)

private theorem l40 : MassCovered ⟨⟨0.19,0.2⟩,⟨344,366⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1793 0.988 1 64 36 820630 (by decide +kernel) (by decide +kernel) l40P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l41R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨344,366⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l41P16 : massPrefix l41R 0.994 2.91 32 16 ≤ 685350 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=685350) (by decide +kernel) (by decide +kernel)

private theorem l41 : MassCovered ⟨⟨0.19,0.2⟩,⟨344,366⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.3146 0.984 1 32 16 685350 (by decide +kernel) (by decide +kernel) l41P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s24 : MassCovered ⟨⟨0.19,0.2⟩,⟨344,366⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l40 l41

private abbrev l42R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨(1/6),0.3125⟩,⟨0.515,0.7575⟩⟩ 0.994).row

private theorem l42P16 : massPrefix l42R 0.994 3.22 64 16 ≤ 310251 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=310251) (by decide +kernel) (by decide +kernel)

private theorem l42P32 : massPrefix l42R 0.994 3.22 64 32 ≤ 740364 :=
  mass_block_step (off:=16) (len:=16) (v:=310251) (w:=430113) l42P16 (by decide +kernel)

private theorem l42 : MassCovered ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨(1/6),0.3125⟩,⟨0.515,0.7575⟩⟩ :=
  MassCovered.row _ 0.994 3.22 0.2595 0.984 1 64 32 740364 (by decide +kernel) (by decide +kernel) l42P32
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l43R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨(1/6),0.239583⟩,⟨0.7575,1⟩⟩ 0.994).row

private theorem l43P16 : massPrefix l43R 0.994 2.94 64 16 ≤ 310105 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=310105) (by decide +kernel) (by decide +kernel)

private theorem l43P32 : massPrefix l43R 0.994 2.94 64 32 ≤ 739753 :=
  mass_block_step (off:=16) (len:=16) (v:=310105) (w:=429648) l43P16 (by decide +kernel)

private theorem l43P36 : massPrefix l43R 0.994 2.94 64 36 ≤ 826044 :=
  mass_block_step (off:=32) (len:=4) (v:=739753) (w:=86291) l43P32 (by decide +kernel)

private theorem l43 : MassCovered ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨(1/6),0.239583⟩,⟨0.7575,1⟩⟩ :=
  MassCovered.row _ 0.994 2.94 0.1739 0.988 1 64 36 826044 (by decide +kernel) (by decide +kernel) l43P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l44R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨0.239583,0.3125⟩,⟨0.7575,1⟩⟩ 0.994).row

private theorem l44P16 : massPrefix l44R 0.994 2.94 32 16 ≤ 690879 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=690879) (by decide +kernel) (by decide +kernel)

private theorem l44P19 : massPrefix l44R 0.994 2.94 32 19 ≤ 825958 :=
  mass_block_step (off:=16) (len:=3) (v:=690879) (w:=135079) l44P16 (by decide +kernel)

private theorem l44 : MassCovered ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨0.239583,0.3125⟩,⟨0.7575,1⟩⟩ :=
  MassCovered.row _ 0.994 2.94 0.1739 0.984 1 32 19 825958 (by decide +kernel) (by decide +kernel) l44P19
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s25 : MassCovered ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨(1/6),0.3125⟩,⟨0.7575,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l43 l44

private theorem s26 : MassCovered ⟨⟨0.19,0.2⟩,⟨366,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .det 0.7575 l42 s25

private theorem s27 : MassCovered ⟨⟨0.19,0.2⟩,⟨344,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 366 s24 s26

theorem FifthMassRootC037 : MassCovered ⟨⟨0.19,0.2⟩,⟨344,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s27




private abbrev l45R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l45P8 : massPrefix l45R 0.993 2.84 16 8 ≤ 641609 :=
  mass_block_step (off:=0) (len:=8) (v:=0) (w:=641609) (by decide +kernel) (by decide +kernel)

private theorem l45 : MassCovered ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.3583 0.982 1 16 8 641609 (by decide +kernel) (by decide +kernel) l45P8
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.125 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l46R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l46P16 : massPrefix l46R 0.993 2.84 128 16 ≤ 84915 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=84915) (by decide +kernel) (by decide +kernel)

private theorem l46P32 : massPrefix l46R 0.993 2.84 128 32 ≤ 246440 :=
  mass_block_step (off:=16) (len:=16) (v:=84915) (w:=161525) l46P16 (by decide +kernel)

private theorem l46P48 : massPrefix l46R 0.993 2.84 128 48 ≤ 425494 :=
  mass_block_step (off:=32) (len:=16) (v:=246440) (w:=179054) l46P32 (by decide +kernel)

private theorem l46P64 : massPrefix l46R 0.993 2.84 128 64 ≤ 611021 :=
  mass_block_step (off:=48) (len:=16) (v:=425494) (w:=185527) l46P48 (by decide +kernel)

private theorem l46P77 : massPrefix l46R 0.993 2.84 128 77 ≤ 756361 :=
  mass_block_step (off:=64) (len:=13) (v:=611021) (w:=145340) l46P64 (by decide +kernel)

private theorem l46 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2435 0.978 1 128 77 756361 (by decide +kernel) (by decide +kernel) l46P77
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s28 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.18 l45 l46

theorem FifthMassRootC038 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ := s28


end Borcea.InnerRadial
