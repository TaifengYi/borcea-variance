import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l100R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.3125,0.385417⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l100P16 : massPrefix l100R 0.987 3.89 32 16 ≤ 610391 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=610391) (by decide +kernel) (by decide +kernel)

private theorem l100P23 : massPrefix l100R 0.987 3.89 32 23 ≤ 818429 :=
  mass_block_step (off:=16) (len:=7) (v:=610391) (w:=208038) l100P16 (by decide +kernel)

private theorem l100 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.3125,0.385417⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.987 3.89 0.1815 0.981 4 32 23 818429 (by decide +kernel) (by decide +kernel) l100P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l101R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.3125,0.385417⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l101P16 : massPrefix l101R 0.996 3.23 32 16 ≤ 607237 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=607237) (by decide +kernel) (by decide +kernel)

private theorem l101P23 : massPrefix l101R 0.996 3.23 32 23 ≤ 816225 :=
  mass_block_step (off:=16) (len:=7) (v:=607237) (w:=208988) l101P16 (by decide +kernel)

private theorem l101 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.3125,0.385417⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.1837 0.981 1 32 23 816225 (by decide +kernel) (by decide +kernel) l101P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s67 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.3125,0.385417⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l100 l101

private abbrev l102R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.385417,0.458333⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l102P16 : massPrefix l102R 0.987 3.23 32 16 ≤ 529386 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=529386) (by decide +kernel) (by decide +kernel)

private theorem l102P25 : massPrefix l102R 0.987 3.23 32 25 ≤ 797571 :=
  mass_block_step (off:=16) (len:=9) (v:=529386) (w:=268185) l102P16 (by decide +kernel)

private theorem l102 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.385417,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.2023 0.978 4 32 25 797571 (by decide +kernel) (by decide +kernel) l102P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s68 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.385417 s67 l102

private abbrev l103R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨826,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l103P16 : massPrefix l103R 0.99 3.35 32 16 ≤ 546252 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=546252) (by decide +kernel) (by decide +kernel)

private theorem l103P26 : massPrefix l103R 0.99 3.35 32 26 ≤ 841457 :=
  mass_block_step (off:=16) (len:=10) (v:=546252) (w:=295205) l103P16 (by decide +kernel)

private theorem l103 : MassCovered ⟨⟨0.18,0.2⟩,⟨826,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.99 3.35 0.1584 0.978 4 32 26 841457 (by decide +kernel) (by decide +kernel) l103P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.05 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s69 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 826 s68 l103

theorem FifthMassRootC067 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ := s69




private abbrev l104R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨0.458333,0.75⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l104P16 : massPrefix l104R 0.973 3.5 32 16 ≤ 477314 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=477314) (by decide +kernel) (by decide +kernel)

private theorem l104P27 : massPrefix l104R 0.973 3.5 32 27 ≤ 732623 :=
  mass_block_step (off:=16) (len:=11) (v:=477314) (w:=255309) l104P16 (by decide +kernel)

private theorem l104 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨0.458333,0.75⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.2673 0.965 4 32 27 732623 (by decide +kernel) (by decide +kernel) l104P27
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l105R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨300,475.5⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l105P16 : massPrefix l105R 0.993 2.84 32 16 ≤ 487226 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=487226) (by decide +kernel) (by decide +kernel)

private theorem l105P23 : massPrefix l105R 0.993 2.84 32 23 ≤ 701786 :=
  mass_block_step (off:=16) (len:=7) (v:=487226) (w:=214560) l105P16 (by decide +kernel)

private theorem l105 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,475.5⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2981 0.965 1 32 23 701786 (by decide +kernel) (by decide +kernel) l105P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l106R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l106P16 : massPrefix l106R 0.995 3.07 32 16 ≤ 491061 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=491061) (by decide +kernel) (by decide +kernel)

private theorem l106P25 : massPrefix l106R 0.995 3.07 32 25 ≤ 741499 :=
  mass_block_step (off:=16) (len:=9) (v:=491061) (w:=250438) l106P16 (by decide +kernel)

private theorem l106 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2584 0.965 1 32 25 741499 (by decide +kernel) (by decide +kernel) l106P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s70 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 475.5 l105 l106

private theorem s71 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l104 s70

private abbrev l107R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l107P16 : massPrefix l107R 0.987 3.23 32 16 ≤ 482076 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=482076) (by decide +kernel) (by decide +kernel)

private theorem l107P27 : massPrefix l107R 0.987 3.23 32 27 ≤ 755392 :=
  mass_block_step (off:=16) (len:=11) (v:=482076) (w:=273316) l107P16 (by decide +kernel)

private theorem l107 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.2445 0.965 4 32 27 755392 (by decide +kernel) (by decide +kernel) l107P27
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.05 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s72 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 650.5 s71 l107

theorem FifthMassRootC068 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ := s72


end Borcea.InnerRadial
