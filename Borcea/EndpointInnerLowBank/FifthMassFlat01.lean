import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l9R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.3125,0.458333⟩,⟨0,0.03⟩⟩ 0.956).row

private theorem l9P14 : massPrefix l9R 0.956 6.33 16 14 ≤ 849396 :=
  mass_block_step (off:=0) (len:=14) (v:=0) (w:=849396) (by decide +kernel) (by decide +kernel)

private theorem l9 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.3125,0.458333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.956 6.33 0.1505 0.978 1000 16 14 849396 (by decide +kernel) (by decide +kernel) l9P14
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem FifthMassRootC008 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.3125,0.458333⟩,⟨0,0.03⟩⟩ := l9




private abbrev l10R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0,0.03⟩⟩ 0.931).row

private theorem l10P7 : massPrefix l10R 0.931 6.33 8 7 ≤ 909446 :=
  mass_block_step (off:=0) (len:=7) (v:=0) (w:=909446) (by decide +kernel) (by decide +kernel)

private theorem l10 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.931 6.33 0.0905 0.965 1000 8 7 909446 (by decide +kernel) (by decide +kernel) l10P7
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem FifthMassRootC009 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0,0.03⟩⟩ := l10




private abbrev l11R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l11P16 : massPrefix l11R 0.973 3.5 32 16 ≤ 720072 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=720072) (by decide +kernel) (by decide +kernel)

private theorem l11P17 : massPrefix l11R 0.973 3.5 32 17 ≤ 770941 :=
  mass_block_step (off:=16) (len:=1) (v:=720072) (w:=50869) l11P16 (by decide +kernel)

private theorem l11 : MassCovered ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.229 0.982 4 32 17 770941 (by decide +kernel) (by decide +kernel) l11P17
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.split _ _ _ (.radial ⟨0.25,0.3125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.3125,0.375⟩ 0.015 (by decide +kernel))) (.radial ⟨0.375,0.5⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l12R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ 0.973).row

private theorem l12P15 : massPrefix l12R 0.973 4.14 32 15 ≤ 718383 :=
  mass_block_step (off:=0) (len:=15) (v:=0) (w:=718383) (by decide +kernel) (by decide +kernel)

private theorem l12 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.973 4.14 0.2815 0.984 4 32 15 718383 (by decide +kernel) (by decide +kernel) l12P15
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.25,0.375⟩ 0.012 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l13R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l13P16 : massPrefix l13R 0.986 3.5 32 16 ≤ 769245 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=769245) (by decide +kernel) (by decide +kernel)

private theorem l13P17 : massPrefix l13R 0.986 3.5 32 17 ≤ 819847 :=
  mass_block_step (off:=16) (len:=1) (v:=769245) (w:=50602) l13P16 (by decide +kernel)

private theorem l13 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1801 0.984 2 32 17 819847 (by decide +kernel) (by decide +kernel) l13P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s6 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l12 l13

private abbrev l14R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l14P16 : massPrefix l14R 0.973 3.5 32 16 ≤ 624221 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=624221) (by decide +kernel) (by decide +kernel)

private theorem l14P18 : massPrefix l14R 0.973 3.5 32 18 ≤ 706842 :=
  mass_block_step (off:=16) (len:=2) (v:=624221) (w:=82621) l14P16 (by decide +kernel)

private theorem l14 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.2931 0.978 4 32 18 706842 (by decide +kernel) (by decide +kernel) l14P18
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.25,0.375⟩ 0.015 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s7 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,388⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.3125 s6 l14

private theorem s8 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,388⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.18 l11 s7

theorem FifthMassRootC015 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,388⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := s8




private abbrev l15R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ 0.979).row

private theorem l15P7 : massPrefix l15R 0.979 4.27 16 7 ≤ 699156 :=
  mass_block_step (off:=0) (len:=7) (v:=0) (w:=699156) (by decide +kernel) (by decide +kernel)

private theorem l15 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.979 4.27 0.3007 0.982 4 16 7 699156 (by decide +kernel) (by decide +kernel) l15P7
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l16R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l16P16 : massPrefix l16R 0.989 3.63 32 16 ≤ 764245 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=764245) (by decide +kernel) (by decide +kernel)

private theorem l16P17 : massPrefix l16R 0.989 3.63 32 17 ≤ 814335 :=
  mass_block_step (off:=16) (len:=1) (v:=764245) (w:=50090) l16P16 (by decide +kernel)

private theorem l16 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.1856 0.982 2 32 17 814335 (by decide +kernel) (by decide +kernel) l16P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s9 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l15 l16

theorem FifthMassRootC017 : MassCovered ⟨⟨0.16,0.18⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := s9


end Borcea.InnerRadial
