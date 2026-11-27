import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l0R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.458333⟩,⟨0,0.0009⟩⟩ 0.972).row

private theorem l0P3 : massPrefix l0R 0.972 9.81 8 3 ≤ 825852 :=
  mass_block_step (off:=0) (len:=3) (v:=0) (w:=825852) (by decide +kernel) (by decide +kernel)

private theorem l0 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.458333⟩,⟨0,0.0009⟩⟩ :=
  MassCovered.row _ 0.972 9.81 0.174 0.986 1000 8 3 825852 (by decide +kernel) (by decide +kernel) l0P3
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l1R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨300,650.5⟩,⟨(1/6),0.458333⟩,⟨0.0009,0.03⟩⟩ 0.972).row

private theorem l1P3 : massPrefix l1R 0.972 6.33 8 3 ≤ 683054 :=
  mass_block_step (off:=0) (len:=3) (v:=0) (w:=683054) (by decide +kernel) (by decide +kernel)

private theorem l1 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,650.5⟩,⟨(1/6),0.458333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.972 6.33 0.3168 0.986 8 8 3 683054 (by decide +kernel) (by decide +kernel) l1P3
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l2R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.0009,0.03⟩⟩ 0.975).row

private theorem l2P16 : massPrefix l2R 0.975 6.72 64 16 ≤ 389162 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=389162) (by decide +kernel) (by decide +kernel)

private theorem l2P32 : massPrefix l2R 0.975 6.72 64 32 ≤ 798853 :=
  mass_block_step (off:=16) (len:=16) (v:=389162) (w:=409691) l2P16 (by decide +kernel)

private theorem l2P41 : massPrefix l2R 0.975 6.72 64 41 ≤ 918559 :=
  mass_block_step (off:=32) (len:=9) (v:=798853) (w:=119706) l2P32 (by decide +kernel)

private theorem l2 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.975 6.72 0.0813 0.986 8 64 41 918559 (by decide +kernel) (by decide +kernel) l2P41
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s0 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.458333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .degree 650.5 l1 l2

private theorem s1 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.458333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .det 0.0009 l0 s0

private abbrev l3R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0,0.03⟩⟩ 0.956).row

private theorem l3P7 : massPrefix l3R 0.956 6.33 8 7 ≤ 772635 :=
  mass_block_step (off:=0) (len:=7) (v:=0) (w:=772635) (by decide +kernel) (by decide +kernel)

private theorem l3 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨0.458333,0.75⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.956 6.33 0.2273 0.978 1000 8 7 772635 (by decide +kernel) (by decide +kernel) l3P7
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private theorem s2 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .ratio 0.458333 s1 l3

theorem EarlySmallC001 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,1001⟩,⟨(1/6),0.75⟩,⟨0,0.03⟩⟩ := s2




private theorem l4 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,388⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.checked _ (valid_small_mass _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem l5 : MassCovered ⟨⟨0.14,0.16⟩,⟨388,432⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.checked _ (valid_small_mass _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

private theorem l6 : MassCovered ⟨⟨0.14,0.15⟩,⟨432,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.checked _ (valid_small_mass _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

private abbrev l7R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨432,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ 0.981).row

private theorem l7P16 : massPrefix l7R 0.981 3.02 64 16 ≤ 266853 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=266853) (by decide +kernel) (by decide +kernel)

private theorem l7P30 : massPrefix l7R 0.981 3.02 64 30 ≤ 643086 :=
  mass_block_step (off:=16) (len:=14) (v:=266853) (w:=376233) l7P16 (by decide +kernel)

private theorem l7 : MassCovered ⟨⟨0.15,0.16⟩,⟨432,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.981 3.02 0.3568 0.978 4 64 30 643086 (by decide +kernel) (by decide +kernel) l7P30
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s3 : MassCovered ⟨⟨0.14,0.16⟩,⟨432,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .radius 0.15 l6 l7

private theorem s4 : MassCovered ⟨⟨0.14,0.16⟩,⟨388,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 432 l5 s3

private theorem s5 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 388 l4 s4

theorem EarlySmallC004 : MassCovered ⟨⟨0.14,0.16⟩,⟨300,475.5⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := s5




private abbrev l8R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ 0.983).row

private theorem l8P8 : massPrefix l8R 0.983 4.37 16 8 ≤ 822907 :=
  mass_block_step (off:=0) (len:=8) (v:=0) (w:=822907) (by decide +kernel) (by decide +kernel)

private theorem l8 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.983 4.37 0.177 0.986 4 16 8 822907 (by decide +kernel) (by decide +kernel) l8P8
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l9R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l9P16 : massPrefix l9R 0.991 3.73 32 16 ≤ 776026 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=776026) (by decide +kernel) (by decide +kernel)

private theorem l9P17 : massPrefix l9R 0.991 3.73 32 17 ≤ 825897 :=
  mass_block_step (off:=16) (len:=1) (v:=776026) (w:=49871) l9P16 (by decide +kernel)

private theorem l9 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.174 0.986 2 32 17 825897 (by decide +kernel) (by decide +kernel) l9P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.015 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s6 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l8 l9

theorem EarlySmallC007 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := s6


end Borcea.InnerRadial
