import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l30R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l30P16 : massPrefix l30R 0.987 3.89 32 16 ≤ 636816 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=636816) (by decide +kernel) (by decide +kernel)

private theorem l30P23 : massPrefix l30R 0.987 3.89 32 23 ≤ 852972 :=
  mass_block_step (off:=16) (len:=7) (v:=636816) (w:=216156) l30P16 (by decide +kernel)

private theorem l30 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.987 3.89 0.1469 0.986 4 32 23 852972 (by decide +kernel) (by decide +kernel) l30P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l31R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l31P16 : massPrefix l31R 0.996 3.23 64 16 ≤ 273633 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=273633) (by decide +kernel) (by decide +kernel)

private theorem l31P32 : massPrefix l31R 0.996 3.23 64 32 ≤ 618824 :=
  mass_block_step (off:=16) (len:=16) (v:=273633) (w:=345191) l31P16 (by decide +kernel)

private theorem l31P42 : massPrefix l31R 0.996 3.23 64 42 ≤ 805711 :=
  mass_block_step (off:=32) (len:=10) (v:=618824) (w:=186887) l31P32 (by decide +kernel)

private theorem l31 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.1942 0.986 1 64 42 805711 (by decide +kernel) (by decide +kernel) l31P42
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l32R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨826,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l32P16 : massPrefix l32R 0.997 3.35 64 16 ≤ 285450 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=285450) (by decide +kernel) (by decide +kernel)

private theorem l32P32 : massPrefix l32R 0.997 3.35 64 32 ≤ 614749 :=
  mass_block_step (off:=16) (len:=16) (v:=285450) (w:=329299) l32P16 (by decide +kernel)

private theorem l32P46 : massPrefix l32R 0.997 3.35 64 46 ≤ 857813 :=
  mass_block_step (off:=32) (len:=14) (v:=614749) (w:=243064) l32P32 (by decide +kernel)

private theorem l32 : MassCovered ⟨⟨0.14,0.16⟩,⟨826,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.997 3.35 0.1421 0.986 1 64 46 857813 (by decide +kernel) (by decide +kernel) l32P46
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.1 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s21 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 826 l31 l32

private theorem s22 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l30 s21

theorem EarlySmallC019 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ := s22




private abbrev l33R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l33P13 : massPrefix l33R 0.987 3.23 16 13 ≤ 823101 :=
  mass_block_step (off:=0) (len:=13) (v:=0) (w:=823101) (by decide +kernel) (by decide +kernel)

private theorem l33 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.1768 0.978 4 16 13 823101 (by decide +kernel) (by decide +kernel) l33P13
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.012 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem EarlySmallC020 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ := l33


end Borcea.InnerRadial
