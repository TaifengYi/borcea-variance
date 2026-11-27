import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l10R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨475.5,563⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l10P16 : massPrefix l10R 0.995 3.07 32 16 ≤ 745668 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=745668) (by decide +kernel) (by decide +kernel)

private theorem l10 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,563⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2542 0.986 1 32 16 745668 (by decide +kernel) (by decide +kernel) l10P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l11R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨563,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l11P15 : massPrefix l11R 0.996 3.16 32 15 ≤ 696019 :=
  mass_block_step (off:=0) (len:=15) (v:=0) (w:=696019) (by decide +kernel) (by decide +kernel)

private theorem l11 : MassCovered ⟨⟨0.14,0.15⟩,⟨563,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.3039 0.988 1 32 15 696019 (by decide +kernel) (by decide +kernel) l11P15
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l12R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨563,607⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l12P16 : massPrefix l12R 0.996 3.16 64 16 ≤ 309162 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=309162) (by decide +kernel) (by decide +kernel)

private theorem l12P32 : massPrefix l12R 0.996 3.16 64 32 ≤ 734203 :=
  mass_block_step (off:=16) (len:=16) (v:=309162) (w:=425041) l12P16 (by decide +kernel)

private theorem l12P33 : massPrefix l12R 0.996 3.16 64 33 ≤ 756409 :=
  mass_block_step (off:=32) (len:=1) (v:=734203) (w:=22206) l12P32 (by decide +kernel)

private theorem l12 : MassCovered ⟨⟨0.15,0.16⟩,⟨563,607⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.2435 0.99 1 64 33 756409 (by decide +kernel) (by decide +kernel) l12P33
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l13R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨607,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l13P16 : massPrefix l13R 0.996 3.19 128 16 ≤ 103194 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=103194) (by decide +kernel) (by decide +kernel)

private theorem l13P32 : massPrefix l13R 0.996 3.19 128 32 ≤ 316781 :=
  mass_block_step (off:=16) (len:=16) (v:=103194) (w:=213587) l13P16 (by decide +kernel)

private theorem l13P48 : massPrefix l13R 0.996 3.19 128 48 ≤ 539286 :=
  mass_block_step (off:=32) (len:=16) (v:=316781) (w:=222505) l13P32 (by decide +kernel)

private theorem l13P64 : massPrefix l13R 0.996 3.19 128 64 ≤ 731719 :=
  mass_block_step (off:=48) (len:=16) (v:=539286) (w:=192433) l13P48 (by decide +kernel)

private theorem l13P75 : massPrefix l13R 0.996 3.19 128 75 ≤ 845690 :=
  mass_block_step (off:=64) (len:=11) (v:=731719) (w:=113971) l13P64 (by decide +kernel)

private theorem l13 : MassCovered ⟨⟨0.15,0.16⟩,⟨607,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.19 0.1542 0.99 1 128 75 845690 (by decide +kernel) (by decide +kernel) l13P75
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s7 : MassCovered ⟨⟨0.15,0.16⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 607 l12 l13

private abbrev l14R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨563,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l14P8 : massPrefix l14R 0.996 3.16 16 8 ≤ 670036 :=
  mass_block_step (off:=0) (len:=8) (v:=0) (w:=670036) (by decide +kernel) (by decide +kernel)

private theorem l14 : MassCovered ⟨⟨0.15,0.16⟩,⟨563,650.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.3299 0.986 1 16 8 670036 (by decide +kernel) (by decide +kernel) l14P8
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s8 : MassCovered ⟨⟨0.15,0.16⟩,⟨563,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.3125 s7 l14

private theorem s9 : MassCovered ⟨⟨0.14,0.16⟩,⟨563,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.15 l11 s8

private theorem s10 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 563 l10 s9

theorem EarlySmallC008 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s10




private abbrev l15R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l15P11 : massPrefix l15R 0.983 3.07 16 11 ≤ 699804 :=
  mass_block_step (off:=0) (len:=11) (v:=0) (w:=699804) (by decide +kernel) (by decide +kernel)

private theorem l15 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.3001 0.978 4 16 11 699804 (by decide +kernel) (by decide +kernel) l15P11
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem EarlySmallC009 : MassCovered ⟨⟨0.14,0.16⟩,⟨475.5,650.5⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ := l15




private abbrev l16R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ 0.987).row

private theorem l16P16 : massPrefix l16R 0.987 4.52 128 16 ≤ 123343 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=123343) (by decide +kernel) (by decide +kernel)

private theorem l16P32 : massPrefix l16R 0.987 4.52 128 32 ≤ 354582 :=
  mass_block_step (off:=16) (len:=16) (v:=123343) (w:=231239) l16P16 (by decide +kernel)

private theorem l16P48 : massPrefix l16R 0.987 4.52 128 48 ≤ 577865 :=
  mass_block_step (off:=32) (len:=16) (v:=354582) (w:=223283) l16P32 (by decide +kernel)

private theorem l16P64 : massPrefix l16R 0.987 4.52 128 64 ≤ 775101 :=
  mass_block_step (off:=48) (len:=16) (v:=577865) (w:=197236) l16P48 (by decide +kernel)

private theorem l16P69 : massPrefix l16R 0.987 4.52 128 69 ≤ 830113 :=
  mass_block_step (off:=64) (len:=5) (v:=775101) (w:=55012) l16P64 (by decide +kernel)

private theorem l16 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.987 4.52 0.1698 0.99 4 128 69 830113 (by decide +kernel) (by decide +kernel) l16P69
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l17R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.993).row

private theorem l17P16 : massPrefix l17R 0.993 3.89 32 16 ≤ 788788 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=788788) (by decide +kernel) (by decide +kernel)

private theorem l17 : MassCovered ⟨⟨0.14,0.15⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.993 3.89 0.2111 0.991 2 32 16 788788 (by decide +kernel) (by decide +kernel) l17P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l18R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.993).row

private theorem l18P16 : massPrefix l18R 0.993 3.89 128 16 ≤ 123326 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=123326) (by decide +kernel) (by decide +kernel)

private theorem l18P32 : massPrefix l18R 0.993 3.89 128 32 ≤ 354481 :=
  mass_block_step (off:=16) (len:=16) (v:=123326) (w:=231155) l18P16 (by decide +kernel)

private theorem l18P48 : massPrefix l18R 0.993 3.89 128 48 ≤ 577227 :=
  mass_block_step (off:=32) (len:=16) (v:=354481) (w:=222746) l18P32 (by decide +kernel)

private theorem l18P64 : massPrefix l18R 0.993 3.89 128 64 ≤ 764810 :=
  mass_block_step (off:=48) (len:=16) (v:=577227) (w:=187583) l18P48 (by decide +kernel)

private theorem l18P75 : massPrefix l18R 0.993 3.89 128 75 ≤ 873092 :=
  mass_block_step (off:=64) (len:=11) (v:=764810) (w:=108282) l18P64 (by decide +kernel)

private theorem l18 : MassCovered ⟨⟨0.15,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.993 3.89 0.1268 0.99 2 128 75 873092 (by decide +kernel) (by decide +kernel) l18P75
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s11 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.15 l17 l18

private theorem s12 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l16 s11

theorem EarlySmallC014 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ := s12


end Borcea.InnerRadial
