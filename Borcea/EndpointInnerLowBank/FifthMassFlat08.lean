import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l61R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨388,432⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l61P16 : massPrefix l61R 0.994 2.97 64 16 ≤ 259979 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=259979) (by decide +kernel) (by decide +kernel)

private theorem l61P32 : massPrefix l61R 0.994 2.97 64 32 ≤ 625315 :=
  mass_block_step (off:=16) (len:=16) (v:=259979) (w:=365336) l61P16 (by decide +kernel)

private theorem l61P37 : massPrefix l61R 0.994 2.97 64 37 ≤ 736938 :=
  mass_block_step (off:=32) (len:=5) (v:=625315) (w:=111623) l61P32 (by decide +kernel)

private theorem l61 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,432⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.263 0.978 1 64 37 736938 (by decide +kernel) (by decide +kernel) l61P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l62R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨432,475.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l62P16 : massPrefix l62R 0.995 3.02 256 16 ≤ 29615 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=29615) (by decide +kernel) (by decide +kernel)

private theorem l62P32 : massPrefix l62R 0.995 3.02 256 32 ≤ 95263 :=
  mass_block_step (off:=16) (len:=16) (v:=29615) (w:=65648) l62P16 (by decide +kernel)

private theorem l62P48 : massPrefix l62R 0.995 3.02 256 48 ≤ 175333 :=
  mass_block_step (off:=32) (len:=16) (v:=95263) (w:=80070) l62P32 (by decide +kernel)

private theorem l62P64 : massPrefix l62R 0.995 3.02 256 64 ≤ 259795 :=
  mass_block_step (off:=48) (len:=16) (v:=175333) (w:=84462) l62P48 (by decide +kernel)

private theorem l62P80 : massPrefix l62R 0.995 3.02 256 80 ≤ 347085 :=
  mass_block_step (off:=64) (len:=16) (v:=259795) (w:=87290) l62P64 (by decide +kernel)

private theorem l62P96 : massPrefix l62R 0.995 3.02 256 96 ≤ 435630 :=
  mass_block_step (off:=80) (len:=16) (v:=347085) (w:=88545) l62P80 (by decide +kernel)

private theorem l62P112 : massPrefix l62R 0.995 3.02 256 112 ≤ 523645 :=
  mass_block_step (off:=96) (len:=16) (v:=435630) (w:=88015) l62P96 (by decide +kernel)

private theorem l62P128 : massPrefix l62R 0.995 3.02 256 128 ≤ 610124 :=
  mass_block_step (off:=112) (len:=16) (v:=523645) (w:=86479) l62P112 (by decide +kernel)

private theorem l62P144 : massPrefix l62R 0.995 3.02 256 144 ≤ 694640 :=
  mass_block_step (off:=128) (len:=16) (v:=610124) (w:=84516) l62P128 (by decide +kernel)

private theorem l62P159 : massPrefix l62R 0.995 3.02 256 159 ≤ 771034 :=
  mass_block_step (off:=144) (len:=15) (v:=694640) (w:=76394) l62P144 (by decide +kernel)

private theorem l62 : MassCovered ⟨⟨0.18,0.2⟩,⟨432,475.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.2289 0.978 1 256 159 771034 (by decide +kernel) (by decide +kernel) l62P159
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s40 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 l61 l62

theorem FifthMassRootC045 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ := s40




private abbrev l63R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.17⟩,⟨475.5,519.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l63P16 : massPrefix l63R 0.995 3.07 64 16 ≤ 303424 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=303424) (by decide +kernel) (by decide +kernel)

private theorem l63P32 : massPrefix l63R 0.995 3.07 64 32 ≤ 731307 :=
  mass_block_step (off:=16) (len:=16) (v:=303424) (w:=427883) l63P16 (by decide +kernel)

private theorem l63 : MassCovered ⟨⟨0.16,0.17⟩,⟨475.5,519.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2686 0.989 1 64 32 731307 (by decide +kernel) (by decide +kernel) l63P32
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l64R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.165⟩,⟨519.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l64P16 : massPrefix l64R 0.996 3.12 32 16 ≤ 751313 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=751313) (by decide +kernel) (by decide +kernel)

private theorem l64 : MassCovered ⟨⟨0.16,0.165⟩,⟨519.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.12 0.2486 0.99 1 32 16 751313 (by decide +kernel) (by decide +kernel) l64P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l65R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.165,0.17⟩,⟨519.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l65P16 : massPrefix l65R 0.996 3.12 64 16 ≤ 317531 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=317531) (by decide +kernel) (by decide +kernel)

private theorem l65P32 : massPrefix l65R 0.996 3.12 64 32 ≤ 738098 :=
  mass_block_step (off:=16) (len:=16) (v:=317531) (w:=420567) l65P16 (by decide +kernel)

private theorem l65P37 : massPrefix l65R 0.996 3.12 64 37 ≤ 841020 :=
  mass_block_step (off:=32) (len:=5) (v:=738098) (w:=102922) l65P32 (by decide +kernel)

private theorem l65 : MassCovered ⟨⟨0.165,0.17⟩,⟨519.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.12 0.1589 0.989 1 64 37 841020 (by decide +kernel) (by decide +kernel) l65P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s41 : MassCovered ⟨⟨0.16,0.17⟩,⟨519.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.165 l64 l65

private theorem s42 : MassCovered ⟨⟨0.16,0.17⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 519.5 l63 s41

theorem FifthMassRootC050 : MassCovered ⟨⟨0.16,0.17⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s42




private abbrev l66R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨475.5,519.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l66P16 : massPrefix l66R 0.995 3.07 64 16 ≤ 323672 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=323672) (by decide +kernel) (by decide +kernel)

private theorem l66P32 : massPrefix l66R 0.995 3.07 64 32 ≤ 748178 :=
  mass_block_step (off:=16) (len:=16) (v:=323672) (w:=424506) l66P16 (by decide +kernel)

private theorem l66P36 : massPrefix l66R 0.995 3.07 64 36 ≤ 830888 :=
  mass_block_step (off:=32) (len:=4) (v:=748178) (w:=82710) l66P32 (by decide +kernel)

private theorem l66 : MassCovered ⟨⟨0.17,0.18⟩,⟨475.5,519.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.169 0.99 1 64 36 830888 (by decide +kernel) (by decide +kernel) l66P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l67R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨519.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l67P16 : massPrefix l67R 0.996 3.12 64 16 ≤ 337450 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=337450) (by decide +kernel) (by decide +kernel)

private theorem l67P32 : massPrefix l67R 0.996 3.12 64 32 ≤ 755133 :=
  mass_block_step (off:=16) (len:=16) (v:=337450) (w:=417683) l67P16 (by decide +kernel)

private theorem l67P39 : massPrefix l67R 0.996 3.12 64 39 ≤ 883963 :=
  mass_block_step (off:=32) (len:=7) (v:=755133) (w:=128830) l67P32 (by decide +kernel)

private theorem l67 : MassCovered ⟨⟨0.17,0.18⟩,⟨519.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.12 0.1159 0.99 1 64 39 883963 (by decide +kernel) (by decide +kernel) l67P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s43 : MassCovered ⟨⟨0.17,0.18⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 519.5 l66 l67

private abbrev l68R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l68P16 : massPrefix l68R 0.995 3.07 64 16 ≤ 297757 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=297757) (by decide +kernel) (by decide +kernel)

private theorem l68P32 : massPrefix l68R 0.995 3.07 64 32 ≤ 684536 :=
  mass_block_step (off:=16) (len:=16) (v:=297757) (w:=386779) l68P16 (by decide +kernel)

private theorem l68P39 : massPrefix l68R 0.995 3.07 64 39 ≤ 831953 :=
  mass_block_step (off:=32) (len:=7) (v:=684536) (w:=147417) l68P32 (by decide +kernel)

private theorem l68 : MassCovered ⟨⟨0.17,0.18⟩,⟨475.5,563⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.168 0.987 1 64 39 831953 (by decide +kernel) (by decide +kernel) l68P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s44 : MassCovered ⟨⟨0.17,0.18⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s43 l68

theorem FifthMassRootC051 : MassCovered ⟨⟨0.17,0.18⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s44


end Borcea.InnerRadial
