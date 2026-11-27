import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l52R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨388,432⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l52P16 : massPrefix l52R 0.994 2.97 128 16 ≤ 98079 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=98079) (by decide +kernel) (by decide +kernel)

private theorem l52P32 : massPrefix l52R 0.994 2.97 128 32 ≤ 306636 :=
  mass_block_step (off:=16) (len:=16) (v:=98079) (w:=208557) l52P16 (by decide +kernel)

private theorem l52P48 : massPrefix l52R 0.994 2.97 128 48 ≤ 530606 :=
  mass_block_step (off:=32) (len:=16) (v:=306636) (w:=223970) l52P32 (by decide +kernel)

private theorem l52P64 : massPrefix l52R 0.994 2.97 128 64 ≤ 730631 :=
  mass_block_step (off:=48) (len:=16) (v:=530606) (w:=200025) l52P48 (by decide +kernel)

private theorem l52P74 : massPrefix l52R 0.994 2.97 128 74 ≤ 838441 :=
  mass_block_step (off:=64) (len:=10) (v:=730631) (w:=107810) l52P64 (by decide +kernel)

private theorem l52 : MassCovered ⟨⟨0.18,0.19⟩,⟨388,432⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1615 0.989 1 128 74 838441 (by decide +kernel) (by decide +kernel) l52P74
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l53R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨432,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l53P16 : massPrefix l53R 0.995 3.02 128 16 ≤ 105692 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=105692) (by decide +kernel) (by decide +kernel)

private theorem l53P32 : massPrefix l53R 0.995 3.02 128 32 ≤ 322794 :=
  mass_block_step (off:=16) (len:=16) (v:=105692) (w:=217102) l53P16 (by decide +kernel)

private theorem l53P48 : massPrefix l53R 0.995 3.02 128 48 ≤ 547529 :=
  mass_block_step (off:=32) (len:=16) (v:=322794) (w:=224735) l53P32 (by decide +kernel)

private theorem l53P64 : massPrefix l53R 0.995 3.02 128 64 ≤ 741172 :=
  mass_block_step (off:=48) (len:=16) (v:=547529) (w:=193643) l53P48 (by decide +kernel)

private theorem l53P70 : massPrefix l53R 0.995 3.02 128 70 ≤ 802724 :=
  mass_block_step (off:=64) (len:=6) (v:=741172) (w:=61552) l53P64 (by decide +kernel)

private theorem l53 : MassCovered ⟨⟨0.18,0.19⟩,⟨432,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.1972 0.989 1 128 70 802724 (by decide +kernel) (by decide +kernel) l53P70
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s33 : MassCovered ⟨⟨0.18,0.19⟩,⟨388,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 l52 l53

private abbrev l54R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨(1/6),0.203125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l54P16 : massPrefix l54R 0.994 2.97 64 16 ≤ 328889 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=328889) (by decide +kernel) (by decide +kernel)

private theorem l54P32 : massPrefix l54R 0.994 2.97 64 32 ≤ 755861 :=
  mass_block_step (off:=16) (len:=16) (v:=328889) (w:=426972) l54P16 (by decide +kernel)

private theorem l54P38 : massPrefix l54R 0.994 2.97 64 38 ≤ 874249 :=
  mass_block_step (off:=32) (len:=6) (v:=755861) (w:=118388) l54P32 (by decide +kernel)

private theorem l54 : MassCovered ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨(1/6),0.203125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1257 0.99 1 64 38 874249 (by decide +kernel) (by decide +kernel) l54P38
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l55R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨0.203125,0.239583⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l55P16 : massPrefix l55R 0.994 2.97 64 16 ≤ 309862 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=309862) (by decide +kernel) (by decide +kernel)

private theorem l55P32 : massPrefix l55R 0.994 2.97 64 32 ≤ 716931 :=
  mass_block_step (off:=16) (len:=16) (v:=309862) (w:=407069) l55P16 (by decide +kernel)

private theorem l55P39 : massPrefix l55R 0.994 2.97 64 39 ≤ 856574 :=
  mass_block_step (off:=32) (len:=7) (v:=716931) (w:=139643) l55P32 (by decide +kernel)

private theorem l55 : MassCovered ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨0.203125,0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1433 0.988 1 64 39 856574 (by decide +kernel) (by decide +kernel) l55P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s34 : MassCovered ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.203125 l54 l55

private abbrev l56R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨432,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l56P16 : massPrefix l56R 0.995 3.02 128 16 ≤ 114258 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=114258) (by decide +kernel) (by decide +kernel)

private theorem l56P32 : massPrefix l56R 0.995 3.02 128 32 ≤ 339918 :=
  mass_block_step (off:=16) (len:=16) (v:=114258) (w:=225660) l56P16 (by decide +kernel)

private theorem l56P48 : massPrefix l56R 0.995 3.02 128 48 ≤ 564959 :=
  mass_block_step (off:=32) (len:=16) (v:=339918) (w:=225041) l56P32 (by decide +kernel)

private theorem l56P64 : massPrefix l56R 0.995 3.02 128 64 ≤ 750644 :=
  mass_block_step (off:=48) (len:=16) (v:=564959) (w:=185685) l56P48 (by decide +kernel)

private theorem l56P80 : massPrefix l56R 0.995 3.02 128 80 ≤ 890520 :=
  mass_block_step (off:=64) (len:=16) (v:=750644) (w:=139876) l56P64 (by decide +kernel)

private theorem l56 : MassCovered ⟨⟨0.19,0.2⟩,⟨432,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.1094 0.988 1 128 80 890520 (by decide +kernel) (by decide +kernel) l56P80
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s35 : MassCovered ⟨⟨0.19,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 s34 l56

private theorem s36 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.19 s33 s35

theorem FifthMassRootC043 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ := s36




private abbrev l57R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨388,432⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l57P16 : massPrefix l57R 0.994 2.97 32 16 ≤ 692270 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=692270) (by decide +kernel) (by decide +kernel)

private theorem l57P17 : massPrefix l57R 0.994 2.97 32 17 ≤ 738589 :=
  mass_block_step (off:=16) (len:=1) (v:=692270) (w:=46319) l57P16 (by decide +kernel)

private theorem l57 : MassCovered ⟨⟨0.18,0.19⟩,⟨388,432⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.2613 0.986 1 32 17 738589 (by decide +kernel) (by decide +kernel) l57P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l58R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l58P16 : massPrefix l58R 0.994 2.97 64 16 ≤ 292107 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=292107) (by decide +kernel) (by decide +kernel)

private theorem l58P32 : massPrefix l58R 0.994 2.97 64 32 ≤ 681013 :=
  mass_block_step (off:=16) (len:=16) (v:=292107) (w:=388906) l58P16 (by decide +kernel)

private theorem l58P39 : massPrefix l58R 0.994 2.97 64 39 ≤ 829053 :=
  mass_block_step (off:=32) (len:=7) (v:=681013) (w:=148040) l58P32 (by decide +kernel)

private theorem l58 : MassCovered ⟨⟨0.19,0.2⟩,⟨388,432⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1709 0.984 1 64 39 829053 (by decide +kernel) (by decide +kernel) l58P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s37 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,432⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.19 l57 l58

private abbrev l59R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l59P16 : massPrefix l59R 0.995 3.02 32 16 ≤ 698751 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=698751) (by decide +kernel) (by decide +kernel)

private theorem l59P19 : massPrefix l59R 0.995 3.02 32 19 ≤ 827423 :=
  mass_block_step (off:=16) (len:=3) (v:=698751) (w:=128672) l59P16 (by decide +kernel)

private theorem l59 : MassCovered ⟨⟨0.18,0.19⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.1725 0.986 1 32 19 827423 (by decide +kernel) (by decide +kernel) l59P19
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l60R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l60P16 : massPrefix l60R 0.995 3.02 32 16 ≤ 703666 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=703666) (by decide +kernel) (by decide +kernel)

private theorem l60P19 : massPrefix l60R 0.995 3.02 32 19 ≤ 822474 :=
  mass_block_step (off:=16) (len:=3) (v:=703666) (w:=118808) l60P16 (by decide +kernel)

private theorem l60 : MassCovered ⟨⟨0.19,0.2⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.1774 0.984 1 32 19 822474 (by decide +kernel) (by decide +kernel) l60P19
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s38 : MassCovered ⟨⟨0.18,0.2⟩,⟨432,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.19 l59 l60

private theorem s39 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 s37 s38

theorem FifthMassRootC044 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ := s39


end Borcea.InnerRadial
