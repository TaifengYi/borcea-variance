import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l17R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ 0.979).row

private theorem l17P16 : massPrefix l17R 0.979 4.27 256 16 ≤ 32644 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=32644) (by decide +kernel) (by decide +kernel)

private theorem l17P32 : massPrefix l17R 0.979 4.27 256 32 ≤ 113526 :=
  mass_block_step (off:=16) (len:=16) (v:=32644) (w:=80882) l17P16 (by decide +kernel)

private theorem l17P48 : massPrefix l17R 0.979 4.27 256 48 ≤ 220856 :=
  mass_block_step (off:=32) (len:=16) (v:=113526) (w:=107330) l17P32 (by decide +kernel)

private theorem l17P64 : massPrefix l17R 0.979 4.27 256 64 ≤ 337764 :=
  mass_block_step (off:=48) (len:=16) (v:=220856) (w:=116908) l17P48 (by decide +kernel)

private theorem l17P80 : massPrefix l17R 0.979 4.27 256 80 ≤ 452671 :=
  mass_block_step (off:=64) (len:=16) (v:=337764) (w:=114907) l17P64 (by decide +kernel)

private theorem l17P96 : massPrefix l17R 0.979 4.27 256 96 ≤ 562655 :=
  mass_block_step (off:=80) (len:=16) (v:=452671) (w:=109984) l17P80 (by decide +kernel)

private theorem l17P112 : massPrefix l17R 0.979 4.27 256 112 ≤ 667329 :=
  mass_block_step (off:=96) (len:=16) (v:=562655) (w:=104674) l17P96 (by decide +kernel)

private theorem l17P128 : massPrefix l17R 0.979 4.27 256 128 ≤ 763749 :=
  mass_block_step (off:=112) (len:=16) (v:=667329) (w:=96420) l17P112 (by decide +kernel)

private theorem l17P144 : massPrefix l17R 0.979 4.27 256 144 ≤ 855012 :=
  mass_block_step (off:=128) (len:=16) (v:=763749) (w:=91263) l17P128 (by decide +kernel)

private theorem l17 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.979 4.27 0.1449 0.984 4 256 144 855012 (by decide +kernel) (by decide +kernel) l17P144
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l18R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.03,0.2725⟩⟩ 0.979).row

private theorem l18P9 : massPrefix l18R 0.979 4.27 16 9 ≤ 755382 :=
  mass_block_step (off:=0) (len:=9) (v:=0) (w:=755382) (by decide +kernel) (by decide +kernel)

private theorem l18 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.979 4.27 0.2445 0.978 4 16 9 755382 (by decide +kernel) (by decide +kernel) l18P9
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s10 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.3125 l17 l18

theorem FifthMassRootC019 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ := s10




private abbrev l19R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨388,432⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l19P16 : massPrefix l19R 0.989 3.63 64 16 ≤ 329208 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=329208) (by decide +kernel) (by decide +kernel)

private theorem l19P32 : massPrefix l19R 0.989 3.63 64 32 ≤ 763555 :=
  mass_block_step (off:=16) (len:=16) (v:=329208) (w:=434347) l19P16 (by decide +kernel)

private theorem l19 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,432⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.2363 0.984 2 64 32 763555 (by decide +kernel) (by decide +kernel) l19P32
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l20R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.99).row

private theorem l20P16 : massPrefix l20R 0.99 3.69 32 16 ≤ 777652 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=777652) (by decide +kernel) (by decide +kernel)

private theorem l20 : MassCovered ⟨⟨0.18,0.19⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.99 3.69 0.2222 0.986 2 32 16 777652 (by decide +kernel) (by decide +kernel) l20P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l21R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.99).row

private theorem l21P16 : massPrefix l21R 0.99 3.69 64 16 ≤ 345564 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=345564) (by decide +kernel) (by decide +kernel)

private theorem l21P32 : massPrefix l21R 0.99 3.69 64 32 ≤ 764901 :=
  mass_block_step (off:=16) (len:=16) (v:=345564) (w:=419337) l21P16 (by decide +kernel)

private theorem l21P37 : massPrefix l21R 0.99 3.69 64 37 ≤ 862908 :=
  mass_block_step (off:=32) (len:=5) (v:=764901) (w:=98007) l21P32 (by decide +kernel)

private theorem l21 : MassCovered ⟨⟨0.19,0.2⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.99 3.69 0.137 0.984 2 64 37 862908 (by decide +kernel) (by decide +kernel) l21P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s11 : MassCovered ⟨⟨0.18,0.2⟩,⟨432,475.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.19 l20 l21

private theorem s12 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 432 l19 s11

private abbrev l22R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l22P9 : massPrefix l22R 0.989 3.63 16 9 ≤ 785271 :=
  mass_block_step (off:=0) (len:=9) (v:=0) (w:=785271) (by decide +kernel) (by decide +kernel)

private theorem l22 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨0.3125,0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.2146 0.978 2 16 9 785271 (by decide +kernel) (by decide +kernel) l22P9
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s13 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.3125 s12 l22

theorem FifthMassRootC020 : MassCovered ⟨⟨0.18,0.2⟩,⟨388,475.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ := s13


end Borcea.InnerRadial
