import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l59R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l59P16 : InnerSignedAnnulus.prefixAmount l59R 0.973 2.84 64 16 ≤ 707929 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=707929) (by decide +kernel) (by decide +kernel)

private theorem l59P32 : InnerSignedAnnulus.prefixAmount l59R 0.973 2.84 64 32 ≤ 912948 :=
  block_step (off:=16) (len:=16) (v:=707929) (w:=205019) l59P16 (by decide +kernel)

private theorem l59P48 : InnerSignedAnnulus.prefixAmount l59R 0.973 2.84 64 48 ≤ 943281 :=
  block_step (off:=32) (len:=16) (v:=912948) (w:=30333) l59P32 (by decide +kernel)

private theorem l59P55 : InnerSignedAnnulus.prefixAmount l59R 0.973 2.84 64 55 ≤ 962490 :=
  block_step (off:=48) (len:=7) (v:=943281) (w:=19209) l59P48 (by decide +kernel)

private theorem l59 : Valid ⟨⟨0.45,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.0374 0.903 4 64 55 962490 (by decide +kernel) (by decide +kernel) l59P55
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l60R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.977).row

private theorem l60P16 : InnerSignedAnnulus.prefixAmount l60R 0.977 2.92 32 16 ≤ 876065 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=876065) (by decide +kernel) (by decide +kernel)

private theorem l60P27 : InnerSignedAnnulus.prefixAmount l60R 0.977 2.92 32 27 ≤ 894617 :=
  block_step (off:=16) (len:=11) (v:=876065) (w:=18552) l60P16 (by decide +kernel)

private theorem l60 : Valid ⟨⟨0.45,0.5⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.977 2.92 0.1053 0.903 4 32 27 894617 (by decide +kernel) (by decide +kernel) l60P27
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private theorem s45 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .degree 350.5 l59 l60

private abbrev l61R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l61P16 : InnerSignedAnnulus.prefixAmount l61R 0.973 2.84 32 16 ≤ 663821 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=663821) (by decide +kernel) (by decide +kernel)

private theorem l61P26 : InnerSignedAnnulus.prefixAmount l61R 0.973 2.84 32 26 ≤ 821075 :=
  block_step (off:=16) (len:=10) (v:=663821) (w:=157254) l61P16 (by decide +kernel)

private theorem l61 : Valid ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.1788 0.891 4 32 26 821075 (by decide +kernel) (by decide +kernel) l61P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l62R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l62P16 : InnerSignedAnnulus.prefixAmount l62R 0.973 2.84 32 16 ≤ 610064 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=610064) (by decide +kernel) (by decide +kernel)

private theorem l62P26 : InnerSignedAnnulus.prefixAmount l62R 0.973 2.84 32 26 ≤ 796658 :=
  block_step (off:=16) (len:=10) (v:=610064) (w:=186594) l62P16 (by decide +kernel)

private theorem l62 : Valid ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.2032 0.879 4 32 26 796658 (by decide +kernel) (by decide +kernel) l62P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s46 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .radius 0.475 l61 l62

private theorem s47 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .ratio 0.258333 s45 s46

private abbrev l63R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.979).row

private theorem l63P16 : InnerSignedAnnulus.prefixAmount l63R 0.979 2.99 64 16 ≤ 681077 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=681077) (by decide +kernel) (by decide +kernel)

private theorem l63P32 : InnerSignedAnnulus.prefixAmount l63R 0.979 2.99 64 32 ≤ 770581 :=
  block_step (off:=16) (len:=16) (v:=681077) (w:=89504) l63P16 (by decide +kernel)

private theorem l63P48 : InnerSignedAnnulus.prefixAmount l63R 0.979 2.99 64 48 ≤ 793168 :=
  block_step (off:=32) (len:=16) (v:=770581) (w:=22587) l63P32 (by decide +kernel)

private theorem l63P52 : InnerSignedAnnulus.prefixAmount l63R 0.979 2.99 64 52 ≤ 840767 :=
  block_step (off:=48) (len:=4) (v:=793168) (w:=47599) l63P48 (by decide +kernel)

private theorem l63 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.979 2.99 0.1591 0.879 4 64 52 840767 (by decide +kernel) (by decide +kernel) l63P52
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s48 : Valid ⟨⟨0.45,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .degree 400.5 s47 l63

theorem MiddleHalfC028 : Valid ⟨⟨0.45,0.5⟩,⟨300,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s48

end Borcea.InnerRadial
