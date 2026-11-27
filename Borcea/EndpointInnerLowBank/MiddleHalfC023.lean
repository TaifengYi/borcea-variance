import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l50R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.959).row

private theorem l50P16 : InnerSignedAnnulus.prefixAmount l50R 0.959 6.48 32 16 ≤ 906368 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=906368) (by decide +kernel) (by decide +kernel)

private theorem l50P29 : InnerSignedAnnulus.prefixAmount l50R 0.959 6.48 32 29 ≤ 930101 :=
  block_step (off:=16) (len:=13) (v:=906368) (w:=23733) l50P16 (by decide +kernel)

private theorem l50 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.959 6.48 0.0698 0.903 8 32 29 930101 (by decide +kernel) (by decide +kernel) l50P29
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private abbrev l51R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.959).row

private theorem l51P16 : InnerSignedAnnulus.prefixAmount l51R 0.959 6.48 32 16 ≤ 553651 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=553651) (by decide +kernel) (by decide +kernel)

private theorem l51P26 : InnerSignedAnnulus.prefixAmount l51R 0.959 6.48 32 26 ≤ 662229 :=
  block_step (off:=16) (len:=10) (v:=553651) (w:=108578) l51P16 (by decide +kernel)

private theorem l51 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.959 6.48 0.3377 0.879 8 32 26 662229 (by decide +kernel) (by decide +kernel) l51P26
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s39 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 l50 l51

theorem MiddleHalfC023 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ := s39

end Borcea.InnerRadial
