import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l6R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ 0.889).row

private theorem l6P16 : InnerSignedAnnulus.prefixAmount l6R 0.889 9.89 64 16 ≤ 694223 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=694223) (by decide +kernel) (by decide +kernel)

private theorem l6P32 : InnerSignedAnnulus.prefixAmount l6R 0.889 9.89 64 32 ≤ 960106 :=
  block_step (off:=16) (len:=16) (v:=694223) (w:=265883) l6P16 (by decide +kernel)

private theorem l6P48 : InnerSignedAnnulus.prefixAmount l6R 0.889 9.89 64 48 ≤ 991315 :=
  block_step (off:=32) (len:=16) (v:=960106) (w:=31209) l6P32 (by decide +kernel)

private theorem l6P52 : InnerSignedAnnulus.prefixAmount l6R 0.889 9.89 64 52 ≤ 993441 :=
  block_step (off:=48) (len:=4) (v:=991315) (w:=2126) l6P48 (by decide +kernel)

private theorem l6 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.889 9.89 0.0065 0.943 1000 64 52 993441 (by decide +kernel) (by decide +kernel) l6P52
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l7R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨0.2125,0.258333⟩,⟨0,0.0009⟩⟩ 0.868).row

private theorem l7P16 : InnerSignedAnnulus.prefixAmount l7R 0.868 9.89 32 16 ≤ 903398 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=903398) (by decide +kernel) (by decide +kernel)

private theorem l7P24 : InnerSignedAnnulus.prefixAmount l7R 0.868 9.89 32 24 ≤ 958909 :=
  block_step (off:=16) (len:=8) (v:=903398) (w:=55511) l7P16 (by decide +kernel)

private theorem l7 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨0.2125,0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.868 9.89 0.041 0.932 1000 32 24 958909 (by decide +kernel) (by decide +kernel) l7P24
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s5 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.2125 l6 l7

private abbrev l8R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.833).row

private theorem l8P16 : InnerSignedAnnulus.prefixAmount l8R 0.833 9.89 32 16 ≤ 822442 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=822442) (by decide +kernel) (by decide +kernel)

private theorem l8P22 : InnerSignedAnnulus.prefixAmount l8R 0.833 9.89 32 22 ≤ 930020 :=
  block_step (off:=16) (len:=6) (v:=822442) (w:=107578) l8P16 (by decide +kernel)

private theorem l8 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.833 9.89 0.0699 0.913 1000 32 22 930020 (by decide +kernel) (by decide +kernel) l8P22
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s6 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.258333 s5 l8

theorem MiddleHalfC007 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := s6

end Borcea.InnerRadial
