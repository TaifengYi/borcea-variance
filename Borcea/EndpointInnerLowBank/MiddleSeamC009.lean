import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l10R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨400.5,451⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.885).row

private theorem l10P16 : InnerSignedAnnulus.prefixAmount l10R 0.885 6.48 64 16 ≤ 665138 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=665138) (by decide +kernel) (by decide +kernel)

private theorem l10P32 : InnerSignedAnnulus.prefixAmount l10R 0.885 6.48 64 32 ≤ 897092 :=
  block_step (off:=16) (len:=16) (v:=665138) (w:=231954) l10P16 (by decide +kernel)

private theorem l10P48 : InnerSignedAnnulus.prefixAmount l10R 0.885 6.48 64 48 ≤ 927251 :=
  block_step (off:=32) (len:=16) (v:=897092) (w:=30159) l10P32 (by decide +kernel)

private theorem l10P59 : InnerSignedAnnulus.prefixAmount l10R 0.885 6.48 64 59 ≤ 941701 :=
  block_step (off:=48) (len:=11) (v:=927251) (w:=14450) l10P48 (by decide +kernel)

private theorem l10 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,451⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.885 6.48 0.0582 0.941 1000 64 59 941701 (by decide +kernel) (by decide +kernel) l10P59
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l11R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨451,501⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.885).row

private theorem l11P16 : InnerSignedAnnulus.prefixAmount l11R 0.885 6.54 32 16 ≤ 896004 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=896004) (by decide +kernel) (by decide +kernel)

private theorem l11P30 : InnerSignedAnnulus.prefixAmount l11R 0.885 6.54 32 30 ≤ 922305 :=
  block_step (off:=16) (len:=14) (v:=896004) (w:=26301) l11P16 (by decide +kernel)

private theorem l11 : Valid ⟨⟨0.38,0.4⟩,⟨451,501⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.885 6.54 0.0776 0.941 1000 32 30 922305 (by decide +kernel) (by decide +kernel) l11P30
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s6 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .degree 451 l10 l11

private abbrev l12R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ 0.853).row

private theorem l12P16 : InnerSignedAnnulus.prefixAmount l12R 0.853 6.48 64 16 ≤ 533031 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=533031) (by decide +kernel) (by decide +kernel)

private theorem l12P32 : InnerSignedAnnulus.prefixAmount l12R 0.853 6.48 64 32 ≤ 727073 :=
  block_step (off:=16) (len:=16) (v:=533031) (w:=194042) l12P16 (by decide +kernel)

private theorem l12P48 : InnerSignedAnnulus.prefixAmount l12R 0.853 6.48 64 48 ≤ 823533 :=
  block_step (off:=32) (len:=16) (v:=727073) (w:=96460) l12P32 (by decide +kernel)

private theorem l12P52 : InnerSignedAnnulus.prefixAmount l12R 0.853 6.48 64 52 ≤ 876597 :=
  block_step (off:=48) (len:=4) (v:=823533) (w:=53064) l12P48 (by decide +kernel)

private theorem l12 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.853 6.48 0.1233 0.924 1000 64 52 876597 (by decide +kernel) (by decide +kernel) l12P52
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s7 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 s6 l12

theorem MiddleSeamC009 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := s7

end Borcea.InnerRadial
