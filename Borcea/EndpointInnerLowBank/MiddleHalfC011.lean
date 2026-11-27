import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l20R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ 0.954).row

private theorem l20P16 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 16 ≤ 293592 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=293592) (by decide +kernel) (by decide +kernel)

private theorem l20P32 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 32 ≤ 610293 :=
  block_step (off:=16) (len:=16) (v:=293592) (w:=316701) l20P16 (by decide +kernel)

private theorem l20P48 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 48 ≤ 756400 :=
  block_step (off:=32) (len:=16) (v:=610293) (w:=146107) l20P32 (by decide +kernel)

private theorem l20P64 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 64 ≤ 802614 :=
  block_step (off:=48) (len:=16) (v:=756400) (w:=46214) l20P48 (by decide +kernel)

private theorem l20P80 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 80 ≤ 826683 :=
  block_step (off:=64) (len:=16) (v:=802614) (w:=24069) l20P64 (by decide +kernel)

private theorem l20P96 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 96 ≤ 856234 :=
  block_step (off:=80) (len:=16) (v:=826683) (w:=29551) l20P80 (by decide +kernel)

private theorem l20P105 : InnerSignedAnnulus.prefixAmount l20R 0.954 6.41 128 105 ≤ 894368 :=
  block_step (off:=96) (len:=9) (v:=856234) (w:=38134) l20P96 (by decide +kernel)

private theorem l20 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.954 6.41 0.1055 0.913 8 128 105 894368 (by decide +kernel) (by decide +kernel) l20P105
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l21R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ 0.954).row

private theorem l21P16 : InnerSignedAnnulus.prefixAmount l21R 0.954 6.41 64 16 ≤ 623903 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=623903) (by decide +kernel) (by decide +kernel)

private theorem l21P32 : InnerSignedAnnulus.prefixAmount l21R 0.954 6.41 64 32 ≤ 781116 :=
  block_step (off:=16) (len:=16) (v:=623903) (w:=157213) l21P16 (by decide +kernel)

private theorem l21P48 : InnerSignedAnnulus.prefixAmount l21R 0.954 6.41 64 48 ≤ 822115 :=
  block_step (off:=32) (len:=16) (v:=781116) (w:=40999) l21P32 (by decide +kernel)

private theorem l21P53 : InnerSignedAnnulus.prefixAmount l21R 0.954 6.41 64 53 ≤ 874462 :=
  block_step (off:=48) (len:=5) (v:=822115) (w:=52347) l21P48 (by decide +kernel)

private theorem l21 : Valid ⟨⟨0.425,0.45⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.954 6.41 0.1254 0.902 8 64 53 874462 (by decide +kernel) (by decide +kernel) l21P53
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s16 : Valid ⟨⟨0.4,0.45⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .radius 0.425 l20 l21

theorem MiddleHalfC011 : Valid ⟨⟨0.4,0.45⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ := s16

end Borcea.InnerRadial
