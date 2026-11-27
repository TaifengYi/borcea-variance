import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l7R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.2125⟩,⟨0,0.03⟩⟩ 0.902).row

private theorem l7P16 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 16 ≤ 285582 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=285582) (by decide +kernel) (by decide +kernel)

private theorem l7P32 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 32 ≤ 643254 :=
  block_step (off:=16) (len:=16) (v:=285582) (w:=357672) l7P16 (by decide +kernel)

private theorem l7P48 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 48 ≤ 842357 :=
  block_step (off:=32) (len:=16) (v:=643254) (w:=199103) l7P32 (by decide +kernel)

private theorem l7P64 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 64 ≤ 920093 :=
  block_step (off:=48) (len:=16) (v:=842357) (w:=77736) l7P48 (by decide +kernel)

private theorem l7P80 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 80 ≤ 946943 :=
  block_step (off:=64) (len:=16) (v:=920093) (w:=26850) l7P64 (by decide +kernel)

private theorem l7P96 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 96 ≤ 956164 :=
  block_step (off:=80) (len:=16) (v:=946943) (w:=9221) l7P80 (by decide +kernel)

private theorem l7P112 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 112 ≤ 960831 :=
  block_step (off:=96) (len:=16) (v:=956164) (w:=4667) l7P96 (by decide +kernel)

private theorem l7P123 : InnerSignedAnnulus.prefixAmount l7R 0.902 6.41 128 123 ≤ 964744 :=
  block_step (off:=112) (len:=11) (v:=960831) (w:=3913) l7P112 (by decide +kernel)

private theorem l7 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.2125⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.902 6.41 0.0352 0.95 1000 128 123 964744 (by decide +kernel) (by decide +kernel) l7P123
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l8R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨0.2125,0.258333⟩,⟨0,0.03⟩⟩ 0.885).row

private theorem l8P16 : InnerSignedAnnulus.prefixAmount l8R 0.885 6.41 64 16 ≤ 572114 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=572114) (by decide +kernel) (by decide +kernel)

private theorem l8P32 : InnerSignedAnnulus.prefixAmount l8R 0.885 6.41 64 32 ≤ 827477 :=
  block_step (off:=16) (len:=16) (v:=572114) (w:=255363) l8P16 (by decide +kernel)

private theorem l8P48 : InnerSignedAnnulus.prefixAmount l8R 0.885 6.41 64 48 ≤ 884586 :=
  block_step (off:=32) (len:=16) (v:=827477) (w:=57109) l8P32 (by decide +kernel)

private theorem l8P57 : InnerSignedAnnulus.prefixAmount l8R 0.885 6.41 64 57 ≤ 906594 :=
  block_step (off:=48) (len:=9) (v:=884586) (w:=22008) l8P48 (by decide +kernel)

private theorem l8 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨0.2125,0.258333⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.885 6.41 0.0933 0.941 1000 64 57 906594 (by decide +kernel) (by decide +kernel) l8P57
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s4 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .ratio 0.2125 l7 l8

private abbrev l9R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ 0.853).row

private theorem l9P16 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 16 ≤ 83655 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=83655) (by decide +kernel) (by decide +kernel)

private theorem l9P32 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 32 ≤ 228911 :=
  block_step (off:=16) (len:=16) (v:=83655) (w:=145256) l9P16 (by decide +kernel)

private theorem l9P48 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 48 ≤ 365910 :=
  block_step (off:=32) (len:=16) (v:=228911) (w:=136999) l9P32 (by decide +kernel)

private theorem l9P64 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 64 ≤ 477374 :=
  block_step (off:=48) (len:=16) (v:=365910) (w:=111464) l9P48 (by decide +kernel)

private theorem l9P80 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 80 ≤ 562951 :=
  block_step (off:=64) (len:=16) (v:=477374) (w:=85577) l9P64 (by decide +kernel)

private theorem l9P96 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 96 ≤ 626955 :=
  block_step (off:=80) (len:=16) (v:=562951) (w:=64004) l9P80 (by decide +kernel)

private theorem l9P112 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 112 ≤ 674265 :=
  block_step (off:=96) (len:=16) (v:=626955) (w:=47310) l9P96 (by decide +kernel)

private theorem l9P128 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 128 ≤ 709337 :=
  block_step (off:=112) (len:=16) (v:=674265) (w:=35072) l9P112 (by decide +kernel)

private theorem l9P144 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 144 ≤ 740693 :=
  block_step (off:=128) (len:=16) (v:=709337) (w:=31356) l9P128 (by decide +kernel)

private theorem l9P160 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 160 ≤ 772848 :=
  block_step (off:=144) (len:=16) (v:=740693) (w:=32155) l9P144 (by decide +kernel)

private theorem l9P176 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 176 ≤ 808458 :=
  block_step (off:=160) (len:=16) (v:=772848) (w:=35610) l9P160 (by decide +kernel)

private theorem l9P192 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 192 ≤ 851135 :=
  block_step (off:=176) (len:=16) (v:=808458) (w:=42677) l9P176 (by decide +kernel)

private theorem l9P202 : InnerSignedAnnulus.prefixAmount l9R 0.853 6.41 256 202 ≤ 888817 :=
  block_step (off:=192) (len:=10) (v:=851135) (w:=37682) l9P192 (by decide +kernel)

private theorem l9 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.853 6.41 0.1111 0.924 1000 256 202 888817 (by decide +kernel) (by decide +kernel) l9P202
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s5 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 s4 l9

theorem MiddleSeamC008 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := s5

end Borcea.InnerRadial
