import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l22R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.868).row

private theorem l22P16 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 16 ≤ 359355 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=359355) (by decide +kernel) (by decide +kernel)

private theorem l22P32 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 32 ≤ 737277 :=
  block_step (off:=16) (len:=16) (v:=359355) (w:=377922) l22P16 (by decide +kernel)

private theorem l22P48 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 48 ≤ 908540 :=
  block_step (off:=32) (len:=16) (v:=737277) (w:=171263) l22P32 (by decide +kernel)

private theorem l22P64 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 64 ≤ 962146 :=
  block_step (off:=48) (len:=16) (v:=908540) (w:=53606) l22P48 (by decide +kernel)

private theorem l22P80 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 80 ≤ 980690 :=
  block_step (off:=64) (len:=16) (v:=962146) (w:=18544) l22P64 (by decide +kernel)

private theorem l22P96 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 96 ≤ 989581 :=
  block_step (off:=80) (len:=16) (v:=980690) (w:=8891) l22P80 (by decide +kernel)

private theorem l22P104 : InnerSignedAnnulus.prefixAmount l22R 0.868 9.96 128 104 ≤ 993301 :=
  block_step (off:=96) (len:=8) (v:=989581) (w:=3720) l22P96 (by decide +kernel)

private theorem l22 : Valid ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.868 9.96 0.0066 0.932 1000 128 104 993301 (by decide +kernel) (by decide +kernel) l22P104
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l23R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.833).row

private theorem l23P16 : InnerSignedAnnulus.prefixAmount l23R 0.833 9.96 32 16 ≤ 799978 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=799978) (by decide +kernel) (by decide +kernel)

private theorem l23P23 : InnerSignedAnnulus.prefixAmount l23R 0.833 9.96 32 23 ≤ 886557 :=
  block_step (off:=16) (len:=7) (v:=799978) (w:=86579) l23P16 (by decide +kernel)

private theorem l23 : Valid ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.833 9.96 0.1133 0.913 1000 32 23 886557 (by decide +kernel) (by decide +kernel) l23P23
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s17 : Valid ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.258333 l22 l23

private abbrev l24R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.851).row

private theorem l24P16 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 16 ≤ 377573 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=377573) (by decide +kernel) (by decide +kernel)

private theorem l24P32 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 32 ≤ 739205 :=
  block_step (off:=16) (len:=16) (v:=377573) (w:=361632) l24P16 (by decide +kernel)

private theorem l24P48 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 48 ≤ 887202 :=
  block_step (off:=32) (len:=16) (v:=739205) (w:=147997) l24P32 (by decide +kernel)

private theorem l24P64 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 64 ≤ 929170 :=
  block_step (off:=48) (len:=16) (v:=887202) (w:=41968) l24P48 (by decide +kernel)

private theorem l24P80 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 80 ≤ 943239 :=
  block_step (off:=64) (len:=16) (v:=929170) (w:=14069) l24P64 (by decide +kernel)

private theorem l24P96 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 96 ≤ 950315 :=
  block_step (off:=80) (len:=16) (v:=943239) (w:=7076) l24P80 (by decide +kernel)

private theorem l24P105 : InnerSignedAnnulus.prefixAmount l24R 0.851 9.96 128 105 ≤ 954365 :=
  block_step (off:=96) (len:=9) (v:=950315) (w:=4050) l24P96 (by decide +kernel)

private theorem l24 : Valid ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.851 9.96 0.0455 0.923 1000 128 105 954365 (by decide +kernel) (by decide +kernel) l24P105
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l25R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.813).row

private theorem l25P16 : InnerSignedAnnulus.prefixAmount l25R 0.813 9.96 32 16 ≤ 768243 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=768243) (by decide +kernel) (by decide +kernel)

private theorem l25P24 : InnerSignedAnnulus.prefixAmount l25R 0.813 9.96 32 24 ≤ 877700 :=
  block_step (off:=16) (len:=8) (v:=768243) (w:=109457) l25P16 (by decide +kernel)

private theorem l25 : Valid ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.813 9.96 0.1222 0.902 1000 32 24 877700 (by decide +kernel) (by decide +kernel) l25P24
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s18 : Valid ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.258333 l24 l25

private theorem s19 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .radius 0.425 s17 s18

private abbrev l26R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.959).row

private theorem l26P16 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 16 ≤ 376040 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=376040) (by decide +kernel) (by decide +kernel)

private theorem l26P32 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 32 ≤ 728335 :=
  block_step (off:=16) (len:=16) (v:=376040) (w:=352295) l26P16 (by decide +kernel)

private theorem l26P48 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 48 ≤ 865588 :=
  block_step (off:=32) (len:=16) (v:=728335) (w:=137253) l26P32 (by decide +kernel)

private theorem l26P64 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 64 ≤ 901649 :=
  block_step (off:=48) (len:=16) (v:=865588) (w:=36061) l26P48 (by decide +kernel)

private theorem l26P80 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 80 ≤ 912453 :=
  block_step (off:=64) (len:=16) (v:=901649) (w:=10804) l26P64 (by decide +kernel)

private theorem l26P96 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 96 ≤ 917187 :=
  block_step (off:=80) (len:=16) (v:=912453) (w:=4734) l26P80 (by decide +kernel)

private theorem l26P112 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 112 ≤ 922980 :=
  block_step (off:=96) (len:=16) (v:=917187) (w:=5793) l26P96 (by decide +kernel)

private theorem l26P120 : InnerSignedAnnulus.prefixAmount l26R 0.959 6.48 128 120 ≤ 933031 :=
  block_step (off:=112) (len:=8) (v:=922980) (w:=10051) l26P112 (by decide +kernel)

private theorem l26 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.959 6.48 0.0669 0.923 8 128 120 933031 (by decide +kernel) (by decide +kernel) l26P120
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private abbrev l27R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.959).row

private theorem l27P16 : InnerSignedAnnulus.prefixAmount l27R 0.959 6.48 32 16 ≤ 677441 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=677441) (by decide +kernel) (by decide +kernel)

private theorem l27P27 : InnerSignedAnnulus.prefixAmount l27R 0.959 6.48 32 27 ≤ 832423 :=
  block_step (off:=16) (len:=11) (v:=677441) (w:=154982) l27P16 (by decide +kernel)

private theorem l27 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.959 6.48 0.1675 0.902 8 32 27 832423 (by decide +kernel) (by decide +kernel) l27P27
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s20 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 l26 l27

private theorem s21 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .det 0.0009 s19 s20

theorem MiddleHalfC012 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := s21

end Borcea.InnerRadial
