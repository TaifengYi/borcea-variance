import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l32R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.000135⟩⟩ 0.84).row

private theorem l32P16 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 16 ≤ 120975 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=120975) (by decide +kernel) (by decide +kernel)

private theorem l32P32 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 32 ≤ 341578 :=
  block_step (off:=16) (len:=16) (v:=120975) (w:=220603) l32P16 (by decide +kernel)

private theorem l32P48 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 48 ≤ 550638 :=
  block_step (off:=32) (len:=16) (v:=341578) (w:=209060) l32P32 (by decide +kernel)

private theorem l32P64 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 64 ≤ 712200 :=
  block_step (off:=48) (len:=16) (v:=550638) (w:=161562) l32P48 (by decide +kernel)

private theorem l32P80 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 80 ≤ 823391 :=
  block_step (off:=64) (len:=16) (v:=712200) (w:=111191) l32P64 (by decide +kernel)

private theorem l32P96 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 96 ≤ 893784 :=
  block_step (off:=80) (len:=16) (v:=823391) (w:=70393) l32P80 (by decide +kernel)

private theorem l32P112 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 112 ≤ 935471 :=
  block_step (off:=96) (len:=16) (v:=893784) (w:=41687) l32P96 (by decide +kernel)

private theorem l32P128 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 128 ≤ 959142 :=
  block_step (off:=112) (len:=16) (v:=935471) (w:=23671) l32P112 (by decide +kernel)

private theorem l32P144 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 144 ≤ 973884 :=
  block_step (off:=128) (len:=16) (v:=959142) (w:=14742) l32P128 (by decide +kernel)

private theorem l32P160 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 160 ≤ 983412 :=
  block_step (off:=144) (len:=16) (v:=973884) (w:=9528) l32P144 (by decide +kernel)

private theorem l32P176 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 176 ≤ 989705 :=
  block_step (off:=160) (len:=16) (v:=983412) (w:=6293) l32P160 (by decide +kernel)

private theorem l32P188 : InnerSignedAnnulus.prefixAmount l32R 0.84 11.69 256 188 ≤ 993072 :=
  block_step (off:=176) (len:=12) (v:=989705) (w:=3367) l32P176 (by decide +kernel)

private theorem l32 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.000135⟩⟩ :=
  low_block_row _ 0.84 11.69 0.0068 0.917 1000 256 188 993072 (by decide +kernel) (by decide +kernel) l32P188
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l33R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.000135⟩⟩ 0.815).row

private theorem l33P16 : InnerSignedAnnulus.prefixAmount l33R 0.815 11.69 64 16 ≤ 642693 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=642693) (by decide +kernel) (by decide +kernel)

private theorem l33P32 : InnerSignedAnnulus.prefixAmount l33R 0.815 11.69 64 32 ≤ 885431 :=
  block_step (off:=16) (len:=16) (v:=642693) (w:=242738) l33P16 (by decide +kernel)

private theorem l33P44 : InnerSignedAnnulus.prefixAmount l33R 0.815 11.69 64 44 ≤ 945511 :=
  block_step (off:=32) (len:=12) (v:=885431) (w:=60080) l33P32 (by decide +kernel)

private theorem l33 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.000135⟩⟩ :=
  low_block_row _ 0.815 11.69 0.0544 0.903 1000 64 44 945511 (by decide +kernel) (by decide +kernel) l33P44
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s25 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.000135⟩⟩ :=
  valid_split _ .ratio 0.2125 l32 l33

private abbrev l34R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.000135,0.0009⟩⟩ 0.939).row

private theorem l34P16 : InnerSignedAnnulus.prefixAmount l34R 0.939 9.81 32 16 ≤ 897921 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=897921) (by decide +kernel) (by decide +kernel)

private theorem l34P25 : InnerSignedAnnulus.prefixAmount l34R 0.939 9.81 32 25 ≤ 923556 :=
  block_step (off:=16) (len:=9) (v:=897921) (w:=25635) l34P16 (by decide +kernel)

private theorem l34 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.000135,0.0009⟩⟩ :=
  low_block_row _ 0.939 9.81 0.0763 0.903 9 32 25 923556 (by decide +kernel) (by decide +kernel) l34P25
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s26 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .det 0.000135 s25 l34

private abbrev l35R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.815).row

private theorem l35P16 : InnerSignedAnnulus.prefixAmount l35R 0.815 9.89 64 16 ≤ 746144 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=746144) (by decide +kernel) (by decide +kernel)

private theorem l35P32 : InnerSignedAnnulus.prefixAmount l35R 0.815 9.89 64 32 ≤ 948224 :=
  block_step (off:=16) (len:=16) (v:=746144) (w:=202080) l35P16 (by decide +kernel)

private theorem l35P48 : InnerSignedAnnulus.prefixAmount l35R 0.815 9.89 64 48 ≤ 982888 :=
  block_step (off:=32) (len:=16) (v:=948224) (w:=34664) l35P32 (by decide +kernel)

private theorem l35P50 : InnerSignedAnnulus.prefixAmount l35R 0.815 9.89 64 50 ≤ 987265 :=
  block_step (off:=48) (len:=2) (v:=982888) (w:=4377) l35P48 (by decide +kernel)

private theorem l35 : Valid ⟨⟨0.475,0.5⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.815 9.89 0.0126 0.903 1000 64 50 987265 (by decide +kernel) (by decide +kernel) l35P50
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s27 : Valid ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 350.5 s26 l35

theorem MiddleHalfC018 : Valid ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ := s27

end Borcea.InnerRadial
