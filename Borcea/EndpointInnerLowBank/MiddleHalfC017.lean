import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l28R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨300,325.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ 0.857).row

private theorem l28P16 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 16 ≤ 307422 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=307422) (by decide +kernel) (by decide +kernel)

private theorem l28P32 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 32 ≤ 665214 :=
  block_step (off:=16) (len:=16) (v:=307422) (w:=357792) l28P16 (by decide +kernel)

private theorem l28P48 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 48 ≤ 853369 :=
  block_step (off:=32) (len:=16) (v:=665214) (w:=188155) l28P32 (by decide +kernel)

private theorem l28P64 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 64 ≤ 925109 :=
  block_step (off:=48) (len:=16) (v:=853369) (w:=71740) l28P48 (by decide +kernel)

private theorem l28P80 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 80 ≤ 951775 :=
  block_step (off:=64) (len:=16) (v:=925109) (w:=26666) l28P64 (by decide +kernel)

private theorem l28P96 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 96 ≤ 962733 :=
  block_step (off:=80) (len:=16) (v:=951775) (w:=10958) l28P80 (by decide +kernel)

private theorem l28P101 : InnerSignedAnnulus.prefixAmount l28R 0.857 9.81 128 101 ≤ 965061 :=
  block_step (off:=96) (len:=5) (v:=962733) (w:=2328) l28P96 (by decide +kernel)

private theorem l28 : Valid ⟨⟨0.45,0.475⟩,⟨300,325.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.857 9.81 0.0348 0.926 1000 128 101 965061 (by decide +kernel) (by decide +kernel) l28P101
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l29R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨325.5,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ 0.857).row

private theorem l29P16 : InnerSignedAnnulus.prefixAmount l29R 0.857 9.85 64 16 ≤ 678112 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=678112) (by decide +kernel) (by decide +kernel)

private theorem l29P32 : InnerSignedAnnulus.prefixAmount l29R 0.857 9.85 64 32 ≤ 903038 :=
  block_step (off:=16) (len:=16) (v:=678112) (w:=224926) l29P16 (by decide +kernel)

private theorem l29P48 : InnerSignedAnnulus.prefixAmount l29R 0.857 9.85 64 48 ≤ 929254 :=
  block_step (off:=32) (len:=16) (v:=903038) (w:=26216) l29P32 (by decide +kernel)

private theorem l29P52 : InnerSignedAnnulus.prefixAmount l29R 0.857 9.85 64 52 ≤ 931727 :=
  block_step (off:=48) (len:=4) (v:=929254) (w:=2473) l29P48 (by decide +kernel)

private theorem l29 : Valid ⟨⟨0.45,0.475⟩,⟨325.5,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.857 9.85 0.0682 0.926 1000 64 52 931727 (by decide +kernel) (by decide +kernel) l29P52
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s22 : Valid ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 325.5 l28 l29

private abbrev l30R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.0009⟩⟩ 0.833).row

private theorem l30P16 : InnerSignedAnnulus.prefixAmount l30R 0.833 9.81 64 16 ≤ 636948 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=636948) (by decide +kernel) (by decide +kernel)

private theorem l30P32 : InnerSignedAnnulus.prefixAmount l30R 0.833 9.81 64 32 ≤ 904216 :=
  block_step (off:=16) (len:=16) (v:=636948) (w:=267268) l30P16 (by decide +kernel)

private theorem l30P47 : InnerSignedAnnulus.prefixAmount l30R 0.833 9.81 64 47 ≤ 978685 :=
  block_step (off:=32) (len:=15) (v:=904216) (w:=74469) l30P32 (by decide +kernel)

private theorem l30 : Valid ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.833 9.81 0.0212 0.913 1000 64 47 978685 (by decide +kernel) (by decide +kernel) l30P47
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s23 : Valid ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.2125 s22 l30

private abbrev l31R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.833).row

private theorem l31P16 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 16 ≤ 348248 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=348248) (by decide +kernel) (by decide +kernel)

private theorem l31P32 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 32 ≤ 705218 :=
  block_step (off:=16) (len:=16) (v:=348248) (w:=356970) l31P16 (by decide +kernel)

private theorem l31P48 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 48 ≤ 866769 :=
  block_step (off:=32) (len:=16) (v:=705218) (w:=161551) l31P32 (by decide +kernel)

private theorem l31P64 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 64 ≤ 919235 :=
  block_step (off:=48) (len:=16) (v:=866769) (w:=52466) l31P48 (by decide +kernel)

private theorem l31P80 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 80 ≤ 940544 :=
  block_step (off:=64) (len:=16) (v:=919235) (w:=21309) l31P64 (by decide +kernel)

private theorem l31P96 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 96 ≤ 953800 :=
  block_step (off:=80) (len:=16) (v:=940544) (w:=13256) l31P80 (by decide +kernel)

private theorem l31P100 : InnerSignedAnnulus.prefixAmount l31R 0.833 9.89 128 100 ≤ 957121 :=
  block_step (off:=96) (len:=4) (v:=953800) (w:=3321) l31P96 (by decide +kernel)

private theorem l31 : Valid ⟨⟨0.45,0.475⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.833 9.89 0.0428 0.913 1000 128 100 957121 (by decide +kernel) (by decide +kernel) l31P100
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s24 : Valid ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 350.5 s23 l31

theorem MiddleHalfC017 : Valid ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ := s24

end Borcea.InnerRadial
