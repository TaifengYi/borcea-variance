import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l36R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ 0.793).row

private theorem l36P16 : InnerSignedAnnulus.prefixAmount l36R 0.793 13.28 64 16 ≤ 568610 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=568610) (by decide +kernel) (by decide +kernel)

private theorem l36P32 : InnerSignedAnnulus.prefixAmount l36R 0.793 13.28 64 32 ≤ 840241 :=
  block_step (off:=16) (len:=16) (v:=568610) (w:=271631) l36P16 (by decide +kernel)

private theorem l36P37 : InnerSignedAnnulus.prefixAmount l36R 0.793 13.28 64 37 ≤ 898578 :=
  block_step (off:=32) (len:=5) (v:=840241) (w:=58337) l36P32 (by decide +kernel)

private theorem l36 : Valid ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.793 13.28 0.1013 0.891 1000 64 37 898578 (by decide +kernel) (by decide +kernel) l36P37
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l37R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ 0.793).row

private theorem l37P16 : InnerSignedAnnulus.prefixAmount l37R 0.793 13.36 32 16 ≤ 773095 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=773095) (by decide +kernel) (by decide +kernel)

private theorem l37P20 : InnerSignedAnnulus.prefixAmount l37R 0.793 13.36 32 20 ≤ 833132 :=
  block_step (off:=16) (len:=4) (v:=773095) (w:=60037) l37P16 (by decide +kernel)

private theorem l37 : Valid ⟨⟨0.45,0.475⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.793 13.36 0.1668 0.891 1000 32 20 833132 (by decide +kernel) (by decide +kernel) l37P20
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s28 : Valid ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  valid_split _ .degree 350.5 l36 l37

private abbrev l38R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ 0.772).row

private theorem l38P16 : InnerSignedAnnulus.prefixAmount l38R 0.772 13.28 64 16 ≤ 573617 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=573617) (by decide +kernel) (by decide +kernel)

private theorem l38P32 : InnerSignedAnnulus.prefixAmount l38R 0.772 13.28 64 32 ≤ 827100 :=
  block_step (off:=16) (len:=16) (v:=573617) (w:=253483) l38P16 (by decide +kernel)

private theorem l38P38 : InnerSignedAnnulus.prefixAmount l38R 0.772 13.28 64 38 ≤ 902812 :=
  block_step (off:=32) (len:=6) (v:=827100) (w:=75712) l38P32 (by decide +kernel)

private theorem l38 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.772 13.28 0.0971 0.879 1000 64 38 902812 (by decide +kernel) (by decide +kernel) l38P38
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l39R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ 0.772).row

private theorem l39P16 : InnerSignedAnnulus.prefixAmount l39R 0.772 13.36 32 16 ≤ 759024 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=759024) (by decide +kernel) (by decide +kernel)

private theorem l39P20 : InnerSignedAnnulus.prefixAmount l39R 0.772 13.36 32 20 ≤ 824987 :=
  block_step (off:=16) (len:=4) (v:=759024) (w:=65963) l39P16 (by decide +kernel)

private theorem l39 : Valid ⟨⟨0.475,0.5⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.772 13.36 0.1749 0.879 1000 32 20 824987 (by decide +kernel) (by decide +kernel) l39P20
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s29 : Valid ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  valid_split _ .degree 350.5 l38 l39

private theorem s30 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  valid_split _ .radius 0.475 s28 s29

private abbrev l40R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.000027,0.0009⟩⟩ 0.926).row

private theorem l40P16 : InnerSignedAnnulus.prefixAmount l40R 0.926 9.81 64 16 ≤ 574866 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=574866) (by decide +kernel) (by decide +kernel)

private theorem l40P32 : InnerSignedAnnulus.prefixAmount l40R 0.926 9.81 64 32 ≤ 759136 :=
  block_step (off:=16) (len:=16) (v:=574866) (w:=184270) l40P16 (by decide +kernel)

private theorem l40P46 : InnerSignedAnnulus.prefixAmount l40R 0.926 9.81 64 46 ≤ 888685 :=
  block_step (off:=32) (len:=14) (v:=759136) (w:=129549) l40P32 (by decide +kernel)

private theorem l40 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.000027,0.0009⟩⟩ :=
  low_block_row _ 0.926 9.81 0.1112 0.879 11 64 46 888685 (by decide +kernel) (by decide +kernel) l40P46
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s31 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .det 0.000027 s30 l40

theorem MiddleHalfC019 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ := s31

end Borcea.InnerRadial
