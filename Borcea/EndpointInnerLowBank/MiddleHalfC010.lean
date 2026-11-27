import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l15R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l15P16 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 16 ≤ 263490 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=263490) (by decide +kernel) (by decide +kernel)

private theorem l15P32 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 32 ≤ 597115 :=
  block_step (off:=16) (len:=16) (v:=263490) (w:=333625) l15P16 (by decide +kernel)

private theorem l15P48 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 48 ≤ 785676 :=
  block_step (off:=32) (len:=16) (v:=597115) (w:=188561) l15P32 (by decide +kernel)

private theorem l15P64 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 64 ≤ 860949 :=
  block_step (off:=48) (len:=16) (v:=785676) (w:=75273) l15P48 (by decide +kernel)

private theorem l15P80 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 80 ≤ 892940 :=
  block_step (off:=64) (len:=16) (v:=860949) (w:=31991) l15P64 (by decide +kernel)

private theorem l15P96 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 96 ≤ 910167 :=
  block_step (off:=80) (len:=16) (v:=892940) (w:=17227) l15P80 (by decide +kernel)

private theorem l15P112 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 112 ≤ 927991 :=
  block_step (off:=96) (len:=16) (v:=910167) (w:=17824) l15P96 (by decide +kernel)

private theorem l15P113 : InnerSignedAnnulus.prefixAmount l15R 0.946 6.33 128 113 ≤ 929749 :=
  block_step (off:=112) (len:=1) (v:=927991) (w:=1758) l15P112 (by decide +kernel)

private theorem l15 : Valid ⟨⟨0.4,0.425⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.0702 0.932 8 128 113 929749 (by decide +kernel) (by decide +kernel) l15P113
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l16R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.95).row

private theorem l16P16 : InnerSignedAnnulus.prefixAmount l16R 0.95 6.37 32 16 ≤ 908758 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=908758) (by decide +kernel) (by decide +kernel)

private theorem l16P29 : InnerSignedAnnulus.prefixAmount l16R 0.95 6.37 32 29 ≤ 964295 :=
  block_step (off:=16) (len:=13) (v:=908758) (w:=55537) l16P16 (by decide +kernel)

private theorem l16 : Valid ⟨⟨0.4,0.425⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.95 6.37 0.0356 0.932 8 32 29 964295 (by decide +kernel) (by decide +kernel) l16P29
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s12 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .degree 325.5 l15 l16

private abbrev l17R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l17P16 : InnerSignedAnnulus.prefixAmount l17R 0.946 6.33 64 16 ≤ 470831 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=470831) (by decide +kernel) (by decide +kernel)

private theorem l17P32 : InnerSignedAnnulus.prefixAmount l17R 0.946 6.33 64 32 ≤ 674420 :=
  block_step (off:=16) (len:=16) (v:=470831) (w:=203589) l17P16 (by decide +kernel)

private theorem l17P48 : InnerSignedAnnulus.prefixAmount l17R 0.946 6.33 64 48 ≤ 789856 :=
  block_step (off:=32) (len:=16) (v:=674420) (w:=115436) l17P32 (by decide +kernel)

private theorem l17P51 : InnerSignedAnnulus.prefixAmount l17R 0.946 6.33 64 51 ≤ 831979 :=
  block_step (off:=48) (len:=3) (v:=789856) (w:=42123) l17P48 (by decide +kernel)

private theorem l17 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.1679 0.913 8 64 51 831979 (by decide +kernel) (by decide +kernel) l17P51
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s13 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 s12 l17

private abbrev l18R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l18P16 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 16 ≤ 297446 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=297446) (by decide +kernel) (by decide +kernel)

private theorem l18P32 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 32 ≤ 637818 :=
  block_step (off:=16) (len:=16) (v:=297446) (w:=340372) l18P16 (by decide +kernel)

private theorem l18P48 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 48 ≤ 808628 :=
  block_step (off:=32) (len:=16) (v:=637818) (w:=170810) l18P32 (by decide +kernel)

private theorem l18P64 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 64 ≤ 868745 :=
  block_step (off:=48) (len:=16) (v:=808628) (w:=60117) l18P48 (by decide +kernel)

private theorem l18P80 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 80 ≤ 892451 :=
  block_step (off:=64) (len:=16) (v:=868745) (w:=23706) l18P64 (by decide +kernel)

private theorem l18P96 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 96 ≤ 905101 :=
  block_step (off:=80) (len:=16) (v:=892451) (w:=12650) l18P80 (by decide +kernel)

private theorem l18P112 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 112 ≤ 920982 :=
  block_step (off:=96) (len:=16) (v:=905101) (w:=15881) l18P96 (by decide +kernel)

private theorem l18P115 : InnerSignedAnnulus.prefixAmount l18R 0.946 6.33 128 115 ≤ 927237 :=
  block_step (off:=112) (len:=3) (v:=920982) (w:=6255) l18P112 (by decide +kernel)

private theorem l18 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.0727 0.923 8 128 115 927237 (by decide +kernel) (by decide +kernel) l18P115
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l19R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l19P16 : InnerSignedAnnulus.prefixAmount l19R 0.946 6.33 32 16 ≤ 673202 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=673202) (by decide +kernel) (by decide +kernel)

private theorem l19P26 : InnerSignedAnnulus.prefixAmount l19R 0.946 6.33 32 26 ≤ 846543 :=
  block_step (off:=16) (len:=10) (v:=673202) (w:=173341) l19P16 (by decide +kernel)

private theorem l19 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.1534 0.902 8 32 26 846543 (by decide +kernel) (by decide +kernel) l19P26
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s14 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 l18 l19

private theorem s15 : Valid ⟨⟨0.4,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .radius 0.425 s13 s14

theorem MiddleHalfC010 : Valid ⟨⟨0.4,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ := s15

end Borcea.InnerRadial
