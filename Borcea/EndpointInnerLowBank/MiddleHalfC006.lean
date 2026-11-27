import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l0R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.4125⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.877).row

private theorem l0P16 : InnerSignedAnnulus.prefixAmount l0R 0.877 9.81 128 16 ≤ 258681 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=258681) (by decide +kernel) (by decide +kernel)

private theorem l0P32 : InnerSignedAnnulus.prefixAmount l0R 0.877 9.81 128 32 ≤ 609731 :=
  block_step (off:=16) (len:=16) (v:=258681) (w:=351050) l0P16 (by decide +kernel)

private theorem l0P48 : InnerSignedAnnulus.prefixAmount l0R 0.877 9.81 128 48 ≤ 827326 :=
  block_step (off:=32) (len:=16) (v:=609731) (w:=217595) l0P32 (by decide +kernel)

private theorem l0P64 : InnerSignedAnnulus.prefixAmount l0R 0.877 9.81 128 64 ≤ 924288 :=
  block_step (off:=48) (len:=16) (v:=827326) (w:=96962) l0P48 (by decide +kernel)

private theorem l0P80 : InnerSignedAnnulus.prefixAmount l0R 0.877 9.81 128 80 ≤ 969906 :=
  block_step (off:=64) (len:=16) (v:=924288) (w:=45618) l0P64 (by decide +kernel)

private theorem l0P86 : InnerSignedAnnulus.prefixAmount l0R 0.877 9.81 128 86 ≤ 981507 :=
  block_step (off:=80) (len:=6) (v:=969906) (w:=11601) l0P80 (by decide +kernel)

private theorem l0 : Valid ⟨⟨0.4,0.4125⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.877 9.81 0.0184 0.937 1000 128 86 981507 (by decide +kernel) (by decide +kernel) l0P86
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l1R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.4125⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.877).row

private theorem l1P16 : InnerSignedAnnulus.prefixAmount l1R 0.877 9.85 64 16 ≤ 625392 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=625392) (by decide +kernel) (by decide +kernel)

private theorem l1P32 : InnerSignedAnnulus.prefixAmount l1R 0.877 9.85 64 32 ≤ 905822 :=
  block_step (off:=16) (len:=16) (v:=625392) (w:=280430) l1P16 (by decide +kernel)

private theorem l1P45 : InnerSignedAnnulus.prefixAmount l1R 0.877 9.85 64 45 ≤ 953092 :=
  block_step (off:=32) (len:=13) (v:=905822) (w:=47270) l1P32 (by decide +kernel)

private theorem l1 : Valid ⟨⟨0.4,0.4125⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.877 9.85 0.0468 0.937 1000 64 45 953092 (by decide +kernel) (by decide +kernel) l1P45
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s0 : Valid ⟨⟨0.4,0.4125⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 325.5 l0 l1

private abbrev l2R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4125,0.425⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.868).row

private theorem l2P16 : InnerSignedAnnulus.prefixAmount l2R 0.868 9.81 128 16 ≤ 267843 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=267843) (by decide +kernel) (by decide +kernel)

private theorem l2P32 : InnerSignedAnnulus.prefixAmount l2R 0.868 9.81 128 32 ≤ 618663 :=
  block_step (off:=16) (len:=16) (v:=267843) (w:=350820) l2P16 (by decide +kernel)

private theorem l2P48 : InnerSignedAnnulus.prefixAmount l2R 0.868 9.81 128 48 ≤ 827734 :=
  block_step (off:=32) (len:=16) (v:=618663) (w:=209071) l2P32 (by decide +kernel)

private theorem l2P64 : InnerSignedAnnulus.prefixAmount l2R 0.868 9.81 128 64 ≤ 917303 :=
  block_step (off:=48) (len:=16) (v:=827734) (w:=89569) l2P48 (by decide +kernel)

private theorem l2P80 : InnerSignedAnnulus.prefixAmount l2R 0.868 9.81 128 80 ≤ 958752 :=
  block_step (off:=64) (len:=16) (v:=917303) (w:=41449) l2P64 (by decide +kernel)

private theorem l2P88 : InnerSignedAnnulus.prefixAmount l2R 0.868 9.81 128 88 ≤ 972440 :=
  block_step (off:=80) (len:=8) (v:=958752) (w:=13688) l2P80 (by decide +kernel)

private theorem l2 : Valid ⟨⟨0.4125,0.425⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.868 9.81 0.0275 0.932 1000 128 88 972440 (by decide +kernel) (by decide +kernel) l2P88
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l3R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4125,0.425⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.868).row

private theorem l3P16 : InnerSignedAnnulus.prefixAmount l3R 0.868 9.85 64 16 ≤ 633594 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=633594) (by decide +kernel) (by decide +kernel)

private theorem l3P32 : InnerSignedAnnulus.prefixAmount l3R 0.868 9.85 64 32 ≤ 897986 :=
  block_step (off:=16) (len:=16) (v:=633594) (w:=264392) l3P16 (by decide +kernel)

private theorem l3P47 : InnerSignedAnnulus.prefixAmount l3R 0.868 9.85 64 47 ≤ 944149 :=
  block_step (off:=32) (len:=15) (v:=897986) (w:=46163) l3P32 (by decide +kernel)

private theorem l3 : Valid ⟨⟨0.4125,0.425⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.868 9.85 0.0558 0.932 1000 64 47 944149 (by decide +kernel) (by decide +kernel) l3P47
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s1 : Valid ⟨⟨0.4125,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 325.5 l2 l3

private theorem s2 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .radius 0.4125 s0 s1

private abbrev l4R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ 0.833).row

private theorem l4P16 : InnerSignedAnnulus.prefixAmount l4R 0.833 13.28 64 16 ≤ 558332 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=558332) (by decide +kernel) (by decide +kernel)

private theorem l4P32 : InnerSignedAnnulus.prefixAmount l4R 0.833 13.28 64 32 ≤ 887566 :=
  block_step (off:=16) (len:=16) (v:=558332) (w:=329234) l4P16 (by decide +kernel)

private theorem l4P33 : InnerSignedAnnulus.prefixAmount l4R 0.833 13.28 64 33 ≤ 900430 :=
  block_step (off:=32) (len:=1) (v:=887566) (w:=12864) l4P32 (by decide +kernel)

private theorem l4 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.833 13.28 0.0995 0.913 1000 64 33 900430 (by decide +kernel) (by decide +kernel) l4P33
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l5R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.000027,0.0009⟩⟩ 0.926).row

private theorem l5P16 : InnerSignedAnnulus.prefixAmount l5R 0.926 9.81 32 16 ≤ 767832 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=767832) (by decide +kernel) (by decide +kernel)

private theorem l5P21 : InnerSignedAnnulus.prefixAmount l5R 0.926 9.81 32 21 ≤ 845224 :=
  block_step (off:=16) (len:=5) (v:=767832) (w:=77392) l5P16 (by decide +kernel)

private theorem l5 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.000027,0.0009⟩⟩ :=
  low_block_row _ 0.926 9.81 0.1547 0.913 11 32 21 845224 (by decide +kernel) (by decide +kernel) l5P21
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s3 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .det 0.000027 l4 l5

private theorem s4 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.258333 s2 s3

theorem MiddleHalfC006 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := s4

end Borcea.InnerRadial
