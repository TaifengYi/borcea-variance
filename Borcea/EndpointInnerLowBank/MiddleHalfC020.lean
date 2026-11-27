import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l41R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.833).row

private theorem l41P16 : InnerSignedAnnulus.prefixAmount l41R 0.833 9.96 64 16 ≤ 778182 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=778182) (by decide +kernel) (by decide +kernel)

private theorem l41P32 : InnerSignedAnnulus.prefixAmount l41R 0.833 9.96 64 32 ≤ 950832 :=
  block_step (off:=16) (len:=16) (v:=778182) (w:=172650) l41P16 (by decide +kernel)

private theorem l41P48 : InnerSignedAnnulus.prefixAmount l41R 0.833 9.96 64 48 ≤ 969561 :=
  block_step (off:=32) (len:=16) (v:=950832) (w:=18729) l41P32 (by decide +kernel)

private theorem l41P53 : InnerSignedAnnulus.prefixAmount l41R 0.833 9.96 64 53 ≤ 975393 :=
  block_step (off:=48) (len:=5) (v:=969561) (w:=5832) l41P48 (by decide +kernel)

private theorem l41 : Valid ⟨⟨0.45,0.475⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.833 9.96 0.0245 0.913 1000 64 53 975393 (by decide +kernel) (by decide +kernel) l41P53
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l42R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.815).row

private theorem l42P16 : InnerSignedAnnulus.prefixAmount l42R 0.815 9.96 64 16 ≤ 781351 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=781351) (by decide +kernel) (by decide +kernel)

private theorem l42P32 : InnerSignedAnnulus.prefixAmount l42R 0.815 9.96 64 32 ≤ 931733 :=
  block_step (off:=16) (len:=16) (v:=781351) (w:=150382) l42P16 (by decide +kernel)

private theorem l42P48 : InnerSignedAnnulus.prefixAmount l42R 0.815 9.96 64 48 ≤ 949098 :=
  block_step (off:=32) (len:=16) (v:=931733) (w:=17365) l42P32 (by decide +kernel)

private theorem l42P52 : InnerSignedAnnulus.prefixAmount l42R 0.815 9.96 64 52 ≤ 954820 :=
  block_step (off:=48) (len:=4) (v:=949098) (w:=5722) l42P48 (by decide +kernel)

private theorem l42 : Valid ⟨⟨0.475,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.815 9.96 0.0451 0.903 1000 64 52 954820 (by decide +kernel) (by decide +kernel) l42P52
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s32 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .radius 0.475 l41 l42

private abbrev l43R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ 0.772).row

private theorem l43P16 : InnerSignedAnnulus.prefixAmount l43R 0.772 13.42 64 16 ≤ 626766 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=626766) (by decide +kernel) (by decide +kernel)

private theorem l43P32 : InnerSignedAnnulus.prefixAmount l43R 0.772 13.42 64 32 ≤ 806662 :=
  block_step (off:=16) (len:=16) (v:=626766) (w:=179896) l43P16 (by decide +kernel)

private theorem l43P43 : InnerSignedAnnulus.prefixAmount l43R 0.772 13.42 64 43 ≤ 918219 :=
  block_step (off:=32) (len:=11) (v:=806662) (w:=111557) l43P32 (by decide +kernel)

private theorem l43 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.772 13.42 0.0817 0.879 1000 64 43 918219 (by decide +kernel) (by decide +kernel) l43P43
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l44R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0.000027,0.0009⟩⟩ 0.944).row

private theorem l44P12 : InnerSignedAnnulus.prefixAmount l44R 0.944 9.96 16 12 ≤ 838221 :=
  block_step (off:=0) (len:=12) (v:=0) (w:=838221) (by decide +kernel) (by decide +kernel)

private theorem l44 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0.000027,0.0009⟩⟩ :=
  low_block_row _ 0.944 9.96 0.1617 0.879 11 16 12 838221 (by decide +kernel) (by decide +kernel) l44P12
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s33 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .det 0.000027 l43 l44

private theorem s34 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.258333 s32 s33

theorem MiddleHalfC020 : Valid ⟨⟨0.45,0.5⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := s34

end Borcea.InnerRadial
