import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l0R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.000027⟩⟩ 0.885).row

private theorem l0P16 : InnerSignedAnnulus.prefixAmount l0R 0.885 13.28 128 16 ≤ 254338 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=254338) (by decide +kernel) (by decide +kernel)

private theorem l0P32 : InnerSignedAnnulus.prefixAmount l0R 0.885 13.28 128 32 ≤ 623410 :=
  block_step (off:=16) (len:=16) (v:=254338) (w:=369072) l0P16 (by decide +kernel)

private theorem l0P48 : InnerSignedAnnulus.prefixAmount l0R 0.885 13.28 128 48 ≤ 871153 :=
  block_step (off:=32) (len:=16) (v:=623410) (w:=247743) l0P32 (by decide +kernel)

private theorem l0P59 : InnerSignedAnnulus.prefixAmount l0R 0.885 13.28 128 59 ≤ 964431 :=
  block_step (off:=48) (len:=11) (v:=871153) (w:=93278) l0P48 (by decide +kernel)

private theorem l0 : Valid ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.000027⟩⟩ :=
  low_block_row _ 0.885 13.28 0.0355 0.941 1000 128 59 964431 (by decide +kernel) (by decide +kernel) l0P59
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l1R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0.000027,0.0009⟩⟩ 0.926).row

private theorem l1P16 : InnerSignedAnnulus.prefixAmount l1R 0.926 9.81 128 16 ≤ 248421 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=248421) (by decide +kernel) (by decide +kernel)

private theorem l1P32 : InnerSignedAnnulus.prefixAmount l1R 0.926 9.81 128 32 ≤ 594547 :=
  block_step (off:=16) (len:=16) (v:=248421) (w:=346126) l1P16 (by decide +kernel)

private theorem l1P48 : InnerSignedAnnulus.prefixAmount l1R 0.926 9.81 128 48 ≤ 814305 :=
  block_step (off:=32) (len:=16) (v:=594547) (w:=219758) l1P32 (by decide +kernel)

private theorem l1P64 : InnerSignedAnnulus.prefixAmount l1R 0.926 9.81 128 64 ≤ 914062 :=
  block_step (off:=48) (len:=16) (v:=814305) (w:=99757) l1P48 (by decide +kernel)

private theorem l1P80 : InnerSignedAnnulus.prefixAmount l1R 0.926 9.81 128 80 ≤ 960611 :=
  block_step (off:=64) (len:=16) (v:=914062) (w:=46549) l1P64 (by decide +kernel)

private theorem l1P84 : InnerSignedAnnulus.prefixAmount l1R 0.926 9.81 128 84 ≤ 968595 :=
  block_step (off:=80) (len:=4) (v:=960611) (w:=7984) l1P80 (by decide +kernel)

private theorem l1 : Valid ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0.000027,0.0009⟩⟩ :=
  low_block_row _ 0.926 9.81 0.0313 0.941 11 128 84 968595 (by decide +kernel) (by decide +kernel) l1P84
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s0 : Valid ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .det 0.000027 l0 l1

private abbrev l2R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l2P16 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 16 ≤ 245591 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=245591) (by decide +kernel) (by decide +kernel)

private theorem l2P32 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 32 ≤ 581074 :=
  block_step (off:=16) (len:=16) (v:=245591) (w:=335483) l2P16 (by decide +kernel)

private theorem l2P48 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 48 ≤ 788376 :=
  block_step (off:=32) (len:=16) (v:=581074) (w:=207302) l2P32 (by decide +kernel)

private theorem l2P64 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 64 ≤ 879385 :=
  block_step (off:=48) (len:=16) (v:=788376) (w:=91009) l2P48 (by decide +kernel)

private theorem l2P80 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 80 ≤ 920370 :=
  block_step (off:=64) (len:=16) (v:=879385) (w:=40985) l2P64 (by decide +kernel)

private theorem l2P96 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 96 ≤ 942696 :=
  block_step (off:=80) (len:=16) (v:=920370) (w:=22326) l2P80 (by decide +kernel)

private theorem l2P112 : InnerSignedAnnulus.prefixAmount l2R 0.946 6.33 128 112 ≤ 962927 :=
  block_step (off:=96) (len:=16) (v:=942696) (w:=20231) l2P96 (by decide +kernel)

private theorem l2 : Valid ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.037 0.941 8 128 112 962927 (by decide +kernel) (by decide +kernel) l2P112
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s1 : Valid ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .det 0.0009 s0 l2

theorem MiddleSeamC005 : Valid ⟨⟨0.38,0.4⟩,⟨300,325.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := s1

end Borcea.InnerRadial
