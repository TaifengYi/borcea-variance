import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l5R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.853).row

private theorem l5P16 : InnerSignedAnnulus.prefixAmount l5R 0.853 9.81 128 16 ≤ 228047 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=228047) (by decide +kernel) (by decide +kernel)

private theorem l5P32 : InnerSignedAnnulus.prefixAmount l5R 0.853 9.81 128 32 ≤ 515928 :=
  block_step (off:=16) (len:=16) (v:=228047) (w:=287881) l5P16 (by decide +kernel)

private theorem l5P48 : InnerSignedAnnulus.prefixAmount l5R 0.853 9.81 128 48 ≤ 718265 :=
  block_step (off:=32) (len:=16) (v:=515928) (w:=202337) l5P32 (by decide +kernel)

private theorem l5P64 : InnerSignedAnnulus.prefixAmount l5R 0.853 9.81 128 64 ≤ 846830 :=
  block_step (off:=48) (len:=16) (v:=718265) (w:=128565) l5P48 (by decide +kernel)

private theorem l5P78 : InnerSignedAnnulus.prefixAmount l5R 0.853 9.81 128 78 ≤ 940083 :=
  block_step (off:=64) (len:=14) (v:=846830) (w:=93253) l5P64 (by decide +kernel)

private theorem l5 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.853 9.81 0.0598 0.924 1000 128 78 940083 (by decide +kernel) (by decide +kernel) l5P78
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l6R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l6P16 : InnerSignedAnnulus.prefixAmount l6R 0.946 6.33 64 16 ≤ 469368 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=469368) (by decide +kernel) (by decide +kernel)

private theorem l6P32 : InnerSignedAnnulus.prefixAmount l6R 0.946 6.33 64 32 ≤ 707353 :=
  block_step (off:=16) (len:=16) (v:=469368) (w:=237985) l6P16 (by decide +kernel)

private theorem l6P48 : InnerSignedAnnulus.prefixAmount l6R 0.946 6.33 64 48 ≤ 840977 :=
  block_step (off:=32) (len:=16) (v:=707353) (w:=133624) l6P32 (by decide +kernel)

private theorem l6P50 : InnerSignedAnnulus.prefixAmount l6R 0.946 6.33 64 50 ≤ 865991 :=
  block_step (off:=48) (len:=2) (v:=840977) (w:=25014) l6P48 (by decide +kernel)

private theorem l6 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.1339 0.924 8 64 50 865991 (by decide +kernel) (by decide +kernel) l6P50
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s3 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .det 0.0009 l5 l6

theorem MiddleSeamC007 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ := s3

end Borcea.InnerRadial
