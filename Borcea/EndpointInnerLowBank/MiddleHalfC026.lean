import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l52R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l52P16 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 16 ≤ 279033 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=279033) (by decide +kernel) (by decide +kernel)

private theorem l52P32 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 32 ≤ 622099 :=
  block_step (off:=16) (len:=16) (v:=279033) (w:=343066) l52P16 (by decide +kernel)

private theorem l52P48 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 48 ≤ 808325 :=
  block_step (off:=32) (len:=16) (v:=622099) (w:=186226) l52P32 (by decide +kernel)

private theorem l52P64 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 64 ≤ 879057 :=
  block_step (off:=48) (len:=16) (v:=808325) (w:=70732) l52P48 (by decide +kernel)

private theorem l52P80 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 80 ≤ 907574 :=
  block_step (off:=64) (len:=16) (v:=879057) (w:=28517) l52P64 (by decide +kernel)

private theorem l52P96 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 96 ≤ 922216 :=
  block_step (off:=80) (len:=16) (v:=907574) (w:=14642) l52P80 (by decide +kernel)

private theorem l52P112 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 112 ≤ 936822 :=
  block_step (off:=96) (len:=16) (v:=922216) (w:=14606) l52P96 (by decide +kernel)

private theorem l52P114 : InnerSignedAnnulus.prefixAmount l52R 0.973 2.84 128 114 ≤ 939802 :=
  block_step (off:=112) (len:=2) (v:=936822) (w:=2980) l52P112 (by decide +kernel)

private theorem l52 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.0601 0.932 4 128 114 939802 (by decide +kernel) (by decide +kernel) l52P114
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.024 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l53R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l53P16 : InnerSignedAnnulus.prefixAmount l53R 0.973 2.84 64 16 ≤ 452566 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=452566) (by decide +kernel) (by decide +kernel)

private theorem l53P32 : InnerSignedAnnulus.prefixAmount l53R 0.973 2.84 64 32 ≤ 634343 :=
  block_step (off:=16) (len:=16) (v:=452566) (w:=181777) l53P16 (by decide +kernel)

private theorem l53P48 : InnerSignedAnnulus.prefixAmount l53R 0.973 2.84 64 48 ≤ 729330 :=
  block_step (off:=32) (len:=16) (v:=634343) (w:=94987) l53P32 (by decide +kernel)

private theorem l53P53 : InnerSignedAnnulus.prefixAmount l53R 0.973 2.84 64 53 ≤ 803908 :=
  block_step (off:=48) (len:=5) (v:=729330) (w:=74578) l53P48 (by decide +kernel)

private theorem l53 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.196 0.913 4 64 53 803908 (by decide +kernel) (by decide +kernel) l53P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s40 : Valid ⟨⟨0.4,0.425⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .ratio 0.258333 l52 l53

private abbrev l54R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.977).row

private theorem l54P16 : InnerSignedAnnulus.prefixAmount l54R 0.977 2.92 64 16 ≤ 617039 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=617039) (by decide +kernel) (by decide +kernel)

private theorem l54P32 : InnerSignedAnnulus.prefixAmount l54R 0.977 2.92 64 32 ≤ 800920 :=
  block_step (off:=16) (len:=16) (v:=617039) (w:=183881) l54P16 (by decide +kernel)

private theorem l54P48 : InnerSignedAnnulus.prefixAmount l54R 0.977 2.92 64 48 ≤ 846457 :=
  block_step (off:=32) (len:=16) (v:=800920) (w:=45537) l54P32 (by decide +kernel)

private theorem l54P53 : InnerSignedAnnulus.prefixAmount l54R 0.977 2.92 64 53 ≤ 886147 :=
  block_step (off:=48) (len:=5) (v:=846457) (w:=39690) l54P48 (by decide +kernel)

private theorem l54 : Valid ⟨⟨0.4,0.425⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.977 2.92 0.1138 0.913 4 64 53 886147 (by decide +kernel) (by decide +kernel) l54P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s41 : Valid ⟨⟨0.4,0.425⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .degree 350.5 s40 l54

private abbrev l55R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l55P16 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 16 ≤ 114334 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=114334) (by decide +kernel) (by decide +kernel)

private theorem l55P32 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 32 ≤ 327289 :=
  block_step (off:=16) (len:=16) (v:=114334) (w:=212955) l55P16 (by decide +kernel)

private theorem l55P48 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 48 ≤ 531441 :=
  block_step (off:=32) (len:=16) (v:=327289) (w:=204152) l55P32 (by decide +kernel)

private theorem l55P64 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 64 ≤ 689079 :=
  block_step (off:=48) (len:=16) (v:=531441) (w:=157638) l55P48 (by decide +kernel)

private theorem l55P80 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 80 ≤ 796090 :=
  block_step (off:=64) (len:=16) (v:=689079) (w:=107011) l55P64 (by decide +kernel)

private theorem l55P96 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 96 ≤ 861993 :=
  block_step (off:=80) (len:=16) (v:=796090) (w:=65903) l55P80 (by decide +kernel)

private theorem l55P112 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 112 ≤ 899369 :=
  block_step (off:=96) (len:=16) (v:=861993) (w:=37376) l55P96 (by decide +kernel)

private theorem l55P128 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 128 ≤ 919331 :=
  block_step (off:=112) (len:=16) (v:=899369) (w:=19962) l55P112 (by decide +kernel)

private theorem l55P144 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 144 ≤ 931983 :=
  block_step (off:=128) (len:=16) (v:=919331) (w:=12652) l55P128 (by decide +kernel)

private theorem l55P160 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 160 ≤ 940747 :=
  block_step (off:=144) (len:=16) (v:=931983) (w:=8764) l55P144 (by decide +kernel)

private theorem l55P176 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 176 ≤ 946977 :=
  block_step (off:=160) (len:=16) (v:=940747) (w:=6230) l55P160 (by decide +kernel)

private theorem l55P192 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 192 ≤ 951556 :=
  block_step (off:=176) (len:=16) (v:=946977) (w:=4579) l55P176 (by decide +kernel)

private theorem l55P208 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 208 ≤ 956346 :=
  block_step (off:=192) (len:=16) (v:=951556) (w:=4790) l55P192 (by decide +kernel)

private theorem l55P224 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 224 ≤ 964614 :=
  block_step (off:=208) (len:=16) (v:=956346) (w:=8268) l55P208 (by decide +kernel)

private theorem l55P227 : InnerSignedAnnulus.prefixAmount l55R 0.973 2.84 256 227 ≤ 966970 :=
  block_step (off:=224) (len:=3) (v:=964614) (w:=2356) l55P224 (by decide +kernel)

private theorem l55 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.0329 0.923 4 256 227 966970 (by decide +kernel) (by decide +kernel) l55P227
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l56R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l56P16 : InnerSignedAnnulus.prefixAmount l56R 0.973 2.84 64 16 ≤ 496404 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=496404) (by decide +kernel) (by decide +kernel)

private theorem l56P32 : InnerSignedAnnulus.prefixAmount l56R 0.973 2.84 64 32 ≤ 655698 :=
  block_step (off:=16) (len:=16) (v:=496404) (w:=159294) l56P16 (by decide +kernel)

private theorem l56P48 : InnerSignedAnnulus.prefixAmount l56R 0.973 2.84 64 48 ≤ 740009 :=
  block_step (off:=32) (len:=16) (v:=655698) (w:=84311) l56P32 (by decide +kernel)

private theorem l56P53 : InnerSignedAnnulus.prefixAmount l56R 0.973 2.84 64 53 ≤ 830546 :=
  block_step (off:=48) (len:=5) (v:=740009) (w:=90537) l56P48 (by decide +kernel)

private theorem l56 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.1694 0.902 4 64 53 830546 (by decide +kernel) (by decide +kernel) l56P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s42 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .ratio 0.258333 l55 l56

private theorem s43 : Valid ⟨⟨0.4,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .radius 0.425 s41 s42

theorem MiddleHalfC026 : Valid ⟨⟨0.4,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s43

end Borcea.InnerRadial
