import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l45R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l45P16 : InnerSignedAnnulus.prefixAmount l45R 0.946 6.33 64 16 ≤ 655357 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=655357) (by decide +kernel) (by decide +kernel)

private theorem l45P32 : InnerSignedAnnulus.prefixAmount l45R 0.946 6.33 64 32 ≤ 851221 :=
  block_step (off:=16) (len:=16) (v:=655357) (w:=195864) l45P16 (by decide +kernel)

private theorem l45P48 : InnerSignedAnnulus.prefixAmount l45R 0.946 6.33 64 48 ≤ 877962 :=
  block_step (off:=32) (len:=16) (v:=851221) (w:=26741) l45P32 (by decide +kernel)

private theorem l45P57 : InnerSignedAnnulus.prefixAmount l45R 0.946 6.33 64 57 ≤ 898955 :=
  block_step (off:=48) (len:=9) (v:=877962) (w:=20993) l45P48 (by decide +kernel)

private theorem l45 : Valid ⟨⟨0.45,0.475⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.1009 0.913 8 64 57 898955 (by decide +kernel) (by decide +kernel) l45P57
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l46R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l46P16 : InnerSignedAnnulus.prefixAmount l46R 0.946 6.33 32 16 ≤ 884932 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=884932) (by decide +kernel) (by decide +kernel)

private theorem l46P28 : InnerSignedAnnulus.prefixAmount l46R 0.946 6.33 32 28 ≤ 927946 :=
  block_step (off:=16) (len:=12) (v:=884932) (w:=43014) l46P16 (by decide +kernel)

private theorem l46 : Valid ⟨⟨0.475,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.072 0.903 8 32 28 927946 (by decide +kernel) (by decide +kernel) l46P28
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s35 : Valid ⟨⟨0.45,0.5⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .radius 0.475 l45 l46

private abbrev l47R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.5⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.954).row

private theorem l47P16 : InnerSignedAnnulus.prefixAmount l47R 0.954 6.41 64 16 ≤ 681896 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=681896) (by decide +kernel) (by decide +kernel)

private theorem l47P32 : InnerSignedAnnulus.prefixAmount l47R 0.954 6.41 64 32 ≤ 825235 :=
  block_step (off:=16) (len:=16) (v:=681896) (w:=143339) l47P16 (by decide +kernel)

private theorem l47P48 : InnerSignedAnnulus.prefixAmount l47R 0.954 6.41 64 48 ≤ 839803 :=
  block_step (off:=32) (len:=16) (v:=825235) (w:=14568) l47P32 (by decide +kernel)

private theorem l47P57 : InnerSignedAnnulus.prefixAmount l47R 0.954 6.41 64 57 ≤ 859691 :=
  block_step (off:=48) (len:=9) (v:=839803) (w:=19888) l47P48 (by decide +kernel)

private theorem l47 : Valid ⟨⟨0.45,0.5⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.954 6.41 0.1402 0.903 8 64 57 859691 (by decide +kernel) (by decide +kernel) l47P57
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s36 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .degree 350.5 s35 l47

private abbrev l48R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l48P16 : InnerSignedAnnulus.prefixAmount l48R 0.946 6.33 64 16 ≤ 495010 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=495010) (by decide +kernel) (by decide +kernel)

private theorem l48P32 : InnerSignedAnnulus.prefixAmount l48R 0.946 6.33 64 32 ≤ 633563 :=
  block_step (off:=16) (len:=16) (v:=495010) (w:=138553) l48P16 (by decide +kernel)

private theorem l48P48 : InnerSignedAnnulus.prefixAmount l48R 0.946 6.33 64 48 ≤ 721799 :=
  block_step (off:=32) (len:=16) (v:=633563) (w:=88236) l48P32 (by decide +kernel)

private theorem l48P52 : InnerSignedAnnulus.prefixAmount l48R 0.946 6.33 64 52 ≤ 811406 :=
  block_step (off:=48) (len:=4) (v:=721799) (w:=89607) l48P48 (by decide +kernel)

private theorem l48 : Valid ⟨⟨0.45,0.475⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.1885 0.891 8 64 52 811406 (by decide +kernel) (by decide +kernel) l48P52
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l49R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l49P16 : InnerSignedAnnulus.prefixAmount l49R 0.946 6.33 64 16 ≤ 470212 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=470212) (by decide +kernel) (by decide +kernel)

private theorem l49P32 : InnerSignedAnnulus.prefixAmount l49R 0.946 6.33 64 32 ≤ 575412 :=
  block_step (off:=16) (len:=16) (v:=470212) (w:=105200) l49P16 (by decide +kernel)

private theorem l49P48 : InnerSignedAnnulus.prefixAmount l49R 0.946 6.33 64 48 ≤ 656361 :=
  block_step (off:=32) (len:=16) (v:=575412) (w:=80949) l49P32 (by decide +kernel)

private theorem l49P52 : InnerSignedAnnulus.prefixAmount l49R 0.946 6.33 64 52 ≤ 782127 :=
  block_step (off:=48) (len:=4) (v:=656361) (w:=125766) l49P48 (by decide +kernel)

private theorem l49 : Valid ⟨⟨0.475,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  low_block_row _ 0.946 6.33 0.2178 0.879 8 64 52 782127 (by decide +kernel) (by decide +kernel) l49P52
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s37 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .radius 0.475 l48 l49

private theorem s38 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ :=
  valid_split _ .ratio 0.258333 s36 s37

theorem MiddleHalfC022 : Valid ⟨⟨0.45,0.5⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.0009,0.03⟩⟩ := s38

end Borcea.InnerRadial
