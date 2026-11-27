import Borcea.EndpointInnerLowBank.Small140Bank2
namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l42R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.1375⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l42P16 : InnerSignedAnnulus.prefixAmount l42R 0.997 3.35 64 16 ≤ 339235 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=339235) (by decide +kernel) (by decide +kernel)

private theorem l42P32 : InnerSignedAnnulus.prefixAmount l42R 0.997 3.35 64 32 ≤ 807122 :=
  block_step (off:=16) (len:=16) (v:=339235) (w:=467887) l42P16 (by decide +kernel)

private theorem l42P34 : InnerSignedAnnulus.prefixAmount l42R 0.997 3.35 64 34 ≤ 852167 :=
  block_step (off:=32) (len:=2) (v:=807122) (w:=45045) l42P32 (by decide +kernel)

private theorem l42 : Valid ⟨⟨0.135,0.1375⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.1477 0.993 1 64 34 852167 (by decide +kernel) (by decide +kernel) l42P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l43R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1375,0.14⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l43P16 : InnerSignedAnnulus.prefixAmount l43R 0.997 3.35 128 16 ≤ 108798 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=108798) (by decide +kernel) (by decide +kernel)

private theorem l43P32 : InnerSignedAnnulus.prefixAmount l43R 0.997 3.35 128 32 ≤ 341633 :=
  block_step (off:=16) (len:=16) (v:=108798) (w:=232835) l43P16 (by decide +kernel)

private theorem l43P48 : InnerSignedAnnulus.prefixAmount l43R 0.997 3.35 128 48 ≤ 591406 :=
  block_step (off:=32) (len:=16) (v:=341633) (w:=249773) l43P32 (by decide +kernel)

private theorem l43P64 : InnerSignedAnnulus.prefixAmount l43R 0.997 3.35 128 64 ≤ 797985 :=
  block_step (off:=48) (len:=16) (v:=591406) (w:=206579) l43P48 (by decide +kernel)

private theorem l43P69 : InnerSignedAnnulus.prefixAmount l43R 0.997 3.35 128 69 ≤ 851818 :=
  block_step (off:=64) (len:=5) (v:=797985) (w:=53833) l43P64 (by decide +kernel)

private theorem l43 : Valid ⟨⟨0.1375,0.14⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.1481 0.992 1 128 69 851818 (by decide +kernel) (by decide +kernel) l43P69
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s31 : Valid ⟨⟨0.135,0.14⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1375 l42 l43

private abbrev l44R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.1375⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l44P16 : InnerSignedAnnulus.prefixAmount l44R 0.997 3.38 64 16 ≤ 347894 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=347894) (by decide +kernel) (by decide +kernel)

private theorem l44P32 : InnerSignedAnnulus.prefixAmount l44R 0.997 3.38 64 32 ≤ 808984 :=
  block_step (off:=16) (len:=16) (v:=347894) (w:=461090) l44P16 (by decide +kernel)

private theorem l44P34 : InnerSignedAnnulus.prefixAmount l44R 0.997 3.38 64 34 ≤ 851935 :=
  block_step (off:=32) (len:=2) (v:=808984) (w:=42951) l44P32 (by decide +kernel)

private theorem l44 : Valid ⟨⟨0.135,0.1375⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.38 0.148 0.993 1 64 34 851935 (by decide +kernel) (by decide +kernel) l44P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l45R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1375,0.14⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l45P16 : InnerSignedAnnulus.prefixAmount l45R 0.997 3.38 64 16 ≤ 354933 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=354933) (by decide +kernel) (by decide +kernel)

private theorem l45P32 : InnerSignedAnnulus.prefixAmount l45R 0.997 3.38 64 32 ≤ 811756 :=
  block_step (off:=16) (len:=16) (v:=354933) (w:=456823) l45P16 (by decide +kernel)

private theorem l45P35 : InnerSignedAnnulus.prefixAmount l45R 0.997 3.38 64 35 ≤ 873616 :=
  block_step (off:=32) (len:=3) (v:=811756) (w:=61860) l45P32 (by decide +kernel)

private theorem l45 : Valid ⟨⟨0.1375,0.14⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.38 0.1263 0.992 1 64 35 873616 (by decide +kernel) (by decide +kernel) l45P35
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s32 : Valid ⟨⟨0.135,0.14⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1375 l44 l45

private theorem s33 : Valid ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 874.5 s31 s32

private abbrev l46R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l46P16 : InnerSignedAnnulus.prefixAmount l46R 0.997 3.35 64 16 ≤ 298837 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=298837) (by decide +kernel) (by decide +kernel)

private theorem l46P32 : InnerSignedAnnulus.prefixAmount l46R 0.997 3.35 64 32 ≤ 718084 :=
  block_step (off:=16) (len:=16) (v:=298837) (w:=419247) l46P16 (by decide +kernel)

private theorem l46P33 : InnerSignedAnnulus.prefixAmount l46R 0.997 3.35 64 33 ≤ 742830 :=
  block_step (off:=32) (len:=1) (v:=718084) (w:=24746) l46P32 (by decide +kernel)

private theorem l46 : Valid ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.2571 0.989 1 64 33 742830 (by decide +kernel) (by decide +kernel) l46P33
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s34 : Valid ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s33 l46

theorem Small140C024 : Valid ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s34

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C022 : Valid ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := valid_split _ .radius 0.135 Small140C023 Small140C024

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C020 : Valid ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := valid_split _ .det 0.515 Small140C021 Small140C022

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l47R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ 0.991).row

private theorem l47P16 : InnerSignedAnnulus.prefixAmount l47R 0.991 4.06 128 16 ≤ 116281 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=116281) (by decide +kernel) (by decide +kernel)

private theorem l47P32 : InnerSignedAnnulus.prefixAmount l47R 0.991 4.06 128 32 ≤ 366751 :=
  block_step (off:=16) (len:=16) (v:=116281) (w:=250470) l47P16 (by decide +kernel)

private theorem l47P48 : InnerSignedAnnulus.prefixAmount l47R 0.991 4.06 128 48 ≤ 637727 :=
  block_step (off:=32) (len:=16) (v:=366751) (w:=270976) l47P32 (by decide +kernel)

private theorem l47P58 : InnerSignedAnnulus.prefixAmount l47R 0.991 4.06 128 58 ≤ 786687 :=
  block_step (off:=48) (len:=10) (v:=637727) (w:=148960) l47P48 (by decide +kernel)

private theorem l47 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  low_block_row _ 0.991 4.06 0.2132 0.993 4 128 58 786687 (by decide +kernel) (by decide +kernel) l47P58
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.009 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.007 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l48R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.1325⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l48P16 : InnerSignedAnnulus.prefixAmount l48R 0.997 3.4 64 16 ≤ 341894 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=341894) (by decide +kernel) (by decide +kernel)

private theorem l48P32 : InnerSignedAnnulus.prefixAmount l48R 0.997 3.4 64 32 ≤ 804511 :=
  block_step (off:=16) (len:=16) (v:=341894) (w:=462617) l48P16 (by decide +kernel)

private theorem l48P34 : InnerSignedAnnulus.prefixAmount l48R 0.997 3.4 64 34 ≤ 848350 :=
  block_step (off:=32) (len:=2) (v:=804511) (w:=43839) l48P32 (by decide +kernel)

private theorem l48 : Valid ⟨⟨0.13,0.1325⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.1516 0.993 1 64 34 848350 (by decide +kernel) (by decide +kernel) l48P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l49R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1325,0.135⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l49P16 : InnerSignedAnnulus.prefixAmount l49R 0.997 3.4 64 16 ≤ 349204 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=349204) (by decide +kernel) (by decide +kernel)

private theorem l49P32 : InnerSignedAnnulus.prefixAmount l49R 0.997 3.4 64 32 ≤ 807864 :=
  block_step (off:=16) (len:=16) (v:=349204) (w:=458660) l49P16 (by decide +kernel)

private theorem l49P34 : InnerSignedAnnulus.prefixAmount l49R 0.997 3.4 64 34 ≤ 850268 :=
  block_step (off:=32) (len:=2) (v:=807864) (w:=42404) l49P32 (by decide +kernel)

private theorem l49 : Valid ⟨⟨0.1325,0.135⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.1496 0.993 1 64 34 850268 (by decide +kernel) (by decide +kernel) l49P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s35 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1325 l48 l49

private abbrev l50R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.1325⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l50P16 : InnerSignedAnnulus.prefixAmount l50R 0.997 3.42 64 16 ≤ 349764 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=349764) (by decide +kernel) (by decide +kernel)

private theorem l50P32 : InnerSignedAnnulus.prefixAmount l50R 0.997 3.42 64 32 ≤ 805865 :=
  block_step (off:=16) (len:=16) (v:=349764) (w:=456101) l50P16 (by decide +kernel)

private theorem l50P34 : InnerSignedAnnulus.prefixAmount l50R 0.997 3.42 64 34 ≤ 847779 :=
  block_step (off:=32) (len:=2) (v:=805865) (w:=41914) l50P32 (by decide +kernel)

private theorem l50 : Valid ⟨⟨0.13,0.1325⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.1521 0.993 1 64 34 847779 (by decide +kernel) (by decide +kernel) l50P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l51R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1325,0.135⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l51P16 : InnerSignedAnnulus.prefixAmount l51R 0.997 3.42 64 16 ≤ 356992 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=356992) (by decide +kernel) (by decide +kernel)

private theorem l51P32 : InnerSignedAnnulus.prefixAmount l51R 0.997 3.42 64 32 ≤ 808288 :=
  block_step (off:=16) (len:=16) (v:=356992) (w:=451296) l51P16 (by decide +kernel)

private theorem l51P34 : InnerSignedAnnulus.prefixAmount l51R 0.997 3.42 64 34 ≤ 848695 :=
  block_step (off:=32) (len:=2) (v:=808288) (w:=40407) l51P32 (by decide +kernel)

private theorem l51 : Valid ⟨⟨0.1325,0.135⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.1512 0.993 1 64 34 848695 (by decide +kernel) (by decide +kernel) l51P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s36 : Valid ⟨⟨0.13,0.135⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1325 l50 l51

private theorem s37 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 959 s35 s36

private theorem s38 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .det 0.515 l47 s37

private abbrev l52R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ 0.991).row

private theorem l52P16 : InnerSignedAnnulus.prefixAmount l52R 0.991 3.4 64 16 ≤ 300271 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=300271) (by decide +kernel) (by decide +kernel)

private theorem l52P32 : InnerSignedAnnulus.prefixAmount l52R 0.991 3.4 64 32 ≤ 715470 :=
  block_step (off:=16) (len:=16) (v:=300271) (w:=415199) l52P16 (by decide +kernel)

private theorem l52P35 : InnerSignedAnnulus.prefixAmount l52R 0.991 3.4 64 35 ≤ 788774 :=
  block_step (off:=32) (len:=3) (v:=715470) (w:=73304) l52P32 (by decide +kernel)

private theorem l52 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.991 3.4 0.2111 0.99 4 64 35 788774 (by decide +kernel) (by decide +kernel) l52P35
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.009 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s39 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s38 l52

theorem Small140C026 : Valid ⟨⟨0.13,0.135⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := s39

end Borcea.InnerRadial
