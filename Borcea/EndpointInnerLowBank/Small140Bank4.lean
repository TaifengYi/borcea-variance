import Borcea.EndpointInnerLowBank.Small140Bank3
namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l53R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ 0.991).row

private theorem l53P16 : InnerSignedAnnulus.prefixAmount l53R 0.991 4.06 64 16 ≤ 370715 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=370715) (by decide +kernel) (by decide +kernel)

private theorem l53P30 : InnerSignedAnnulus.prefixAmount l53R 0.991 4.06 64 30 ≤ 799716 :=
  block_step (off:=16) (len:=14) (v:=370715) (w:=429001) l53P16 (by decide +kernel)

private theorem l53 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  low_block_row _ 0.991 4.06 0.2002 0.992 4 64 30 799716 (by decide +kernel) (by decide +kernel) l53P30
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l54R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.1375⟩,⟨916.5,959⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l54P16 : InnerSignedAnnulus.prefixAmount l54R 0.997 3.4 64 16 ≤ 356338 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=356338) (by decide +kernel) (by decide +kernel)

private theorem l54P32 : InnerSignedAnnulus.prefixAmount l54R 0.997 3.4 64 32 ≤ 810444 :=
  block_step (off:=16) (len:=16) (v:=356338) (w:=454106) l54P16 (by decide +kernel)

private theorem l54 : Valid ⟨⟨0.135,0.1375⟩,⟨916.5,959⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.1895 0.994 1 64 32 810444 (by decide +kernel) (by decide +kernel) l54P32
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l55R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1375,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l55P16 : InnerSignedAnnulus.prefixAmount l55R 0.997 3.4 64 16 ≤ 363286 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=363286) (by decide +kernel) (by decide +kernel)

private theorem l55P32 : InnerSignedAnnulus.prefixAmount l55R 0.997 3.4 64 32 ≤ 812273 :=
  block_step (off:=16) (len:=16) (v:=363286) (w:=448987) l55P16 (by decide +kernel)

private theorem l55P36 : InnerSignedAnnulus.prefixAmount l55R 0.997 3.4 64 36 ≤ 887390 :=
  block_step (off:=32) (len:=4) (v:=812273) (w:=75117) l55P32 (by decide +kernel)

private theorem l55 : Valid ⟨⟨0.1375,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.1125 0.994 1 64 36 887390 (by decide +kernel) (by decide +kernel) l55P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s40 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1375 l54 l55

private abbrev l56R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l56P16 : InnerSignedAnnulus.prefixAmount l56R 0.997 3.4 32 16 ≤ 777829 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=777829) (by decide +kernel) (by decide +kernel)

private theorem l56P17 : InnerSignedAnnulus.prefixAmount l56R 0.997 3.4 32 17 ≤ 821470 :=
  block_step (off:=16) (len:=1) (v:=777829) (w:=43641) l56P16 (by decide +kernel)

private theorem l56 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.1784 0.992 1 32 17 821470 (by decide +kernel) (by decide +kernel) l56P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s41 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.239583 s40 l56

private theorem s42 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .det 0.515 l53 s41

private abbrev l57R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ 0.991).row

private theorem l57P16 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 16 ≤ 34252 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=34252) (by decide +kernel) (by decide +kernel)

private theorem l57P32 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 32 ≤ 120972 :=
  block_step (off:=16) (len:=16) (v:=34252) (w:=86720) l57P16 (by decide +kernel)

private theorem l57P48 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 48 ≤ 238814 :=
  block_step (off:=32) (len:=16) (v:=120972) (w:=117842) l57P32 (by decide +kernel)

private theorem l57P64 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 64 ≤ 370347 :=
  block_step (off:=48) (len:=16) (v:=238814) (w:=131533) l57P48 (by decide +kernel)

private theorem l57P80 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 80 ≤ 502243 :=
  block_step (off:=64) (len:=16) (v:=370347) (w:=131896) l57P64 (by decide +kernel)

private theorem l57P96 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 96 ≤ 625160 :=
  block_step (off:=80) (len:=16) (v:=502243) (w:=122917) l57P80 (by decide +kernel)

private theorem l57P112 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 112 ≤ 733361 :=
  block_step (off:=96) (len:=16) (v:=625160) (w:=108201) l57P96 (by decide +kernel)

private theorem l57P128 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 128 ≤ 824117 :=
  block_step (off:=112) (len:=16) (v:=733361) (w:=90756) l57P112 (by decide +kernel)

private theorem l57P130 : InnerSignedAnnulus.prefixAmount l57R 0.991 4.08 256 130 ≤ 834286 :=
  block_step (off:=128) (len:=2) (v:=824117) (w:=10169) l57P128 (by decide +kernel)

private theorem l57 : Valid ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  low_block_row _ 0.991 4.08 0.1656 0.992 4 256 130 834286 (by decide +kernel) (by decide +kernel) l57P130
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l58R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.1375⟩,⟨959,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l58P16 : InnerSignedAnnulus.prefixAmount l58R 0.997 3.42 64 16 ≤ 364025 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=364025) (by decide +kernel) (by decide +kernel)

private theorem l58P32 : InnerSignedAnnulus.prefixAmount l58R 0.997 3.42 64 32 ≤ 809934 :=
  block_step (off:=16) (len:=16) (v:=364025) (w:=445909) l58P16 (by decide +kernel)

private theorem l58P36 : InnerSignedAnnulus.prefixAmount l58R 0.997 3.42 64 36 ≤ 883921 :=
  block_step (off:=32) (len:=4) (v:=809934) (w:=73987) l58P32 (by decide +kernel)

private theorem l58 : Valid ⟨⟨0.135,0.1375⟩,⟨959,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.116 0.994 1 64 36 883921 (by decide +kernel) (by decide +kernel) l58P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l59R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1375,0.14⟩,⟨959,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l59P16 : InnerSignedAnnulus.prefixAmount l59R 0.997 3.42 64 16 ≤ 370856 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=370856) (by decide +kernel) (by decide +kernel)

private theorem l59P32 : InnerSignedAnnulus.prefixAmount l59R 0.997 3.42 64 32 ≤ 810833 :=
  block_step (off:=16) (len:=16) (v:=370856) (w:=439977) l59P16 (by decide +kernel)

private theorem l59P37 : InnerSignedAnnulus.prefixAmount l59R 0.997 3.42 64 37 ≤ 897588 :=
  block_step (off:=32) (len:=5) (v:=810833) (w:=86755) l59P32 (by decide +kernel)

private theorem l59 : Valid ⟨⟨0.1375,0.14⟩,⟨959,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.1023 0.994 1 64 37 897588 (by decide +kernel) (by decide +kernel) l59P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s43 : Valid ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1375 l58 l59

private abbrev l60R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l60P16 : InnerSignedAnnulus.prefixAmount l60R 0.997 3.42 32 16 ≤ 774298 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=774298) (by decide +kernel) (by decide +kernel)

private theorem l60P17 : InnerSignedAnnulus.prefixAmount l60R 0.997 3.42 32 17 ≤ 815791 :=
  block_step (off:=16) (len:=1) (v:=774298) (w:=41493) l60P16 (by decide +kernel)

private theorem l60 : Valid ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.1841 0.992 1 32 17 815791 (by decide +kernel) (by decide +kernel) l60P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s44 : Valid ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.239583 s43 l60

private theorem s45 : Valid ⟨⟨0.135,0.14⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .det 0.515 l57 s44

private theorem s46 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .degree 959 s42 s45

theorem Small140C028 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := s46

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l61R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ 0.991).row

private theorem l61P16 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 16 ≤ 31618 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=31618) (by decide +kernel) (by decide +kernel)

private theorem l61P32 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 32 ≤ 104826 :=
  block_step (off:=16) (len:=16) (v:=31618) (w:=73208) l61P16 (by decide +kernel)

private theorem l61P48 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 48 ≤ 198127 :=
  block_step (off:=32) (len:=16) (v:=104826) (w:=93301) l61P32 (by decide +kernel)

private theorem l61P64 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 64 ≤ 299465 :=
  block_step (off:=48) (len:=16) (v:=198127) (w:=101338) l61P48 (by decide +kernel)

private theorem l61P80 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 80 ≤ 402190 :=
  block_step (off:=64) (len:=16) (v:=299465) (w:=102725) l61P64 (by decide +kernel)

private theorem l61P96 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 96 ≤ 502756 :=
  block_step (off:=80) (len:=16) (v:=402190) (w:=100566) l61P80 (by decide +kernel)

private theorem l61P112 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 112 ≤ 599405 :=
  block_step (off:=96) (len:=16) (v:=502756) (w:=96649) l61P96 (by decide +kernel)

private theorem l61P128 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 128 ≤ 691400 :=
  block_step (off:=112) (len:=16) (v:=599405) (w:=91995) l61P112 (by decide +kernel)

private theorem l61P144 : InnerSignedAnnulus.prefixAmount l61R 0.991 3.4 256 144 ≤ 783271 :=
  block_step (off:=128) (len:=16) (v:=691400) (w:=91871) l61P128 (by decide +kernel)

private theorem l61 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.991 3.4 0.2166 0.989 4 256 144 783271 (by decide +kernel) (by decide +kernel) l61P144
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.009 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem Small140C029 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.03,1⟩⟩ := l61

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C027 : Valid ⟨⟨0.135,0.14⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := valid_split _ .ratio 0.3125 Small140C028 Small140C029

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C025 : Valid ⟨⟨0.13,0.14⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := valid_split _ .radius 0.135 Small140C026 Small140C027

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C019 : Valid ⟨⟨0.13,0.14⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := valid_split _ .degree 916.5 Small140C020 Small140C025

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C013 : Valid ⟨⟨0.12,0.14⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := valid_split _ .radius 0.13 Small140C014 Small140C019

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l62R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l62P16 : InnerSignedAnnulus.prefixAmount l62R 0.99 3.35 32 16 ≤ 661193 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=661193) (by decide +kernel) (by decide +kernel)

private theorem l62P19 : InnerSignedAnnulus.prefixAmount l62R 0.99 3.35 32 19 ≤ 781192 :=
  block_step (off:=16) (len:=3) (v:=661193) (w:=119999) l62P16 (by decide +kernel)

private theorem l62 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.99 3.35 0.2187 0.985 4 32 19 781192 (by decide +kernel) (by decide +kernel) l62P19
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l63R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.14⟩,⟨832,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l63P16 : InnerSignedAnnulus.prefixAmount l63R 0.99 3.35 64 16 ≤ 283339 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=283339) (by decide +kernel) (by decide +kernel)

private theorem l63P32 : InnerSignedAnnulus.prefixAmount l63R 0.99 3.35 64 32 ≤ 629793 :=
  block_step (off:=16) (len:=16) (v:=283339) (w:=346454) l63P16 (by decide +kernel)

private theorem l63P45 : InnerSignedAnnulus.prefixAmount l63R 0.99 3.35 64 45 ≤ 852242 :=
  block_step (off:=32) (len:=13) (v:=629793) (w:=222449) l63P32 (by decide +kernel)

private theorem l63 : Valid ⟨⟨0.13,0.14⟩,⟨832,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.99 3.35 0.1477 0.983 4 64 45 852242 (by decide +kernel) (by decide +kernel) l63P45
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.012 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s47 : Valid ⟨⟨0.12,0.14⟩,⟨832,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .radius 0.13 l62 l63

theorem Small140C030 : Valid ⟨⟨0.12,0.14⟩,⟨832,1001⟩,⟨0.458333,0.75⟩,⟨0.03,1⟩⟩ := s47

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C012 : Valid ⟨⟨0.12,0.14⟩,⟨832,1001⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := valid_split _ .ratio 0.458333 Small140C013 Small140C030

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C002 : Valid ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := valid_split _ .degree 832 Small140C003 Small140C012

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C000 : Valid ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0,1⟩⟩ := valid_split _ .det 0.03 Small140C001 Small140C002

end Borcea.InnerRadial
