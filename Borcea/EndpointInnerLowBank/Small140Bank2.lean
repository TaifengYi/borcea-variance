import Borcea.EndpointInnerLowBank.Small140Bank1
namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l27R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.125⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l27P6 : InnerSignedAnnulus.prefixAmount l27R 0.997 3.4 16 6 ≤ 630089 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=630089) (by decide +kernel) (by decide +kernel)

private theorem l27 : Valid ⟨⟨0.12,0.125⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.3698 0.994 1 16 6 630089 (by decide +kernel) (by decide +kernel) l27P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l28R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.125⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l28P14 : InnerSignedAnnulus.prefixAmount l28R 0.997 3.42 32 14 ≤ 733080 :=
  block_step (off:=0) (len:=14) (v:=0) (w:=733080) (by decide +kernel) (by decide +kernel)

private theorem l28 : Valid ⟨⟨0.12,0.125⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.2668 0.994 1 32 14 733080 (by decide +kernel) (by decide +kernel) l28P14
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s19 : Valid ⟨⟨0.12,0.125⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 959 l27 l28

private abbrev l29R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.125⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l29P7 : InnerSignedAnnulus.prefixAmount l29R 0.997 3.4 16 7 ≤ 659837 :=
  block_step (off:=0) (len:=7) (v:=0) (w:=659837) (by decide +kernel) (by decide +kernel)

private theorem l29 : Valid ⟨⟨0.12,0.125⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.3401 0.991 1 16 7 659837 (by decide +kernel) (by decide +kernel) l29P7
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s20 : Valid ⟨⟨0.12,0.125⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s19 l29

private abbrev l30R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.125,0.1275⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l30P14 : InnerSignedAnnulus.prefixAmount l30R 0.997 3.4 32 14 ≤ 713120 :=
  block_step (off:=0) (len:=14) (v:=0) (w:=713120) (by decide +kernel) (by decide +kernel)

private theorem l30 : Valid ⟨⟨0.125,0.1275⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.2868 0.994 1 32 14 713120 (by decide +kernel) (by decide +kernel) l30P14
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l31R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1275,0.13⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l31P16 : InnerSignedAnnulus.prefixAmount l31R 0.997 3.4 64 16 ≤ 334416 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=334416) (by decide +kernel) (by decide +kernel)

private theorem l31P32 : InnerSignedAnnulus.prefixAmount l31R 0.997 3.4 64 32 ≤ 800357 :=
  block_step (off:=16) (len:=16) (v:=334416) (w:=465941) l31P16 (by decide +kernel)

private theorem l31P33 : InnerSignedAnnulus.prefixAmount l31R 0.997 3.4 64 33 ≤ 823082 :=
  block_step (off:=32) (len:=1) (v:=800357) (w:=22725) l31P32 (by decide +kernel)

private theorem l31 : Valid ⟨⟨0.1275,0.13⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.1768 0.994 1 64 33 823082 (by decide +kernel) (by decide +kernel) l31P33
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s21 : Valid ⟨⟨0.125,0.13⟩,⟨916.5,959⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1275 l30 l31

private abbrev l32R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.125,0.13⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l32P16 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 16 ≤ 30001 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=30001) (by decide +kernel) (by decide +kernel)

private theorem l32P32 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 32 ≤ 107749 :=
  block_step (off:=16) (len:=16) (v:=30001) (w:=77748) l32P16 (by decide +kernel)

private theorem l32P48 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 48 ≤ 216404 :=
  block_step (off:=32) (len:=16) (v:=107749) (w:=108655) l32P32 (by decide +kernel)

private theorem l32P64 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 64 ≤ 341498 :=
  block_step (off:=48) (len:=16) (v:=216404) (w:=125094) l32P48 (by decide +kernel)

private theorem l32P80 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 80 ≤ 471258 :=
  block_step (off:=64) (len:=16) (v:=341498) (w:=129760) l32P64 (by decide +kernel)

private theorem l32P96 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 96 ≤ 596732 :=
  block_step (off:=80) (len:=16) (v:=471258) (w:=125474) l32P80 (by decide +kernel)

private theorem l32P112 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 112 ≤ 711700 :=
  block_step (off:=96) (len:=16) (v:=596732) (w:=114968) l32P96 (by decide +kernel)

private theorem l32P128 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 128 ≤ 812412 :=
  block_step (off:=112) (len:=16) (v:=711700) (w:=100712) l32P112 (by decide +kernel)

private theorem l32P135 : InnerSignedAnnulus.prefixAmount l32R 0.997 3.42 256 135 ≤ 852659 :=
  block_step (off:=128) (len:=7) (v:=812412) (w:=40247) l32P128 (by decide +kernel)

private theorem l32 : Valid ⟨⟨0.125,0.13⟩,⟨959,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.42 0.1473 0.994 1 256 135 852659 (by decide +kernel) (by decide +kernel) l32P135
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.012 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s22 : Valid ⟨⟨0.125,0.13⟩,⟨916.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 959 s21 l32

private abbrev l33R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.125,0.13⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l33P16 : InnerSignedAnnulus.prefixAmount l33R 0.997 3.4 32 16 ≤ 735318 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=735318) (by decide +kernel) (by decide +kernel)

private theorem l33 : Valid ⟨⟨0.125,0.13⟩,⟨916.5,1001⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.4 0.2646 0.991 1 32 16 735318 (by decide +kernel) (by decide +kernel) l33P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s23 : Valid ⟨⟨0.125,0.13⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s22 l33

private theorem s24 : Valid ⟨⟨0.12,0.13⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.125 s20 s23

theorem Small140C018 : Valid ⟨⟨0.12,0.13⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s24

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C016 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := valid_split _ .degree 916.5 Small140C017 Small140C018

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C014 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,1⟩⟩ := valid_split _ .det 0.515 Small140C015 Small140C016

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l34R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ 0.99).row

private theorem l34P16 : InnerSignedAnnulus.prefixAmount l34R 0.99 4.65 64 16 ≤ 381556 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=381556) (by decide +kernel) (by decide +kernel)

private theorem l34P25 : InnerSignedAnnulus.prefixAmount l34R 0.99 4.65 64 25 ≤ 715389 :=
  block_step (off:=16) (len:=9) (v:=381556) (w:=333833) l34P16 (by decide +kernel)

private theorem l34 : Valid ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ :=
  low_block_row _ 0.99 4.65 0.2845 0.989 4 64 25 715389 (by decide +kernel) (by decide +kernel) l34P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l35R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ 0.995).row

private theorem l35P6 : InnerSignedAnnulus.prefixAmount l35R 0.995 4.01 16 6 ≤ 682668 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=682668) (by decide +kernel) (by decide +kernel)

private theorem l35 : Valid ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  low_block_row _ 0.995 4.01 0.3172 0.99 2 16 6 682668 (by decide +kernel) (by decide +kernel) l35P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l36R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ 0.995).row

private theorem l36P16 : InnerSignedAnnulus.prefixAmount l36R 0.995 4.01 128 16 ≤ 114968 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=114968) (by decide +kernel) (by decide +kernel)

private theorem l36P32 : InnerSignedAnnulus.prefixAmount l36R 0.995 4.01 128 32 ≤ 364299 :=
  block_step (off:=16) (len:=16) (v:=114968) (w:=249331) l36P16 (by decide +kernel)

private theorem l36P48 : InnerSignedAnnulus.prefixAmount l36R 0.995 4.01 128 48 ≤ 636446 :=
  block_step (off:=32) (len:=16) (v:=364299) (w:=272147) l36P32 (by decide +kernel)

private theorem l36P57 : InnerSignedAnnulus.prefixAmount l36R 0.995 4.01 128 57 ≤ 773257 :=
  block_step (off:=48) (len:=9) (v:=636446) (w:=136811) l36P48 (by decide +kernel)

private theorem l36 : Valid ⟨⟨0.135,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  low_block_row _ 0.995 4.01 0.2266 0.989 2 128 57 773257 (by decide +kernel) (by decide +kernel) l36P57
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s25 : Valid ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  valid_split _ .radius 0.135 l35 l36

private theorem s26 : Valid ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  valid_split _ .det 0.2725 l34 s25

theorem Small140C021 : Valid ⟨⟨0.13,0.14⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := s26

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l37R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.1325⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l37P14 : InnerSignedAnnulus.prefixAmount l37R 0.997 3.35 32 14 ≤ 712990 :=
  block_step (off:=0) (len:=14) (v:=0) (w:=712990) (by decide +kernel) (by decide +kernel)

private theorem l37 : Valid ⟨⟨0.13,0.1325⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.2869 0.993 1 32 14 712990 (by decide +kernel) (by decide +kernel) l37P14
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l38R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1325,0.135⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l38P16 : InnerSignedAnnulus.prefixAmount l38R 0.997 3.35 64 16 ≤ 331967 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=331967) (by decide +kernel) (by decide +kernel)

private theorem l38P32 : InnerSignedAnnulus.prefixAmount l38R 0.997 3.35 64 32 ≤ 802622 :=
  block_step (off:=16) (len:=16) (v:=331967) (w:=470655) l38P16 (by decide +kernel)

private theorem l38P33 : InnerSignedAnnulus.prefixAmount l38R 0.997 3.35 64 33 ≤ 825895 :=
  block_step (off:=32) (len:=1) (v:=802622) (w:=23273) l38P32 (by decide +kernel)

private theorem l38 : Valid ⟨⟨0.1325,0.135⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.174 0.993 1 64 33 825895 (by decide +kernel) (by decide +kernel) l38P33
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s27 : Valid ⟨⟨0.13,0.135⟩,⟨832,874.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1325 l37 l38

private abbrev l39R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.1325⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l39P16 : InnerSignedAnnulus.prefixAmount l39R 0.997 3.38 64 16 ≤ 333324 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=333324) (by decide +kernel) (by decide +kernel)

private theorem l39P32 : InnerSignedAnnulus.prefixAmount l39R 0.997 3.38 64 32 ≤ 801172 :=
  block_step (off:=16) (len:=16) (v:=333324) (w:=467848) l39P16 (by decide +kernel)

private theorem l39P33 : InnerSignedAnnulus.prefixAmount l39R 0.997 3.38 64 33 ≤ 824123 :=
  block_step (off:=32) (len:=1) (v:=801172) (w:=22951) l39P32 (by decide +kernel)

private theorem l39 : Valid ⟨⟨0.13,0.1325⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.38 0.1758 0.993 1 64 33 824123 (by decide +kernel) (by decide +kernel) l39P33
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l40R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1325,0.135⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l40P16 : InnerSignedAnnulus.prefixAmount l40R 0.997 3.38 64 16 ≤ 340691 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=340691) (by decide +kernel) (by decide +kernel)

private theorem l40P32 : InnerSignedAnnulus.prefixAmount l40R 0.997 3.38 64 32 ≤ 805467 :=
  block_step (off:=16) (len:=16) (v:=340691) (w:=464776) l40P16 (by decide +kernel)

private theorem l40P34 : InnerSignedAnnulus.prefixAmount l40R 0.997 3.38 64 34 ≤ 849810 :=
  block_step (off:=32) (len:=2) (v:=805467) (w:=44343) l40P32 (by decide +kernel)

private theorem l40 : Valid ⟨⟨0.1325,0.135⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.38 0.1501 0.993 1 64 34 849810 (by decide +kernel) (by decide +kernel) l40P34
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s28 : Valid ⟨⟨0.13,0.135⟩,⟨874.5,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1325 l39 l40

private theorem s29 : Valid ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 874.5 s27 s28

private abbrev l41R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l41P16 : InnerSignedAnnulus.prefixAmount l41R 0.997 3.35 32 16 ≤ 741444 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=741444) (by decide +kernel) (by decide +kernel)

private theorem l41 : Valid ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.2585 0.99 1 32 16 741444 (by decide +kernel) (by decide +kernel) l41P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s30 : Valid ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s29 l41

theorem Small140C023 : Valid ⟨⟨0.13,0.135⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s30

end Borcea.InnerRadial
