import Borcea.EndpointInnerLowBank.Small140Bank0
namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l11R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨747.5,790⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l11P6 : InnerSignedAnnulus.prefixAmount l11R 0.997 3.3 16 6 ≤ 621205 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=621205) (by decide +kernel) (by decide +kernel)

private theorem l11 : Valid ⟨⟨0.13,0.135⟩,⟨747.5,790⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.3 0.3787 0.99 1 16 6 621205 (by decide +kernel) (by decide +kernel) l11P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l12R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨790,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l12P16 : InnerSignedAnnulus.prefixAmount l12R 0.997 3.33 64 16 ≤ 327249 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=327249) (by decide +kernel) (by decide +kernel)

private theorem l12P28 : InnerSignedAnnulus.prefixAmount l12R 0.997 3.33 64 28 ≤ 711045 :=
  block_step (off:=16) (len:=12) (v:=327249) (w:=383796) l12P16 (by decide +kernel)

private theorem l12 : Valid ⟨⟨0.13,0.135⟩,⟨790,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.33 0.2889 0.99 1 64 28 711045 (by decide +kernel) (by decide +kernel) l12P28
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s7 : Valid ⟨⟨0.13,0.135⟩,⟨747.5,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 790 l11 l12

private abbrev l13R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.1375⟩,⟨747.5,790⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l13P14 : InnerSignedAnnulus.prefixAmount l13R 0.997 3.3 32 14 ≤ 710509 :=
  block_step (off:=0) (len:=14) (v:=0) (w:=710509) (by decide +kernel) (by decide +kernel)

private theorem l13 : Valid ⟨⟨0.135,0.1375⟩,⟨747.5,790⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.3 0.2894 0.993 1 32 14 710509 (by decide +kernel) (by decide +kernel) l13P14
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l14R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1375,0.14⟩,⟨747.5,790⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l14P16 : InnerSignedAnnulus.prefixAmount l14R 0.997 3.3 64 16 ≤ 327241 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=327241) (by decide +kernel) (by decide +kernel)

private theorem l14P29 : InnerSignedAnnulus.prefixAmount l14R 0.997 3.3 64 29 ≤ 726375 :=
  block_step (off:=16) (len:=13) (v:=327241) (w:=399134) l14P16 (by decide +kernel)

private theorem l14 : Valid ⟨⟨0.1375,0.14⟩,⟨747.5,790⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.3 0.2735 0.992 1 64 29 726375 (by decide +kernel) (by decide +kernel) l14P29
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s8 : Valid ⟨⟨0.135,0.14⟩,⟨747.5,790⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1375 l13 l14

private abbrev l15R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨747.5,790⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l15P7 : InnerSignedAnnulus.prefixAmount l15R 0.997 3.3 16 7 ≤ 641069 :=
  block_step (off:=0) (len:=7) (v:=0) (w:=641069) (by decide +kernel) (by decide +kernel)

private theorem l15 : Valid ⟨⟨0.135,0.14⟩,⟨747.5,790⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.3 0.3588 0.989 1 16 7 641069 (by decide +kernel) (by decide +kernel) l15P7
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s9 : Valid ⟨⟨0.135,0.14⟩,⟨747.5,790⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s8 l15

private abbrev l16R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.1375⟩,⟨790,832⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l16P16 : InnerSignedAnnulus.prefixAmount l16R 0.997 3.33 64 16 ≤ 329769 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=329769) (by decide +kernel) (by decide +kernel)

private theorem l16P30 : InnerSignedAnnulus.prefixAmount l16R 0.997 3.33 64 30 ≤ 753031 :=
  block_step (off:=16) (len:=14) (v:=329769) (w:=423262) l16P16 (by decide +kernel)

private theorem l16 : Valid ⟨⟨0.135,0.1375⟩,⟨790,832⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.33 0.2469 0.993 1 64 30 753031 (by decide +kernel) (by decide +kernel) l16P30
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l17R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.1375,0.14⟩,⟨790,832⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l17P16 : InnerSignedAnnulus.prefixAmount l17R 0.997 3.33 128 16 ≤ 104637 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=104637) (by decide +kernel) (by decide +kernel)

private theorem l17P32 : InnerSignedAnnulus.prefixAmount l17R 0.997 3.33 128 32 ≤ 332561 :=
  block_step (off:=16) (len:=16) (v:=104637) (w:=227924) l17P16 (by decide +kernel)

private theorem l17P48 : InnerSignedAnnulus.prefixAmount l17R 0.997 3.33 128 48 ≤ 582757 :=
  block_step (off:=32) (len:=16) (v:=332561) (w:=250196) l17P32 (by decide +kernel)

private theorem l17P64 : InnerSignedAnnulus.prefixAmount l17R 0.997 3.33 128 64 ≤ 795415 :=
  block_step (off:=48) (len:=16) (v:=582757) (w:=212658) l17P48 (by decide +kernel)

private theorem l17P68 : InnerSignedAnnulus.prefixAmount l17R 0.997 3.33 128 68 ≤ 840707 :=
  block_step (off:=64) (len:=4) (v:=795415) (w:=45292) l17P64 (by decide +kernel)

private theorem l17 : Valid ⟨⟨0.1375,0.14⟩,⟨790,832⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.33 0.1592 0.992 1 128 68 840707 (by decide +kernel) (by decide +kernel) l17P68
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s10 : Valid ⟨⟨0.135,0.14⟩,⟨790,832⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.1375 l16 l17

private abbrev l18R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨790,832⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l18P8 : InnerSignedAnnulus.prefixAmount l18R 0.997 3.33 16 8 ≤ 751914 :=
  block_step (off:=0) (len:=8) (v:=0) (w:=751914) (by decide +kernel) (by decide +kernel)

private theorem l18 : Valid ⟨⟨0.135,0.14⟩,⟨790,832⟩,⟨0.3125,0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.33 0.248 0.989 1 16 8 751914 (by decide +kernel) (by decide +kernel) l18P8
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s11 : Valid ⟨⟨0.135,0.14⟩,⟨790,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .ratio 0.3125 s10 l18

private theorem s12 : Valid ⟨⟨0.135,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 790 s9 s11

private theorem s13 : Valid ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.135 s7 s12

theorem Small140C010 : Valid ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s13

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C008 : Valid ⟨⟨0.13,0.14⟩,⟨663,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := valid_split _ .degree 747.5 Small140C009 Small140C010

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C006 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := valid_split _ .radius 0.13 Small140C007 Small140C008

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l19R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨663,832⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l19P7 : InnerSignedAnnulus.prefixAmount l19R 0.996 3.24 16 7 ≤ 615849 :=
  block_step (off:=0) (len:=7) (v:=0) (w:=615849) (by decide +kernel) (by decide +kernel)

private theorem l19 : Valid ⟨⟨0.12,0.13⟩,⟨663,832⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.996 3.24 0.3841 0.985 1 16 7 615849 (by decide +kernel) (by decide +kernel) l19P7
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l20R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.14⟩,⟨663,832⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l20P16 : InnerSignedAnnulus.prefixAmount l20R 0.996 3.24 32 16 ≤ 685174 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=685174) (by decide +kernel) (by decide +kernel)

private theorem l20P17 : InnerSignedAnnulus.prefixAmount l20R 0.996 3.24 32 17 ≤ 730021 :=
  block_step (off:=16) (len:=1) (v:=685174) (w:=44847) l20P16 (by decide +kernel)

private theorem l20 : Valid ⟨⟨0.13,0.14⟩,⟨663,832⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.996 3.24 0.2699 0.983 1 32 17 730021 (by decide +kernel) (by decide +kernel) l20P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s14 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.13 l19 l20

theorem Small140C011 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨0.458333,0.75⟩,⟨0.515,1⟩⟩ := s14

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C005 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.515,1⟩⟩ := valid_split _ .ratio 0.458333 Small140C006 Small140C011

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

theorem Small140C003 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.03,1⟩⟩ := valid_split _ .det 0.515 Small140C004 Small140C005

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l21R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ 0.99).row

private theorem l21P11 : InnerSignedAnnulus.prefixAmount l21R 0.99 4.65 32 11 ≤ 633010 :=
  block_step (off:=0) (len:=11) (v:=0) (w:=633010) (by decide +kernel) (by decide +kernel)

private theorem l21 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,0.2725⟩⟩ :=
  low_block_row _ 0.99 4.65 0.3669 0.991 4 32 11 633010 (by decide +kernel) (by decide +kernel) l21P11
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l22R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ 0.995).row

private theorem l22P3 : InnerSignedAnnulus.prefixAmount l22R 0.995 4.01 8 3 ≤ 755733 :=
  block_step (off:=0) (len:=3) (v:=0) (w:=755733) (by decide +kernel) (by decide +kernel)

private theorem l22 : Valid ⟨⟨0.12,0.13⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  low_block_row _ 0.995 4.01 0.2442 0.991 2 8 3 755733 (by decide +kernel) (by decide +kernel) l22P3
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l23R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ 0.995).row

private theorem l23P12 : InnerSignedAnnulus.prefixAmount l23R 0.995 4.06 32 12 ≤ 677295 :=
  block_step (off:=0) (len:=12) (v:=0) (w:=677295) (by decide +kernel) (by decide +kernel)

private theorem l23 : Valid ⟨⟨0.12,0.13⟩,⟨916.5,1001⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  low_block_row _ 0.995 4.06 0.3226 0.991 2 32 12 677295 (by decide +kernel) (by decide +kernel) l23P12
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.007 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s15 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.2725,0.515⟩⟩ :=
  valid_split _ .degree 916.5 l22 l23

private theorem s16 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ :=
  valid_split _ .det 0.2725 l21 s15

theorem Small140C015 : Valid ⟨⟨0.12,0.13⟩,⟨832,1001⟩,⟨(1/6),0.458333⟩,⟨0.03,0.515⟩⟩ := s16

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l24R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.125⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l24P6 : InnerSignedAnnulus.prefixAmount l24R 0.997 3.35 16 6 ≤ 631565 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=631565) (by decide +kernel) (by decide +kernel)

private theorem l24 : Valid ⟨⟨0.12,0.125⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.3683 0.991 1 16 6 631565 (by decide +kernel) (by decide +kernel) l24P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l25R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.125,0.13⟩,⟨832,874.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l25P13 : InnerSignedAnnulus.prefixAmount l25R 0.997 3.35 32 13 ≤ 660625 :=
  block_step (off:=0) (len:=13) (v:=0) (w:=660625) (by decide +kernel) (by decide +kernel)

private theorem l25 : Valid ⟨⟨0.125,0.13⟩,⟨832,874.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.35 0.3393 0.991 1 32 13 660625 (by decide +kernel) (by decide +kernel) l25P13
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l26R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.125,0.13⟩,⟨874.5,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l26P16 : InnerSignedAnnulus.prefixAmount l26R 0.997 3.38 64 16 ≤ 330942 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=330942) (by decide +kernel) (by decide +kernel)

private theorem l26P28 : InnerSignedAnnulus.prefixAmount l26R 0.997 3.38 64 28 ≤ 713033 :=
  block_step (off:=16) (len:=12) (v:=330942) (w:=382091) l26P16 (by decide +kernel)

private theorem l26 : Valid ⟨⟨0.125,0.13⟩,⟨874.5,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.38 0.2869 0.991 1 64 28 713033 (by decide +kernel) (by decide +kernel) l26P28
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s17 : Valid ⟨⟨0.125,0.13⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 874.5 l25 l26

private theorem s18 : Valid ⟨⟨0.12,0.13⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.125 l24 s17

theorem Small140C017 : Valid ⟨⟨0.12,0.13⟩,⟨832,916.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s18

end Borcea.InnerRadial
