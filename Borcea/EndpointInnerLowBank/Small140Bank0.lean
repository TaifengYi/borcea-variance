import Borcea.EndpointInnerLowBlocks
namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l0R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0,0.0045⟩⟩ 0.966).row

private theorem l0 : Valid ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0,0.0045⟩⟩ :=
  low_block_row _ 0.966 8.61 0.9999 0.983 1000 8 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l1R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0.0045,0.03⟩⟩ 0.981).row

private theorem l1P16 : InnerSignedAnnulus.prefixAmount l1R 0.981 6.73 64 16 ≤ 469480 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=469480) (by decide +kernel) (by decide +kernel)

private theorem l1P21 : InnerSignedAnnulus.prefixAmount l1R 0.981 6.73 64 21 ≤ 698245 :=
  block_step (off:=16) (len:=5) (v:=469480) (w:=228765) l1P16 (by decide +kernel)

private theorem l1 : Valid ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0.0045,0.03⟩⟩ :=
  low_block_row _ 0.981 6.73 0.3017 0.983 6 64 21 698245 (by decide +kernel) (by decide +kernel) l1P21
    (.split _ _ _ (.ordinary ⟨0,0.5⟩ 0.035 (by decide +kernel)) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s0 : Valid ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .det 0.0045 l0 l1

theorem Small140C001 : Valid ⟨⟨0.12,0.14⟩,⟨663,1001⟩,⟨(1/6),0.75⟩,⟨0,0.03⟩⟩ := s0

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l2R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l2P5 : InnerSignedAnnulus.prefixAmount l2R 0.987 3.9 16 5 ≤ 517382 :=
  block_step (off:=0) (len:=5) (v:=0) (w:=517382) (by decide +kernel) (by decide +kernel)

private theorem l2 : Valid ⟨⟨0.12,0.13⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ :=
  low_block_row _ 0.987 3.9 0.4825 0.985 4 16 5 517382 (by decide +kernel) (by decide +kernel) l2P5
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l3R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.14⟩,⟨663,747.5⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l3P6 : InnerSignedAnnulus.prefixAmount l3R 0.987 3.9 16 6 ≤ 673072 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=673072) (by decide +kernel) (by decide +kernel)

private theorem l3 : Valid ⟨⟨0.13,0.14⟩,⟨663,747.5⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ :=
  low_block_row _ 0.987 3.9 0.3268 0.983 4 16 6 673072 (by decide +kernel) (by decide +kernel) l3P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l4R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.2725⟩⟩ 0.989).row

private theorem l4P5 : InnerSignedAnnulus.prefixAmount l4R 0.989 4.59 16 5 ≤ 546038 :=
  block_step (off:=0) (len:=5) (v:=0) (w:=546038) (by decide +kernel) (by decide +kernel)

private theorem l4 : Valid ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.2725⟩⟩ :=
  low_block_row _ 0.989 4.59 0.4539 0.983 4 16 5 546038 (by decide +kernel) (by decide +kernel) l4P5
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l5R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.75⟩,⟨0.2725,0.515⟩⟩ 0.994).row

private theorem l5P16 : InnerSignedAnnulus.prefixAmount l5R 0.994 3.96 64 16 ≤ 360045 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=360045) (by decide +kernel) (by decide +kernel)

private theorem l5P28 : InnerSignedAnnulus.prefixAmount l5R 0.994 3.96 64 28 ≤ 797409 :=
  block_step (off:=16) (len:=12) (v:=360045) (w:=437364) l5P16 (by decide +kernel)

private theorem l5 : Valid ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.75⟩,⟨0.2725,0.515⟩⟩ :=
  low_block_row _ 0.994 3.96 0.2025 0.983 2 64 28 797409 (by decide +kernel) (by decide +kernel) l5P28
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.012 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s1 : Valid ⟨⟨0.13,0.14⟩,⟨747.5,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ :=
  valid_split _ .det 0.2725 l4 l5

private theorem s2 : Valid ⟨⟨0.13,0.14⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ :=
  valid_split _ .degree 747.5 l3 s1

private theorem s3 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ :=
  valid_split _ .radius 0.13 l2 s2

theorem Small140C004 : Valid ⟨⟨0.12,0.14⟩,⟨663,832⟩,⟨(1/6),0.75⟩,⟨0.03,0.515⟩⟩ := s3

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l6R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l6P3 : InnerSignedAnnulus.prefixAmount l6R 0.996 3.24 8 3 ≤ 666277 :=
  block_step (off:=0) (len:=3) (v:=0) (w:=666277) (by decide +kernel) (by decide +kernel)

private theorem l6 : Valid ⟨⟨0.12,0.13⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.996 3.24 0.3336 0.991 1 8 3 666277 (by decide +kernel) (by decide +kernel) l6P3
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l7R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.12,0.13⟩,⟨747.5,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l7P12 : InnerSignedAnnulus.prefixAmount l7R 0.997 3.3 32 12 ≤ 624375 :=
  block_step (off:=0) (len:=12) (v:=0) (w:=624375) (by decide +kernel) (by decide +kernel)

private theorem l7 : Valid ⟨⟨0.12,0.13⟩,⟨747.5,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.3 0.3755 0.991 1 32 12 624375 (by decide +kernel) (by decide +kernel) l7P12
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s4 : Valid ⟨⟨0.12,0.13⟩,⟨663,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 747.5 l6 l7

theorem Small140C007 : Valid ⟨⟨0.12,0.13⟩,⟨663,832⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s4

end Borcea.InnerRadial

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l8R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.13,0.135⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l8P6 : InnerSignedAnnulus.prefixAmount l8R 0.996 3.24 16 6 ≤ 622082 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=622082) (by decide +kernel) (by decide +kernel)

private theorem l8 : Valid ⟨⟨0.13,0.135⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.996 3.24 0.3778 0.99 1 16 6 622082 (by decide +kernel) (by decide +kernel) l8P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l9R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨663,705.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l9P6 : InnerSignedAnnulus.prefixAmount l9R 0.996 3.24 16 6 ≤ 611021 :=
  block_step (off:=0) (len:=6) (v:=0) (w:=611021) (by decide +kernel) (by decide +kernel)

private theorem l9 : Valid ⟨⟨0.135,0.14⟩,⟨663,705.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.996 3.24 0.3889 0.989 1 16 6 611021 (by decide +kernel) (by decide +kernel) l9P6
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l10R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.135,0.14⟩,⟨705.5,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l10P13 : InnerSignedAnnulus.prefixAmount l10R 0.997 3.27 32 13 ≤ 661918 :=
  block_step (off:=0) (len:=13) (v:=0) (w:=661918) (by decide +kernel) (by decide +kernel)

private theorem l10 : Valid ⟨⟨0.135,0.14⟩,⟨705.5,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  low_block_row _ 0.997 3.27 0.338 0.989 1 32 13 661918 (by decide +kernel) (by decide +kernel) l10P13
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s5 : Valid ⟨⟨0.135,0.14⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .degree 705.5 l9 l10

private theorem s6 : Valid ⟨⟨0.13,0.14⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ :=
  valid_split _ .radius 0.135 l8 s5

theorem Small140C009 : Valid ⟨⟨0.13,0.14⟩,⟨663,747.5⟩,⟨(1/6),0.458333⟩,⟨0.515,1⟩⟩ := s6

end Borcea.InnerRadial
