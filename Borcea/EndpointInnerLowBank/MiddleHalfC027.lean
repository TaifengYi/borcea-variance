import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l57R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.979).row

private theorem l57P16 : InnerSignedAnnulus.prefixAmount l57R 0.979 2.99 32 16 ≤ 879430 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=879430) (by decide +kernel) (by decide +kernel)

private theorem l57P27 : InnerSignedAnnulus.prefixAmount l57R 0.979 2.99 32 27 ≤ 946130 :=
  block_step (off:=16) (len:=11) (v:=879430) (w:=66700) l57P16 (by decide +kernel)

private theorem l57 : Valid ⟨⟨0.4,0.425⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.979 2.99 0.0538 0.913 4 32 27 946130 (by decide +kernel) (by decide +kernel) l57P27
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l58R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.979).row

private theorem l58P16 : InnerSignedAnnulus.prefixAmount l58R 0.979 2.99 32 16 ≤ 822348 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=822348) (by decide +kernel) (by decide +kernel)

private theorem l58P26 : InnerSignedAnnulus.prefixAmount l58R 0.979 2.99 32 26 ≤ 858242 :=
  block_step (off:=16) (len:=10) (v:=822348) (w:=35894) l58P16 (by decide +kernel)

private theorem l58 : Valid ⟨⟨0.425,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.979 2.99 0.1417 0.902 4 32 26 858242 (by decide +kernel) (by decide +kernel) l58P26
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s44 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .radius 0.425 l57 l58

theorem MiddleHalfC027 : Valid ⟨⟨0.4,0.45⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s44

end Borcea.InnerRadial
