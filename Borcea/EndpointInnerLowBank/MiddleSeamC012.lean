import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l16R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.979).row

private theorem l16P16 : InnerSignedAnnulus.prefixAmount l16R 0.979 2.99 64 16 ≤ 650204 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=650204) (by decide +kernel) (by decide +kernel)

private theorem l16P32 : InnerSignedAnnulus.prefixAmount l16R 0.979 2.99 64 32 ≤ 822501 :=
  block_step (off:=16) (len:=16) (v:=650204) (w:=172297) l16P16 (by decide +kernel)

private theorem l16P48 : InnerSignedAnnulus.prefixAmount l16R 0.979 2.99 64 48 ≤ 854526 :=
  block_step (off:=32) (len:=16) (v:=822501) (w:=32025) l16P32 (by decide +kernel)

private theorem l16P54 : InnerSignedAnnulus.prefixAmount l16R 0.979 2.99 64 54 ≤ 886782 :=
  block_step (off:=48) (len:=6) (v:=854526) (w:=32256) l16P48 (by decide +kernel)

private theorem l16 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.979 2.99 0.1131 0.924 4 64 54 886782 (by decide +kernel) (by decide +kernel) l16P54
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem MiddleSeamC012 : Valid ⟨⟨0.38,0.4⟩,⟨400.5,501⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := l16

end Borcea.InnerRadial
