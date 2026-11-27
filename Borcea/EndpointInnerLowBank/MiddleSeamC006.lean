import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l3R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨325.5,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.03⟩⟩ 0.902).row

private theorem l3P16 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 16 ≤ 260187 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=260187) (by decide +kernel) (by decide +kernel)

private theorem l3P32 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 32 ≤ 607743 :=
  block_step (off:=16) (len:=16) (v:=260187) (w:=347556) l3P16 (by decide +kernel)

private theorem l3P48 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 48 ≤ 817571 :=
  block_step (off:=32) (len:=16) (v:=607743) (w:=209828) l3P32 (by decide +kernel)

private theorem l3P64 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 64 ≤ 907565 :=
  block_step (off:=48) (len:=16) (v:=817571) (w:=89994) l3P48 (by decide +kernel)

private theorem l3P80 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 80 ≤ 941885 :=
  block_step (off:=64) (len:=16) (v:=907565) (w:=34320) l3P64 (by decide +kernel)

private theorem l3P96 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 96 ≤ 954839 :=
  block_step (off:=80) (len:=16) (v:=941885) (w:=12954) l3P80 (by decide +kernel)

private theorem l3P112 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 112 ≤ 961870 :=
  block_step (off:=96) (len:=16) (v:=954839) (w:=7031) l3P96 (by decide +kernel)

private theorem l3P120 : InnerSignedAnnulus.prefixAmount l3R 0.902 6.37 128 120 ≤ 965921 :=
  block_step (off:=112) (len:=8) (v:=961870) (w:=4051) l3P112 (by decide +kernel)

private theorem l3 : Valid ⟨⟨0.38,0.4⟩,⟨325.5,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.902 6.37 0.034 0.95 1000 128 120 965921 (by decide +kernel) (by decide +kernel) l3P120
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l4R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨325.5,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.03⟩⟩ 0.885).row

private theorem l4P16 : InnerSignedAnnulus.prefixAmount l4R 0.885 6.37 64 16 ≤ 544174 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=544174) (by decide +kernel) (by decide +kernel)

private theorem l4P32 : InnerSignedAnnulus.prefixAmount l4R 0.885 6.37 64 32 ≤ 823442 :=
  block_step (off:=16) (len:=16) (v:=544174) (w:=279268) l4P16 (by decide +kernel)

private theorem l4P48 : InnerSignedAnnulus.prefixAmount l4R 0.885 6.37 64 48 ≤ 896567 :=
  block_step (off:=32) (len:=16) (v:=823442) (w:=73125) l4P32 (by decide +kernel)

private theorem l4P55 : InnerSignedAnnulus.prefixAmount l4R 0.885 6.37 64 55 ≤ 917753 :=
  block_step (off:=48) (len:=7) (v:=896567) (w:=21186) l4P48 (by decide +kernel)

private theorem l4 : Valid ⟨⟨0.38,0.4⟩,⟨325.5,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.03⟩⟩ :=
  low_block_row _ 0.885 6.37 0.0822 0.941 1000 64 55 917753 (by decide +kernel) (by decide +kernel) l4P55
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s2 : Valid ⟨⟨0.38,0.4⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  valid_split _ .ratio 0.2125 l3 l4

theorem MiddleSeamC006 : Valid ⟨⟨0.38,0.4⟩,⟨325.5,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := s2

end Borcea.InnerRadial
