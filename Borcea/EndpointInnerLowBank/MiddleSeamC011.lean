import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l13R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l13P16 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 16 ≤ 84271 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=84271) (by decide +kernel) (by decide +kernel)

private theorem l13P32 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 32 ≤ 256412 :=
  block_step (off:=16) (len:=16) (v:=84271) (w:=172141) l13P16 (by decide +kernel)

private theorem l13P48 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 48 ≤ 439483 :=
  block_step (off:=32) (len:=16) (v:=256412) (w:=183071) l13P32 (by decide +kernel)

private theorem l13P64 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 64 ≤ 596939 :=
  block_step (off:=48) (len:=16) (v:=439483) (w:=157456) l13P48 (by decide +kernel)

private theorem l13P80 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 80 ≤ 716503 :=
  block_step (off:=64) (len:=16) (v:=596939) (w:=119564) l13P64 (by decide +kernel)

private theorem l13P96 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 96 ≤ 799229 :=
  block_step (off:=80) (len:=16) (v:=716503) (w:=82726) l13P80 (by decide +kernel)

private theorem l13P112 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 112 ≤ 852136 :=
  block_step (off:=96) (len:=16) (v:=799229) (w:=52907) l13P96 (by decide +kernel)

private theorem l13P128 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 128 ≤ 883850 :=
  block_step (off:=112) (len:=16) (v:=852136) (w:=31714) l13P112 (by decide +kernel)

private theorem l13P144 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 144 ≤ 905076 :=
  block_step (off:=128) (len:=16) (v:=883850) (w:=21226) l13P128 (by decide +kernel)

private theorem l13P160 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 160 ≤ 920316 :=
  block_step (off:=144) (len:=16) (v:=905076) (w:=15240) l13P144 (by decide +kernel)

private theorem l13P176 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 176 ≤ 931305 :=
  block_step (off:=160) (len:=16) (v:=920316) (w:=10989) l13P160 (by decide +kernel)

private theorem l13P192 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 192 ≤ 939293 :=
  block_step (off:=176) (len:=16) (v:=931305) (w:=7988) l13P176 (by decide +kernel)

private theorem l13P208 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 208 ≤ 946578 :=
  block_step (off:=192) (len:=16) (v:=939293) (w:=7285) l13P192 (by decide +kernel)

private theorem l13P224 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 224 ≤ 955874 :=
  block_step (off:=208) (len:=16) (v:=946578) (w:=9296) l13P208 (by decide +kernel)

private theorem l13P230 : InnerSignedAnnulus.prefixAmount l13R 0.973 2.84 256 230 ≤ 960384 :=
  block_step (off:=224) (len:=6) (v:=955874) (w:=4510) l13P224 (by decide +kernel)

private theorem l13 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.0395 0.941 4 256 230 960384 (by decide +kernel) (by decide +kernel) l13P230
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l14R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l14P16 : InnerSignedAnnulus.prefixAmount l14R 0.973 2.84 64 16 ≤ 452383 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=452383) (by decide +kernel) (by decide +kernel)

private theorem l14P32 : InnerSignedAnnulus.prefixAmount l14R 0.973 2.84 64 32 ≤ 666992 :=
  block_step (off:=16) (len:=16) (v:=452383) (w:=214609) l14P16 (by decide +kernel)

private theorem l14P48 : InnerSignedAnnulus.prefixAmount l14R 0.973 2.84 64 48 ≤ 778951 :=
  block_step (off:=32) (len:=16) (v:=666992) (w:=111959) l14P32 (by decide +kernel)

private theorem l14P53 : InnerSignedAnnulus.prefixAmount l14R 0.973 2.84 64 53 ≤ 848968 :=
  block_step (off:=48) (len:=5) (v:=778951) (w:=70017) l14P48 (by decide +kernel)

private theorem l14 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.973 2.84 0.1509 0.924 4 64 53 848968 (by decide +kernel) (by decide +kernel) l14P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s8 : Valid ⟨⟨0.38,0.4⟩,⟨300,350.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .ratio 0.258333 l13 l14

private abbrev l15R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.977).row

private theorem l15P16 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 16 ≤ 271837 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=271837) (by decide +kernel) (by decide +kernel)

private theorem l15P32 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 32 ≤ 584237 :=
  block_step (off:=16) (len:=16) (v:=271837) (w:=312400) l15P16 (by decide +kernel)

private theorem l15P48 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 48 ≤ 738755 :=
  block_step (off:=32) (len:=16) (v:=584237) (w:=154518) l15P32 (by decide +kernel)

private theorem l15P64 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 64 ≤ 791051 :=
  block_step (off:=48) (len:=16) (v:=738755) (w:=52296) l15P48 (by decide +kernel)

private theorem l15P80 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 80 ≤ 817576 :=
  block_step (off:=64) (len:=16) (v:=791051) (w:=26525) l15P64 (by decide +kernel)

private theorem l15P96 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 96 ≤ 846360 :=
  block_step (off:=80) (len:=16) (v:=817576) (w:=28784) l15P80 (by decide +kernel)

private theorem l15P107 : InnerSignedAnnulus.prefixAmount l15R 0.977 2.92 128 107 ≤ 888826 :=
  block_step (off:=96) (len:=11) (v:=846360) (w:=42466) l15P96 (by decide +kernel)

private theorem l15 : Valid ⟨⟨0.38,0.4⟩,⟨350.5,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  low_block_row _ 0.977 2.92 0.1111 0.924 4 128 107 888826 (by decide +kernel) (by decide +kernel) l15P107
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s9 : Valid ⟨⟨0.38,0.4⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  valid_split _ .degree 350.5 s8 l15

theorem MiddleSeamC011 : Valid ⟨⟨0.38,0.4⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s9

end Borcea.InnerRadial
