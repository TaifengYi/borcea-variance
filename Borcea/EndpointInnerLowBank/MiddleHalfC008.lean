import Borcea.EndpointInnerLowBlocks

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false

private abbrev l9R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,325.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ 0.874).row

private theorem l9P16 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 16 ≤ 290482 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=290482) (by decide +kernel) (by decide +kernel)

private theorem l9P32 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 32 ≤ 653582 :=
  block_step (off:=16) (len:=16) (v:=290482) (w:=363100) l9P16 (by decide +kernel)

private theorem l9P48 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 48 ≤ 859313 :=
  block_step (off:=32) (len:=16) (v:=653582) (w:=205731) l9P32 (by decide +kernel)

private theorem l9P64 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 64 ≤ 943222 :=
  block_step (off:=48) (len:=16) (v:=859313) (w:=83909) l9P48 (by decide +kernel)

private theorem l9P80 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 80 ≤ 975300 :=
  block_step (off:=64) (len:=16) (v:=943222) (w:=32078) l9P64 (by decide +kernel)

private theorem l9P96 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 96 ≤ 988187 :=
  block_step (off:=80) (len:=16) (v:=975300) (w:=12887) l9P80 (by decide +kernel)

private theorem l9P98 : InnerSignedAnnulus.prefixAmount l9R 0.874 9.81 128 98 ≤ 989180 :=
  block_step (off:=96) (len:=2) (v:=988187) (w:=993) l9P96 (by decide +kernel)

private theorem l9 : Valid ⟨⟨0.425,0.45⟩,⟨300,325.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.874 9.81 0.0107 0.935 1000 128 98 989180 (by decide +kernel) (by decide +kernel) l9P98
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l10R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨325.5,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ 0.874).row

private theorem l10P16 : InnerSignedAnnulus.prefixAmount l10R 0.874 9.85 64 16 ≤ 668068 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=668068) (by decide +kernel) (by decide +kernel)

private theorem l10P32 : InnerSignedAnnulus.prefixAmount l10R 0.874 9.85 64 32 ≤ 922207 :=
  block_step (off:=16) (len:=16) (v:=668068) (w:=254139) l10P16 (by decide +kernel)

private theorem l10P48 : InnerSignedAnnulus.prefixAmount l10R 0.874 9.85 64 48 ≤ 954244 :=
  block_step (off:=32) (len:=16) (v:=922207) (w:=32037) l10P32 (by decide +kernel)

private theorem l10P51 : InnerSignedAnnulus.prefixAmount l10R 0.874 9.85 64 51 ≤ 956178 :=
  block_step (off:=48) (len:=3) (v:=954244) (w:=1934) l10P48 (by decide +kernel)

private theorem l10 : Valid ⟨⟨0.425,0.45⟩,⟨325.5,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.874 9.85 0.0437 0.935 1000 64 51 956178 (by decide +kernel) (by decide +kernel) l10P51
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s7 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.2125⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 325.5 l9 l10

private abbrev l11R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.0009⟩⟩ 0.851).row

private theorem l11P16 : InnerSignedAnnulus.prefixAmount l11R 0.851 9.81 128 16 ≤ 280852 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=280852) (by decide +kernel) (by decide +kernel)

private theorem l11P32 : InnerSignedAnnulus.prefixAmount l11R 0.851 9.81 128 32 ≤ 605694 :=
  block_step (off:=16) (len:=16) (v:=280852) (w:=324842) l11P16 (by decide +kernel)

private theorem l11P48 : InnerSignedAnnulus.prefixAmount l11R 0.851 9.81 128 48 ≤ 797537 :=
  block_step (off:=32) (len:=16) (v:=605694) (w:=191843) l11P32 (by decide +kernel)

private theorem l11P64 : InnerSignedAnnulus.prefixAmount l11R 0.851 9.81 128 64 ≤ 891498 :=
  block_step (off:=48) (len:=16) (v:=797537) (w:=93961) l11P48 (by decide +kernel)

private theorem l11P80 : InnerSignedAnnulus.prefixAmount l11R 0.851 9.81 128 80 ≤ 941585 :=
  block_step (off:=64) (len:=16) (v:=891498) (w:=50087) l11P64 (by decide +kernel)

private theorem l11P92 : InnerSignedAnnulus.prefixAmount l11R 0.851 9.81 128 92 ≤ 966766 :=
  block_step (off:=80) (len:=12) (v:=941585) (w:=25181) l11P80 (by decide +kernel)

private theorem l11 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨0.2125,0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.851 9.81 0.0331 0.923 1000 128 92 966766 (by decide +kernel) (by decide +kernel) l11P92
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s8 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.2125 s7 l11

private abbrev l12R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.851).row

private theorem l12P16 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 16 ≤ 330708 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=330708) (by decide +kernel) (by decide +kernel)

private theorem l12P32 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 32 ≤ 697278 :=
  block_step (off:=16) (len:=16) (v:=330708) (w:=366570) l12P16 (by decide +kernel)

private theorem l12P48 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 48 ≤ 877035 :=
  block_step (off:=32) (len:=16) (v:=697278) (w:=179757) l12P32 (by decide +kernel)

private theorem l12P64 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 64 ≤ 939617 :=
  block_step (off:=48) (len:=16) (v:=877035) (w:=62582) l12P48 (by decide +kernel)

private theorem l12P80 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 80 ≤ 964856 :=
  block_step (off:=64) (len:=16) (v:=939617) (w:=25239) l12P64 (by decide +kernel)

private theorem l12P96 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 96 ≤ 979194 :=
  block_step (off:=80) (len:=16) (v:=964856) (w:=14338) l12P80 (by decide +kernel)

private theorem l12P99 : InnerSignedAnnulus.prefixAmount l12R 0.851 9.89 128 99 ≤ 981493 :=
  block_step (off:=96) (len:=3) (v:=979194) (w:=2299) l12P96 (by decide +kernel)

private theorem l12 : Valid ⟨⟨0.425,0.45⟩,⟨350.5,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.851 9.89 0.0184 0.923 1000 128 99 981493 (by decide +kernel) (by decide +kernel) l12P99
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s9 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 350.5 s8 l12

private abbrev l13R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.813).row

private theorem l13P16 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 16 ≤ 92250 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=92250) (by decide +kernel) (by decide +kernel)

private theorem l13P32 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 32 ≤ 252390 :=
  block_step (off:=16) (len:=16) (v:=92250) (w:=160140) l13P16 (by decide +kernel)

private theorem l13P48 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 48 ≤ 404654 :=
  block_step (off:=32) (len:=16) (v:=252390) (w:=152264) l13P32 (by decide +kernel)

private theorem l13P64 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 64 ≤ 530656 :=
  block_step (off:=48) (len:=16) (v:=404654) (w:=126002) l13P48 (by decide +kernel)

private theorem l13P80 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 80 ≤ 629938 :=
  block_step (off:=64) (len:=16) (v:=530656) (w:=99282) l13P64 (by decide +kernel)

private theorem l13P96 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 96 ≤ 706866 :=
  block_step (off:=80) (len:=16) (v:=629938) (w:=76928) l13P80 (by decide +kernel)

private theorem l13P112 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 112 ≤ 766394 :=
  block_step (off:=96) (len:=16) (v:=706866) (w:=59528) l13P96 (by decide +kernel)

private theorem l13P128 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 128 ≤ 813442 :=
  block_step (off:=112) (len:=16) (v:=766394) (w:=47048) l13P112 (by decide +kernel)

private theorem l13P144 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 144 ≤ 859828 :=
  block_step (off:=128) (len:=16) (v:=813442) (w:=46386) l13P128 (by decide +kernel)

private theorem l13P160 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 160 ≤ 912687 :=
  block_step (off:=144) (len:=16) (v:=859828) (w:=52859) l13P144 (by decide +kernel)

private theorem l13P169 : InnerSignedAnnulus.prefixAmount l13R 0.813 9.81 256 169 ≤ 947716 :=
  block_step (off:=160) (len:=9) (v:=912687) (w:=35029) l13P160 (by decide +kernel)

private theorem l13 : Valid ⟨⟨0.425,0.45⟩,⟨300,350.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.813 9.81 0.0522 0.902 1000 256 169 947716 (by decide +kernel) (by decide +kernel) l13P169
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l14R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.425,0.45⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.813).row

private theorem l14P16 : InnerSignedAnnulus.prefixAmount l14R 0.813 9.89 32 16 ≤ 795103 :=
  block_step (off:=0) (len:=16) (v:=0) (w:=795103) (by decide +kernel) (by decide +kernel)

private theorem l14P22 : InnerSignedAnnulus.prefixAmount l14R 0.813 9.89 32 22 ≤ 899195 :=
  block_step (off:=16) (len:=6) (v:=795103) (w:=104092) l14P16 (by decide +kernel)

private theorem l14 : Valid ⟨⟨0.425,0.45⟩,⟨350.5,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  low_block_row _ 0.813 9.89 0.1007 0.902 1000 32 22 899195 (by decide +kernel) (by decide +kernel) l14P22
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s10 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .degree 350.5 l13 l14

private theorem s11 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ :=
  valid_split _ .ratio 0.258333 s9 s10

theorem MiddleHalfC008 : Valid ⟨⟨0.425,0.45⟩,⟨300,400.5⟩,⟨(1/6),0.35⟩,⟨0,0.0009⟩⟩ := s11

end Borcea.InnerRadial
