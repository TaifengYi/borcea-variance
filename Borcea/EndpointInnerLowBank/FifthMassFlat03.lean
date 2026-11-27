import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l23R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.15125⟩⟩ 0.983).row

private theorem l23P16 : massPrefix l23R 0.983 4.95 32 16 ≤ 820900 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=820900) (by decide +kernel) (by decide +kernel)

private theorem l23 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.983 4.95 0.179 0.987 4 32 16 820900 (by decide +kernel) (by decide +kernel) l23P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l24R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.15125,0.2725⟩⟩ 0.991).row

private theorem l24P16 : massPrefix l24R 0.991 4.37 64 16 ≤ 361252 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=361252) (by decide +kernel) (by decide +kernel)

private theorem l24P32 : massPrefix l24R 0.991 4.37 64 32 ≤ 793340 :=
  mass_block_step (off:=16) (len:=16) (v:=361252) (w:=432088) l24P16 (by decide +kernel)

private theorem l24P33 : massPrefix l24R 0.991 4.37 64 33 ≤ 816345 :=
  mass_block_step (off:=32) (len:=1) (v:=793340) (w:=23005) l24P32 (by decide +kernel)

private theorem l24 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.991 4.37 0.1836 0.987 2 64 33 816345 (by decide +kernel) (by decide +kernel) l24P33
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s14 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l23 l24

private abbrev l25R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l25P16 : massPrefix l25R 0.991 3.73 128 16 ≤ 110705 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=110705) (by decide +kernel) (by decide +kernel)

private theorem l25P32 : massPrefix l25R 0.991 3.73 128 32 ≤ 332575 :=
  mass_block_step (off:=16) (len:=16) (v:=110705) (w:=221870) l25P16 (by decide +kernel)

private theorem l25P48 : massPrefix l25R 0.991 3.73 128 48 ≤ 557194 :=
  mass_block_step (off:=32) (len:=16) (v:=332575) (w:=224619) l25P32 (by decide +kernel)

private theorem l25P64 : massPrefix l25R 0.991 3.73 128 64 ≤ 758034 :=
  mass_block_step (off:=48) (len:=16) (v:=557194) (w:=200840) l25P48 (by decide +kernel)

private theorem l25P67 : massPrefix l25R 0.991 3.73 128 67 ≤ 792223 :=
  mass_block_step (off:=64) (len:=3) (v:=758034) (w:=34189) l25P64 (by decide +kernel)

private theorem l25 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.2077 0.987 2 128 67 792223 (by decide +kernel) (by decide +kernel) l25P67
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l26R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.17⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.992).row

private theorem l26P16 : massPrefix l26R 0.992 3.82 64 16 ≤ 342297 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=342297) (by decide +kernel) (by decide +kernel)

private theorem l26P32 : massPrefix l26R 0.992 3.82 64 32 ≤ 762764 :=
  mass_block_step (off:=16) (len:=16) (v:=342297) (w:=420467) l26P16 (by decide +kernel)

private theorem l26P36 : massPrefix l26R 0.992 3.82 64 36 ≤ 844601 :=
  mass_block_step (off:=32) (len:=4) (v:=762764) (w:=81837) l26P32 (by decide +kernel)

private theorem l26 : MassCovered ⟨⟨0.16,0.17⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.992 3.82 0.1553 0.989 2 64 36 844601 (by decide +kernel) (by decide +kernel) l26P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l27R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ 0.992).row

private theorem l27P16 : massPrefix l27R 0.992 3.82 64 16 ≤ 361234 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=361234) (by decide +kernel) (by decide +kernel)

private theorem l27P32 : massPrefix l27R 0.992 3.82 64 32 ≤ 771475 :=
  mass_block_step (off:=16) (len:=16) (v:=361234) (w:=410241) l27P16 (by decide +kernel)

private theorem l27P38 : massPrefix l27R 0.992 3.82 64 38 ≤ 881272 :=
  mass_block_step (off:=32) (len:=6) (v:=771475) (w:=109797) l27P32 (by decide +kernel)

private theorem l27 : MassCovered ⟨⟨0.17,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.992 3.82 0.1186 0.987 2 64 38 881272 (by decide +kernel) (by decide +kernel) l27P38
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s15 : MassCovered ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.17 l26 l27

private theorem s16 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 563 l25 s15

private theorem s17 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 s14 s16

theorem FifthMassRootC023 : MassCovered ⟨⟨0.16,0.18⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ := s17




private abbrev l28R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.03,0.15125⟩⟩ 0.983).row

private theorem l28P16 : massPrefix l28R 0.983 4.95 32 16 ≤ 823652 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=823652) (by decide +kernel) (by decide +kernel)

private theorem l28P17 : massPrefix l28R 0.983 4.95 32 17 ≤ 865111 :=
  mass_block_step (off:=16) (len:=1) (v:=823652) (w:=41459) l28P16 (by decide +kernel)

private theorem l28 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.983 4.95 0.1348 0.984 4 32 17 865111 (by decide +kernel) (by decide +kernel) l28P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l29R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.15125,0.2725⟩⟩ 0.991).row

private theorem l29P16 : massPrefix l29R 0.991 4.37 128 16 ≤ 129145 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=129145) (by decide +kernel) (by decide +kernel)

private theorem l29P32 : massPrefix l29R 0.991 4.37 128 32 ≤ 365621 :=
  mass_block_step (off:=16) (len:=16) (v:=129145) (w:=236476) l29P16 (by decide +kernel)

private theorem l29P48 : massPrefix l29R 0.991 4.37 128 48 ≤ 591207 :=
  mass_block_step (off:=32) (len:=16) (v:=365621) (w:=225586) l29P32 (by decide +kernel)

private theorem l29P64 : massPrefix l29R 0.991 4.37 128 64 ≤ 778804 :=
  mass_block_step (off:=48) (len:=16) (v:=591207) (w:=187597) l29P48 (by decide +kernel)

private theorem l29P71 : massPrefix l29R 0.991 4.37 128 71 ≤ 847850 :=
  mass_block_step (off:=64) (len:=7) (v:=778804) (w:=69046) l29P64 (by decide +kernel)

private theorem l29 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.991 4.37 0.1521 0.984 2 128 71 847850 (by decide +kernel) (by decide +kernel) l29P71
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s18 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l28 l29

private abbrev l30R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ 0.985).row

private theorem l30P16 : massPrefix l30R 0.985 4.45 128 16 ≤ 142421 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=142421) (by decide +kernel) (by decide +kernel)

private theorem l30P32 : massPrefix l30R 0.985 4.45 128 32 ≤ 384964 :=
  mass_block_step (off:=16) (len:=16) (v:=142421) (w:=242543) l30P16 (by decide +kernel)

private theorem l30P48 : massPrefix l30R 0.985 4.45 128 48 ≤ 606954 :=
  mass_block_step (off:=32) (len:=16) (v:=384964) (w:=221990) l30P32 (by decide +kernel)

private theorem l30P64 : massPrefix l30R 0.985 4.45 128 64 ≤ 776626 :=
  mass_block_step (off:=48) (len:=16) (v:=606954) (w:=169672) l30P48 (by decide +kernel)

private theorem l30P80 : massPrefix l30R 0.985 4.45 128 80 ≤ 894026 :=
  mass_block_step (off:=64) (len:=16) (v:=776626) (w:=117400) l30P64 (by decide +kernel)

private theorem l30P82 : massPrefix l30R 0.985 4.45 128 82 ≤ 905972 :=
  mass_block_step (off:=80) (len:=2) (v:=894026) (w:=11946) l30P80 (by decide +kernel)

private theorem l30 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.985 4.45 0.0939 0.988 4 128 82 905972 (by decide +kernel) (by decide +kernel) l30P82
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l31R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨0.239583,0.3125⟩,⟨0.03,0.2725⟩⟩ 0.985).row

private theorem l31P16 : massPrefix l31R 0.985 4.45 32 16 ≤ 717999 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=717999) (by decide +kernel) (by decide +kernel)

private theorem l31P21 : massPrefix l31R 0.985 4.45 32 21 ≤ 882220 :=
  mass_block_step (off:=16) (len:=5) (v:=717999) (w:=164221) l31P16 (by decide +kernel)

private theorem l31 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨0.239583,0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.985 4.45 0.1177 0.984 4 32 21 882220 (by decide +kernel) (by decide +kernel) l31P21
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s19 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l30 l31

private theorem s20 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .degree 563 s18 s19

theorem FifthMassRootC025 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.03,0.2725⟩⟩ := s20


end Borcea.InnerRadial
