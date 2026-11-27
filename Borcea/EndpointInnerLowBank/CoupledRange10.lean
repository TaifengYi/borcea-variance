import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l114R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ 0.983).row

private theorem l114P16 : massPrefix l114R 0.983 4.37 128 16 ≤ 139248 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=139248) (by decide +kernel) (by decide +kernel)

private theorem l114P32 : massPrefix l114R 0.983 4.37 128 32 ≤ 381232 :=
  mass_block_step (off:=16) (len:=16) (v:=139248) (w:=241984) l114P16 (by decide +kernel)

private theorem l114P48 : massPrefix l114R 0.983 4.37 128 48 ≤ 602854 :=
  mass_block_step (off:=32) (len:=16) (v:=381232) (w:=221622) l114P32 (by decide +kernel)

private theorem l114P64 : massPrefix l114R 0.983 4.37 128 64 ≤ 768837 :=
  mass_block_step (off:=48) (len:=16) (v:=602854) (w:=165983) l114P48 (by decide +kernel)

private theorem l114P80 : massPrefix l114R 0.983 4.37 128 80 ≤ 884082 :=
  mass_block_step (off:=64) (len:=16) (v:=768837) (w:=115245) l114P64 (by decide +kernel)

private theorem l114P83 : massPrefix l114R 0.983 4.37 128 83 ≤ 901907 :=
  mass_block_step (off:=80) (len:=3) (v:=884082) (w:=17825) l114P80 (by decide +kernel)

private theorem l114 : MassCovered ⟨⟨0.2,0.21125⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.983 4.37 0.098 0.985 4 128 83 901907 (by decide +kernel) (by decide +kernel) l114P83
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l115R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ 0.983).row

private theorem l115P16 : massPrefix l115R 0.983 4.37 64 16 ≤ 403717 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=403717) (by decide +kernel) (by decide +kernel)

private theorem l115P32 : massPrefix l115R 0.983 4.37 64 32 ≤ 780349 :=
  mass_block_step (off:=16) (len:=16) (v:=403717) (w:=376632) l115P16 (by decide +kernel)

private theorem l115P44 : massPrefix l115R 0.983 4.37 64 44 ≤ 918286 :=
  mass_block_step (off:=32) (len:=12) (v:=780349) (w:=137937) l115P32 (by decide +kernel)

private theorem l115 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.983 4.37 0.0816 0.984 4 64 44 918286 (by decide +kernel) (by decide +kernel) l115P44
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s76 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .radius 0.21125 l114 l115

private abbrev l116R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l116P16 : massPrefix l116R 0.991 3.73 128 16 ≤ 149023 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=149023) (by decide +kernel) (by decide +kernel)

private theorem l116P32 : massPrefix l116R 0.991 3.73 128 32 ≤ 394817 :=
  mass_block_step (off:=16) (len:=16) (v:=149023) (w:=245794) l116P16 (by decide +kernel)

private theorem l116P48 : massPrefix l116R 0.991 3.73 128 48 ≤ 616881 :=
  mass_block_step (off:=32) (len:=16) (v:=394817) (w:=222064) l116P32 (by decide +kernel)

private theorem l116P64 : massPrefix l116R 0.991 3.73 128 64 ≤ 782762 :=
  mass_block_step (off:=48) (len:=16) (v:=616881) (w:=165881) l116P48 (by decide +kernel)

private theorem l116P80 : massPrefix l116R 0.991 3.73 128 80 ≤ 897776 :=
  mass_block_step (off:=64) (len:=16) (v:=782762) (w:=115014) l116P64 (by decide +kernel)

private theorem l116P86 : massPrefix l116R 0.991 3.73 128 86 ≤ 932221 :=
  mass_block_step (off:=80) (len:=6) (v:=897776) (w:=34445) l116P80 (by decide +kernel)

private theorem l116 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.0677 0.984 2 128 86 932221 (by decide +kernel) (by decide +kernel) l116P86
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s77 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 s76 l116

private abbrev l117R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨563,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ 0.985).row

private theorem l117P16 : massPrefix l117R 0.985 3.82 128 16 ≤ 162727 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=162727) (by decide +kernel) (by decide +kernel)

private theorem l117P32 : massPrefix l117R 0.985 3.82 128 32 ≤ 411534 :=
  mass_block_step (off:=16) (len:=16) (v:=162727) (w:=248807) l117P16 (by decide +kernel)

private theorem l117P48 : massPrefix l117R 0.985 3.82 128 48 ≤ 623474 :=
  mass_block_step (off:=32) (len:=16) (v:=411534) (w:=211940) l117P32 (by decide +kernel)

private theorem l117P64 : massPrefix l117R 0.985 3.82 128 64 ≤ 765273 :=
  mass_block_step (off:=48) (len:=16) (v:=623474) (w:=141799) l117P48 (by decide +kernel)

private theorem l117P80 : massPrefix l117R 0.985 3.82 128 80 ≤ 853236 :=
  mass_block_step (off:=64) (len:=16) (v:=765273) (w:=87963) l117P64 (by decide +kernel)

private theorem l117P96 : massPrefix l117R 0.985 3.82 128 96 ≤ 910674 :=
  mass_block_step (off:=80) (len:=16) (v:=853236) (w:=57438) l117P80 (by decide +kernel)

private theorem l117P105 : massPrefix l117R 0.985 3.82 128 105 ≤ 934503 :=
  mass_block_step (off:=96) (len:=9) (v:=910674) (w:=23829) l117P96 (by decide +kernel)

private theorem l117 : MassCovered ⟨⟨0.2,0.2225⟩,⟨563,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.985 3.82 0.0654 0.984 4 128 105 934503 (by decide +kernel) (by decide +kernel) l117P105
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s78 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .degree 563 s77 l117

theorem CoupledTwentyC084 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ := s78




private abbrev l118R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l118P16 : massPrefix l118R 0.995 3.07 128 16 ≤ 139204 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=139204) (by decide +kernel) (by decide +kernel)

private theorem l118P32 : massPrefix l118R 0.995 3.07 128 32 ≤ 380938 :=
  mass_block_step (off:=16) (len:=16) (v:=139204) (w:=241734) l118P16 (by decide +kernel)

private theorem l118P48 : massPrefix l118R 0.995 3.07 128 48 ≤ 601591 :=
  mass_block_step (off:=32) (len:=16) (v:=380938) (w:=220653) l118P32 (by decide +kernel)

private theorem l118P64 : massPrefix l118R 0.995 3.07 128 64 ≤ 765373 :=
  mass_block_step (off:=48) (len:=16) (v:=601591) (w:=163782) l118P48 (by decide +kernel)

private theorem l118P80 : massPrefix l118R 0.995 3.07 128 80 ≤ 878010 :=
  mass_block_step (off:=64) (len:=16) (v:=765373) (w:=112637) l118P64 (by decide +kernel)

private theorem l118P88 : massPrefix l118R 0.995 3.07 128 88 ≤ 921785 :=
  mass_block_step (off:=80) (len:=8) (v:=878010) (w:=43775) l118P80 (by decide +kernel)

private theorem l118 : MassCovered ⟨⟨0.2,0.21125⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.0781 0.985 1 128 88 921785 (by decide +kernel) (by decide +kernel) l118P88
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l119R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l119P16 : massPrefix l119R 0.995 3.07 64 16 ≤ 403386 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=403386) (by decide +kernel) (by decide +kernel)

private theorem l119P32 : massPrefix l119R 0.995 3.07 64 32 ≤ 776279 :=
  mass_block_step (off:=16) (len:=16) (v:=403386) (w:=372893) l119P16 (by decide +kernel)

private theorem l119P45 : massPrefix l119R 0.995 3.07 64 45 ≤ 918283 :=
  mass_block_step (off:=32) (len:=13) (v:=776279) (w:=142004) l119P32 (by decide +kernel)

private theorem l119 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.0816 0.984 1 64 45 918283 (by decide +kernel) (by decide +kernel) l119P45
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s79 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.21125 l118 l119

private abbrev l120R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨563,650.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l120P16 : massPrefix l120R 0.996 3.16 64 16 ≤ 421206 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=421206) (by decide +kernel) (by decide +kernel)

private theorem l120P32 : massPrefix l120R 0.996 3.16 64 32 ≤ 779736 :=
  mass_block_step (off:=16) (len:=16) (v:=421206) (w:=358530) l120P16 (by decide +kernel)

private theorem l120P48 : massPrefix l120R 0.996 3.16 64 48 ≤ 923876 :=
  mass_block_step (off:=32) (len:=16) (v:=779736) (w:=144140) l120P32 (by decide +kernel)

private theorem l120 : MassCovered ⟨⟨0.2,0.2225⟩,⟨563,650.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.076 0.984 1 64 48 923876 (by decide +kernel) (by decide +kernel) l120P48
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.012 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s80 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 563 s79 l120

theorem CoupledTwentyC085 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s80




private abbrev l121R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨475.5,563⟩,⟨(1/6),0.2125⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l121P16 : massPrefix l121R 0.983 3.07 64 16 ≤ 428669 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=428669) (by decide +kernel) (by decide +kernel)

private theorem l121P32 : massPrefix l121R 0.983 3.07 64 32 ≤ 785632 :=
  mass_block_step (off:=16) (len:=16) (v:=428669) (w:=356963) l121P16 (by decide +kernel)

private theorem l121P48 : massPrefix l121R 0.983 3.07 64 48 ≤ 908343 :=
  mass_block_step (off:=32) (len:=16) (v:=785632) (w:=122711) l121P32 (by decide +kernel)

private theorem l121P59 : massPrefix l121R 0.983 3.07 64 59 ≤ 938099 :=
  mass_block_step (off:=48) (len:=11) (v:=908343) (w:=29756) l121P48 (by decide +kernel)

private theorem l121 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,563⟩,⟨(1/6),0.2125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.0618 0.983 4 64 59 938099 (by decide +kernel) (by decide +kernel) l121P59
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l122R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨475.5,563⟩,⟨0.2125,0.258333⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l122P16 : massPrefix l122R 0.983 3.07 64 16 ≤ 380084 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=380084) (by decide +kernel) (by decide +kernel)

private theorem l122P32 : massPrefix l122R 0.983 3.07 64 32 ≤ 704377 :=
  mass_block_step (off:=16) (len:=16) (v:=380084) (w:=324293) l122P16 (by decide +kernel)

private theorem l122P48 : massPrefix l122R 0.983 3.07 64 48 ≤ 845567 :=
  mass_block_step (off:=32) (len:=16) (v:=704377) (w:=141190) l122P32 (by decide +kernel)

private theorem l122P57 : massPrefix l122R 0.983 3.07 64 57 ≤ 889721 :=
  mass_block_step (off:=48) (len:=9) (v:=845567) (w:=44154) l122P48 (by decide +kernel)

private theorem l122 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,563⟩,⟨0.2125,0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.1102 0.98 4 64 57 889721 (by decide +kernel) (by decide +kernel) l122P57
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s81 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,563⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l121 l122

private abbrev l123R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨563,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.985).row

private theorem l123P16 : massPrefix l123R 0.985 3.16 32 16 ≤ 795613 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=795613) (by decide +kernel) (by decide +kernel)

private theorem l123P29 : massPrefix l123R 0.985 3.16 32 29 ≤ 920730 :=
  mass_block_step (off:=16) (len:=13) (v:=795613) (w:=125117) l123P16 (by decide +kernel)

private theorem l123 : MassCovered ⟨⟨0.2225,0.245⟩,⟨563,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.985 3.16 0.0792 0.98 4 32 29 920730 (by decide +kernel) (by decide +kernel) l123P29
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s82 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 563 s81 l123

theorem CoupledTwentyC086 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ := s82


end Borcea.InnerRadial
