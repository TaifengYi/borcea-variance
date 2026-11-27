import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l158R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l158P16 : massPrefix l158R 0.993 2.84 128 16 ≤ 153090 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=153090) (by decide +kernel) (by decide +kernel)

private theorem l158P32 : massPrefix l158R 0.993 2.84 128 32 ≤ 404057 :=
  mass_block_step (off:=16) (len:=16) (v:=153090) (w:=250967) l158P16 (by decide +kernel)

private theorem l158P48 : massPrefix l158R 0.993 2.84 128 48 ≤ 626549 :=
  mass_block_step (off:=32) (len:=16) (v:=404057) (w:=222492) l158P32 (by decide +kernel)

private theorem l158P64 : massPrefix l158R 0.993 2.84 128 64 ≤ 783782 :=
  mass_block_step (off:=48) (len:=16) (v:=626549) (w:=157233) l158P48 (by decide +kernel)

private theorem l158P80 : massPrefix l158R 0.993 2.84 128 80 ≤ 888442 :=
  mass_block_step (off:=64) (len:=16) (v:=783782) (w:=104660) l158P64 (by decide +kernel)

private theorem l158P93 : massPrefix l158R 0.993 2.84 128 93 ≤ 949919 :=
  mass_block_step (off:=80) (len:=13) (v:=888442) (w:=61477) l158P80 (by decide +kernel)

private theorem l158 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.05 0.971 1 128 93 949919 (by decide +kernel) (by decide +kernel) l158P93
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l159R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l159P16 : massPrefix l159R 0.994 2.91 32 16 ≤ 821472 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=821472) (by decide +kernel) (by decide +kernel)

private theorem l159P24 : massPrefix l159R 0.994 2.91 32 24 ≤ 963656 :=
  mass_block_step (off:=16) (len:=8) (v:=821472) (w:=142184) l159P16 (by decide +kernel)

private theorem l159 : MassCovered ⟨⟨0.2675,0.29⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.0362 0.971 1 32 24 963656 (by decide +kernel) (by decide +kernel) l159P24
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s107 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 344 l158 l159

theorem CoupledTwentyC109 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s107




private abbrev l160R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l160P16 : massPrefix l160R 0.994 2.97 128 16 ≤ 183606 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=183606) (by decide +kernel) (by decide +kernel)

private theorem l160P32 : massPrefix l160R 0.994 2.97 128 32 ≤ 438355 :=
  mass_block_step (off:=16) (len:=16) (v:=183606) (w:=254749) l160P16 (by decide +kernel)

private theorem l160P48 : massPrefix l160R 0.994 2.97 128 48 ≤ 654044 :=
  mass_block_step (off:=32) (len:=16) (v:=438355) (w:=215689) l160P32 (by decide +kernel)

private theorem l160P64 : massPrefix l160R 0.994 2.97 128 64 ≤ 797611 :=
  mass_block_step (off:=48) (len:=16) (v:=654044) (w:=143567) l160P48 (by decide +kernel)

private theorem l160P80 : massPrefix l160R 0.994 2.97 128 80 ≤ 887645 :=
  mass_block_step (off:=64) (len:=16) (v:=797611) (w:=90034) l160P64 (by decide +kernel)

private theorem l160P96 : massPrefix l160R 0.994 2.97 128 96 ≤ 947469 :=
  mass_block_step (off:=80) (len:=16) (v:=887645) (w:=59824) l160P80 (by decide +kernel)

private theorem l160P101 : massPrefix l160R 0.994 2.97 128 101 ≤ 962085 :=
  mass_block_step (off:=96) (len:=5) (v:=947469) (w:=14616) l160P96 (by decide +kernel)

private theorem l160 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.0378 0.971 1 128 101 962085 (by decide +kernel) (by decide +kernel) l160P101
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem CoupledTwentyC110 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := l160




private abbrev l161R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.25625⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l161P16 : massPrefix l161R 0.993 2.84 128 16 ≤ 114211 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=114211) (by decide +kernel) (by decide +kernel)

private theorem l161P32 : massPrefix l161R 0.993 2.84 128 32 ≤ 305654 :=
  mass_block_step (off:=16) (len:=16) (v:=114211) (w:=191443) l161P16 (by decide +kernel)

private theorem l161P48 : massPrefix l161R 0.993 2.84 128 48 ≤ 494802 :=
  mass_block_step (off:=32) (len:=16) (v:=305654) (w:=189148) l161P32 (by decide +kernel)

private theorem l161P64 : massPrefix l161R 0.993 2.84 128 64 ≤ 657960 :=
  mass_block_step (off:=48) (len:=16) (v:=494802) (w:=163158) l161P48 (by decide +kernel)

private theorem l161P80 : massPrefix l161R 0.993 2.84 128 80 ≤ 804131 :=
  mass_block_step (off:=64) (len:=16) (v:=657960) (w:=146171) l161P64 (by decide +kernel)

private theorem l161P87 : massPrefix l161R 0.993 2.84 128 87 ≤ 868579 :=
  mass_block_step (off:=80) (len:=7) (v:=804131) (w:=64448) l161P80 (by decide +kernel)

private theorem l161 : MassCovered ⟨⟨0.245,0.25625⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1313 0.971 1 128 87 868579 (by decide +kernel) (by decide +kernel) l161P87
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l162R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.25625,0.2675⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l162P16 : massPrefix l162R 0.993 2.84 64 16 ≤ 319801 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=319801) (by decide +kernel) (by decide +kernel)

private theorem l162P32 : massPrefix l162R 0.993 2.84 64 32 ≤ 662331 :=
  mass_block_step (off:=16) (len:=16) (v:=319801) (w:=342530) l162P16 (by decide +kernel)

private theorem l162P44 : massPrefix l162R 0.993 2.84 64 44 ≤ 863180 :=
  mass_block_step (off:=32) (len:=12) (v:=662331) (w:=200849) l162P32 (by decide +kernel)

private theorem l162 : MassCovered ⟨⟨0.25625,0.2675⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1367 0.968 1 64 44 863180 (by decide +kernel) (by decide +kernel) l162P44
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s108 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.25625 l161 l162

private abbrev l163R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l163P16 : massPrefix l163R 0.994 2.91 64 16 ≤ 328794 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=328794) (by decide +kernel) (by decide +kernel)

private theorem l163P32 : massPrefix l163R 0.994 2.91 64 32 ≤ 660008 :=
  mass_block_step (off:=16) (len:=16) (v:=328794) (w:=331214) l163P16 (by decide +kernel)

private theorem l163P45 : massPrefix l163R 0.994 2.91 64 45 ≤ 862422 :=
  mass_block_step (off:=32) (len:=13) (v:=660008) (w:=202414) l163P32 (by decide +kernel)

private theorem l163 : MassCovered ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1375 0.968 1 64 45 862422 (by decide +kernel) (by decide +kernel) l163P45
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s109 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 344 s108 l163

private abbrev l164R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l164P16 : massPrefix l164R 0.993 2.84 64 16 ≤ 340918 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=340918) (by decide +kernel) (by decide +kernel)

private theorem l164P32 : massPrefix l164R 0.993 2.84 64 32 ≤ 668902 :=
  mass_block_step (off:=16) (len:=16) (v:=340918) (w:=327984) l164P16 (by decide +kernel)

private theorem l164P47 : massPrefix l164R 0.993 2.84 64 47 ≤ 900383 :=
  mass_block_step (off:=32) (len:=15) (v:=668902) (w:=231481) l164P32 (by decide +kernel)

private theorem l164 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.0995 0.962 1 64 47 900383 (by decide +kernel) (by decide +kernel) l164P47
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s110 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.2675 s109 l164

private abbrev l165R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l165P16 : massPrefix l165R 0.994 2.97 64 16 ≤ 351797 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=351797) (by decide +kernel) (by decide +kernel)

private theorem l165P32 : massPrefix l165R 0.994 2.97 64 32 ≤ 657383 :=
  mass_block_step (off:=16) (len:=16) (v:=351797) (w:=305586) l165P16 (by decide +kernel)

private theorem l165P48 : massPrefix l165R 0.994 2.97 64 48 ≤ 870922 :=
  mass_block_step (off:=32) (len:=16) (v:=657383) (w:=213539) l165P32 (by decide +kernel)

private theorem l165P49 : massPrefix l165R 0.994 2.97 64 49 ≤ 884901 :=
  mass_block_step (off:=48) (len:=1) (v:=870922) (w:=13979) l165P48 (by decide +kernel)

private theorem l165 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.115 0.962 1 64 49 884901 (by decide +kernel) (by decide +kernel) l165P49
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s111 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 388 s110 l165

theorem CoupledTwentyC111 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ := s111




private abbrev l166R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l166P16 : massPrefix l166R 0.983 3.07 64 16 ≤ 478455 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=478455) (by decide +kernel) (by decide +kernel)

private theorem l166P32 : massPrefix l166R 0.983 3.07 64 32 ≤ 791820 :=
  mass_block_step (off:=16) (len:=16) (v:=478455) (w:=313365) l166P16 (by decide +kernel)

private theorem l166P48 : massPrefix l166R 0.983 3.07 64 48 ≤ 888328 :=
  mass_block_step (off:=32) (len:=16) (v:=791820) (w:=96508) l166P32 (by decide +kernel)

private theorem l166P60 : massPrefix l166R 0.983 3.07 64 60 ≤ 925526 :=
  mass_block_step (off:=48) (len:=12) (v:=888328) (w:=37198) l166P48 (by decide +kernel)

private theorem l166 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.0744 0.971 4 64 60 925526 (by decide +kernel) (by decide +kernel) l166P60
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l167R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.983).row

private theorem l167P16 : massPrefix l167R 0.983 3.07 64 16 ≤ 361520 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=361520) (by decide +kernel) (by decide +kernel)

private theorem l167P32 : massPrefix l167R 0.983 3.07 64 32 ≤ 609736 :=
  mass_block_step (off:=16) (len:=16) (v:=361520) (w:=248216) l167P16 (by decide +kernel)

private theorem l167P48 : massPrefix l167R 0.983 3.07 64 48 ≤ 751864 :=
  mass_block_step (off:=32) (len:=16) (v:=609736) (w:=142128) l167P32 (by decide +kernel)

private theorem l167P56 : massPrefix l167R 0.983 3.07 64 56 ≤ 848236 :=
  mass_block_step (off:=48) (len:=8) (v:=751864) (w:=96372) l167P48 (by decide +kernel)

private theorem l167 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.983 3.07 0.1517 0.962 4 64 56 848236 (by decide +kernel) (by decide +kernel) l167P56
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s112 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l166 l167

theorem CoupledTwentyC112 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s112




private abbrev l168R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l168P16 : massPrefix l168R 0.987 3.23 128 16 ≤ 214891 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=214891) (by decide +kernel) (by decide +kernel)

private theorem l168P32 : massPrefix l168R 0.987 3.23 128 32 ≤ 466168 :=
  mass_block_step (off:=16) (len:=16) (v:=214891) (w:=251277) l168P16 (by decide +kernel)

private theorem l168P48 : massPrefix l168R 0.987 3.23 128 48 ≤ 665593 :=
  mass_block_step (off:=32) (len:=16) (v:=466168) (w:=199425) l168P32 (by decide +kernel)

private theorem l168P64 : massPrefix l168R 0.987 3.23 128 64 ≤ 785450 :=
  mass_block_step (off:=48) (len:=16) (v:=665593) (w:=119857) l168P48 (by decide +kernel)

private theorem l168P80 : massPrefix l168R 0.987 3.23 128 80 ≤ 852438 :=
  mass_block_step (off:=64) (len:=16) (v:=785450) (w:=66988) l168P64 (by decide +kernel)

private theorem l168P96 : massPrefix l168R 0.987 3.23 128 96 ≤ 892552 :=
  mass_block_step (off:=80) (len:=16) (v:=852438) (w:=40114) l168P80 (by decide +kernel)

private theorem l168P112 : massPrefix l168R 0.987 3.23 128 112 ≤ 919510 :=
  mass_block_step (off:=96) (len:=16) (v:=892552) (w:=26958) l168P96 (by decide +kernel)

private theorem l168P120 : massPrefix l168R 0.987 3.23 128 120 ≤ 931668 :=
  mass_block_step (off:=112) (len:=8) (v:=919510) (w:=12158) l168P112 (by decide +kernel)

private theorem l168 : MassCovered ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.0682 0.98 4 128 120 931668 (by decide +kernel) (by decide +kernel) l168P120
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.015 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l169R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l169P16 : massPrefix l169R 0.987 3.23 128 16 ≤ 163691 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=163691) (by decide +kernel) (by decide +kernel)

private theorem l169P32 : massPrefix l169R 0.987 3.23 128 32 ≤ 351666 :=
  mass_block_step (off:=16) (len:=16) (v:=163691) (w:=187975) l169P16 (by decide +kernel)

private theorem l169P48 : massPrefix l169R 0.987 3.23 128 48 ≤ 504441 :=
  mass_block_step (off:=32) (len:=16) (v:=351666) (w:=152775) l169P32 (by decide +kernel)

private theorem l169P64 : massPrefix l169R 0.987 3.23 128 64 ≤ 610077 :=
  mass_block_step (off:=48) (len:=16) (v:=504441) (w:=105636) l169P48 (by decide +kernel)

private theorem l169P80 : massPrefix l169R 0.987 3.23 128 80 ≤ 689443 :=
  mass_block_step (off:=64) (len:=16) (v:=610077) (w:=79366) l169P64 (by decide +kernel)

private theorem l169P96 : massPrefix l169R 0.987 3.23 128 96 ≤ 763259 :=
  mass_block_step (off:=80) (len:=16) (v:=689443) (w:=73816) l169P80 (by decide +kernel)

private theorem l169P112 : massPrefix l169R 0.987 3.23 128 112 ≤ 855062 :=
  mass_block_step (off:=96) (len:=16) (v:=763259) (w:=91803) l169P96 (by decide +kernel)

private theorem l169 : MassCovered ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.1448 0.973 4 128 112 855062 (by decide +kernel) (by decide +kernel) l169P112
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s113 : MassCovered ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l168 l169

private abbrev l170R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l170P16 : massPrefix l170R 0.987 3.23 32 16 ≤ 767728 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=767728) (by decide +kernel) (by decide +kernel)

private theorem l170P29 : massPrefix l170R 0.987 3.23 32 29 ≤ 877789 :=
  mass_block_step (off:=16) (len:=13) (v:=767728) (w:=110061) l170P16 (by decide +kernel)

private theorem l170 : MassCovered ⟨⟨0.245,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.1221 0.962 4 32 29 877789 (by decide +kernel) (by decide +kernel) l170P29
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.015 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s114 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .radius 0.245 s113 l170

theorem CoupledTwentyC113 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s114


end Borcea.InnerRadial
