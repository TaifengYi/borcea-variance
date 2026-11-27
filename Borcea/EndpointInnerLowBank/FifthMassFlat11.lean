import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l84R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,738.5⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ 0.987).row

private theorem l84P16 : massPrefix l84R 0.987 4.52 64 16 ≤ 380152 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=380152) (by decide +kernel) (by decide +kernel)

private theorem l84P32 : massPrefix l84R 0.987 4.52 64 32 ≤ 788112 :=
  mass_block_step (off:=16) (len:=16) (v:=380152) (w:=407960) l84P16 (by decide +kernel)

private theorem l84P37 : massPrefix l84R 0.987 4.52 64 37 ≤ 874677 :=
  mass_block_step (off:=32) (len:=5) (v:=788112) (w:=86565) l84P32 (by decide +kernel)

private theorem l84 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,738.5⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.987 4.52 0.1252 0.99 4 64 37 874677 (by decide +kernel) (by decide +kernel) l84P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l85R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨738.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ 0.989).row

private theorem l85P16 : massPrefix l85R 0.989 4.59 64 16 ≤ 395508 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=395508) (by decide +kernel) (by decide +kernel)

private theorem l85P32 : massPrefix l85R 0.989 4.59 64 32 ≤ 783835 :=
  mass_block_step (off:=16) (len:=16) (v:=395508) (w:=388327) l85P16 (by decide +kernel)

private theorem l85P41 : massPrefix l85R 0.989 4.59 64 41 ≤ 905421 :=
  mass_block_step (off:=32) (len:=9) (v:=783835) (w:=121586) l85P32 (by decide +kernel)

private theorem l85 : MassCovered ⟨⟨0.16,0.18⟩,⟨738.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.989 4.59 0.0945 0.99 4 64 41 905421 (by decide +kernel) (by decide +kernel) l85P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s56 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .degree 738.5 l84 l85

private abbrev l86R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ 0.993).row

private theorem l86P16 : massPrefix l86R 0.993 3.89 256 16 ≤ 43629 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=43629) (by decide +kernel) (by decide +kernel)

private theorem l86P32 : massPrefix l86R 0.993 3.89 256 32 ≤ 143458 :=
  mass_block_step (off:=16) (len:=16) (v:=43629) (w:=99829) l86P16 (by decide +kernel)

private theorem l86P48 : massPrefix l86R 0.993 3.89 256 48 ≤ 263797 :=
  mass_block_step (off:=32) (len:=16) (v:=143458) (w:=120339) l86P32 (by decide +kernel)

private theorem l86P64 : massPrefix l86R 0.993 3.89 256 64 ≤ 383086 :=
  mass_block_step (off:=48) (len:=16) (v:=263797) (w:=119289) l86P48 (by decide +kernel)

private theorem l86P80 : massPrefix l86R 0.993 3.89 256 80 ≤ 496944 :=
  mass_block_step (off:=64) (len:=16) (v:=383086) (w:=113858) l86P64 (by decide +kernel)

private theorem l86P96 : massPrefix l86R 0.993 3.89 256 96 ≤ 603543 :=
  mass_block_step (off:=80) (len:=16) (v:=496944) (w:=106599) l86P80 (by decide +kernel)

private theorem l86P112 : massPrefix l86R 0.993 3.89 256 112 ≤ 698350 :=
  mass_block_step (off:=96) (len:=16) (v:=603543) (w:=94807) l86P96 (by decide +kernel)

private theorem l86P128 : massPrefix l86R 0.993 3.89 256 128 ≤ 778794 :=
  mass_block_step (off:=112) (len:=16) (v:=698350) (w:=80444) l86P112 (by decide +kernel)

private theorem l86P144 : massPrefix l86R 0.993 3.89 256 144 ≤ 846941 :=
  mass_block_step (off:=128) (len:=16) (v:=778794) (w:=68147) l86P128 (by decide +kernel)

private theorem l86P160 : massPrefix l86R 0.993 3.89 256 160 ≤ 905497 :=
  mass_block_step (off:=144) (len:=16) (v:=846941) (w:=58556) l86P144 (by decide +kernel)

private theorem l86P168 : massPrefix l86R 0.993 3.89 256 168 ≤ 931305 :=
  mass_block_step (off:=160) (len:=8) (v:=905497) (w:=25808) l86P160 (by decide +kernel)

private theorem l86 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.993 3.89 0.0686 0.99 2 256 168 931305 (by decide +kernel) (by decide +kernel) l86P168
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s57 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 s56 l86

private abbrev l87R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.03,0.515⟩⟩ 0.987).row

private theorem l87P16 : massPrefix l87R 0.987 3.89 256 16 ≤ 40757 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=40757) (by decide +kernel) (by decide +kernel)

private theorem l87P32 : massPrefix l87R 0.987 3.89 256 32 ≤ 127008 :=
  mass_block_step (off:=16) (len:=16) (v:=40757) (w:=86251) l87P16 (by decide +kernel)

private theorem l87P48 : massPrefix l87R 0.987 3.89 256 48 ≤ 225193 :=
  mass_block_step (off:=32) (len:=16) (v:=127008) (w:=98185) l87P32 (by decide +kernel)

private theorem l87P64 : massPrefix l87R 0.987 3.89 256 64 ≤ 323820 :=
  mass_block_step (off:=48) (len:=16) (v:=225193) (w:=98627) l87P48 (by decide +kernel)

private theorem l87P80 : massPrefix l87R 0.987 3.89 256 80 ≤ 421914 :=
  mass_block_step (off:=64) (len:=16) (v:=323820) (w:=98094) l87P64 (by decide +kernel)

private theorem l87P96 : massPrefix l87R 0.987 3.89 256 96 ≤ 516066 :=
  mass_block_step (off:=80) (len:=16) (v:=421914) (w:=94152) l87P80 (by decide +kernel)

private theorem l87P112 : massPrefix l87R 0.987 3.89 256 112 ≤ 603156 :=
  mass_block_step (off:=96) (len:=16) (v:=516066) (w:=87090) l87P96 (by decide +kernel)

private theorem l87P128 : massPrefix l87R 0.987 3.89 256 128 ≤ 681473 :=
  mass_block_step (off:=112) (len:=16) (v:=603156) (w:=78317) l87P112 (by decide +kernel)

private theorem l87P144 : massPrefix l87R 0.987 3.89 256 144 ≤ 753149 :=
  mass_block_step (off:=128) (len:=16) (v:=681473) (w:=71676) l87P128 (by decide +kernel)

private theorem l87P160 : massPrefix l87R 0.987 3.89 256 160 ≤ 820911 :=
  mass_block_step (off:=144) (len:=16) (v:=753149) (w:=67762) l87P144 (by decide +kernel)

private theorem l87P171 : massPrefix l87R 0.987 3.89 256 171 ≤ 865351 :=
  mass_block_step (off:=160) (len:=11) (v:=820911) (w:=44440) l87P160 (by decide +kernel)

private theorem l87 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.987 3.89 0.1346 0.987 4 256 171 865351 (by decide +kernel) (by decide +kernel) l87P171
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s58 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s57 l87

theorem FifthMassRootC061 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ := s58




private abbrev l88R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.17⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l88P16 : massPrefix l88R 0.996 3.23 256 16 ≤ 39664 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=39664) (by decide +kernel) (by decide +kernel)

private theorem l88P32 : massPrefix l88R 0.996 3.23 256 32 ≤ 133057 :=
  mass_block_step (off:=16) (len:=16) (v:=39664) (w:=93393) l88P16 (by decide +kernel)

private theorem l88P48 : massPrefix l88R 0.996 3.23 256 48 ≤ 249535 :=
  mass_block_step (off:=32) (len:=16) (v:=133057) (w:=116478) l88P32 (by decide +kernel)

private theorem l88P64 : massPrefix l88R 0.996 3.23 256 64 ≤ 368244 :=
  mass_block_step (off:=48) (len:=16) (v:=249535) (w:=118709) l88P48 (by decide +kernel)

private theorem l88P80 : massPrefix l88R 0.996 3.23 256 80 ≤ 481700 :=
  mass_block_step (off:=64) (len:=16) (v:=368244) (w:=113456) l88P64 (by decide +kernel)

private theorem l88P96 : massPrefix l88R 0.996 3.23 256 96 ≤ 587748 :=
  mass_block_step (off:=80) (len:=16) (v:=481700) (w:=106048) l88P80 (by decide +kernel)

private theorem l88P112 : massPrefix l88R 0.996 3.23 256 112 ≤ 681863 :=
  mass_block_step (off:=96) (len:=16) (v:=587748) (w:=94115) l88P96 (by decide +kernel)

private theorem l88P128 : massPrefix l88R 0.996 3.23 256 128 ≤ 761536 :=
  mass_block_step (off:=112) (len:=16) (v:=681863) (w:=79673) l88P112 (by decide +kernel)

private theorem l88P144 : massPrefix l88R 0.996 3.23 256 144 ≤ 828851 :=
  mass_block_step (off:=128) (len:=16) (v:=761536) (w:=67315) l88P128 (by decide +kernel)

private theorem l88P160 : massPrefix l88R 0.996 3.23 256 160 ≤ 886563 :=
  mass_block_step (off:=144) (len:=16) (v:=828851) (w:=57712) l88P144 (by decide +kernel)

private theorem l88P172 : massPrefix l88R 0.996 3.23 256 172 ≤ 923819 :=
  mass_block_step (off:=160) (len:=12) (v:=886563) (w:=37256) l88P160 (by decide +kernel)

private theorem l88 : MassCovered ⟨⟨0.16,0.17⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.0761 0.991 1 256 172 923819 (by decide +kernel) (by decide +kernel) l88P172
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l89R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l89P16 : massPrefix l89R 0.996 3.23 64 16 ≤ 395358 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=395358) (by decide +kernel) (by decide +kernel)

private theorem l89P32 : massPrefix l89R 0.996 3.23 64 32 ≤ 782981 :=
  mass_block_step (off:=16) (len:=16) (v:=395358) (w:=387623) l89P16 (by decide +kernel)

private theorem l89P44 : massPrefix l89R 0.996 3.23 64 44 ≤ 933700 :=
  mass_block_step (off:=32) (len:=12) (v:=782981) (w:=150719) l89P32 (by decide +kernel)

private theorem l89 : MassCovered ⟨⟨0.17,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.0662 0.99 1 64 44 933700 (by decide +kernel) (by decide +kernel) l89P44
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s59 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.17 l88 l89

private abbrev l90R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l90P16 : massPrefix l90R 0.996 3.23 256 16 ≤ 40754 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=40754) (by decide +kernel) (by decide +kernel)

private theorem l90P32 : massPrefix l90R 0.996 3.23 256 32 ≤ 126984 :=
  mass_block_step (off:=16) (len:=16) (v:=40754) (w:=86230) l90P16 (by decide +kernel)

private theorem l90P48 : massPrefix l90R 0.996 3.23 256 48 ≤ 225116 :=
  mass_block_step (off:=32) (len:=16) (v:=126984) (w:=98132) l90P32 (by decide +kernel)

private theorem l90P64 : massPrefix l90R 0.996 3.23 256 64 ≤ 323671 :=
  mass_block_step (off:=48) (len:=16) (v:=225116) (w:=98555) l90P48 (by decide +kernel)

private theorem l90P80 : massPrefix l90R 0.996 3.23 256 80 ≤ 421589 :=
  mass_block_step (off:=64) (len:=16) (v:=323671) (w:=97918) l90P64 (by decide +kernel)

private theorem l90P96 : massPrefix l90R 0.996 3.23 256 96 ≤ 515329 :=
  mass_block_step (off:=80) (len:=16) (v:=421589) (w:=93740) l90P80 (by decide +kernel)

private theorem l90P112 : massPrefix l90R 0.996 3.23 256 112 ≤ 601811 :=
  mass_block_step (off:=96) (len:=16) (v:=515329) (w:=86482) l90P96 (by decide +kernel)

private theorem l90P128 : massPrefix l90R 0.996 3.23 256 128 ≤ 679363 :=
  mass_block_step (off:=112) (len:=16) (v:=601811) (w:=77552) l90P112 (by decide +kernel)

private theorem l90P144 : massPrefix l90R 0.996 3.23 256 144 ≤ 750161 :=
  mass_block_step (off:=128) (len:=16) (v:=679363) (w:=70798) l90P128 (by decide +kernel)

private theorem l90P160 : massPrefix l90R 0.996 3.23 256 160 ≤ 816950 :=
  mass_block_step (off:=144) (len:=16) (v:=750161) (w:=66789) l90P144 (by decide +kernel)

private theorem l90P176 : massPrefix l90R 0.996 3.23 256 176 ≤ 879991 :=
  mass_block_step (off:=160) (len:=16) (v:=816950) (w:=63041) l90P160 (by decide +kernel)

private theorem l90P181 : massPrefix l90R 0.996 3.23 256 181 ≤ 898973 :=
  mass_block_step (off:=176) (len:=5) (v:=879991) (w:=18982) l90P176 (by decide +kernel)

private theorem l90 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.1009 0.987 1 256 181 898973 (by decide +kernel) (by decide +kernel) l90P181
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s60 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s59 l90

theorem FifthMassRootC062 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s60




private abbrev l91R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l91P16 : massPrefix l91R 0.99 3.35 128 16 ≤ 162964 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=162964) (by decide +kernel) (by decide +kernel)

private theorem l91P32 : massPrefix l91R 0.99 3.35 128 32 ≤ 409203 :=
  mass_block_step (off:=16) (len:=16) (v:=162964) (w:=246239) l91P16 (by decide +kernel)

private theorem l91P48 : massPrefix l91R 0.99 3.35 128 48 ≤ 621160 :=
  mass_block_step (off:=32) (len:=16) (v:=409203) (w:=211957) l91P32 (by decide +kernel)

private theorem l91P64 : massPrefix l91R 0.99 3.35 128 64 ≤ 766882 :=
  mass_block_step (off:=48) (len:=16) (v:=621160) (w:=145722) l91P48 (by decide +kernel)

private theorem l91P80 : massPrefix l91R 0.99 3.35 128 80 ≤ 856926 :=
  mass_block_step (off:=64) (len:=16) (v:=766882) (w:=90044) l91P64 (by decide +kernel)

private theorem l91P96 : massPrefix l91R 0.99 3.35 128 96 ≤ 912599 :=
  mass_block_step (off:=80) (len:=16) (v:=856926) (w:=55673) l91P80 (by decide +kernel)

private theorem l91P110 : massPrefix l91R 0.99 3.35 128 110 ≤ 944056 :=
  mass_block_step (off:=96) (len:=14) (v:=912599) (w:=31457) l91P96 (by decide +kernel)

private theorem l91 : MassCovered ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.99 3.35 0.0559 0.99 4 128 110 944056 (by decide +kernel) (by decide +kernel) l91P110
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l92R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨0.239583,0.3125⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l92P16 : massPrefix l92R 0.99 3.35 64 16 ≤ 349464 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=349464) (by decide +kernel) (by decide +kernel)

private theorem l92P32 : massPrefix l92R 0.99 3.35 64 32 ≤ 667732 :=
  mass_block_step (off:=16) (len:=16) (v:=349464) (w:=318268) l92P16 (by decide +kernel)

private theorem l92P48 : massPrefix l92R 0.99 3.35 64 48 ≤ 851959 :=
  mass_block_step (off:=32) (len:=16) (v:=667732) (w:=184227) l92P32 (by decide +kernel)

private theorem l92P52 : massPrefix l92R 0.99 3.35 64 52 ≤ 889771 :=
  mass_block_step (off:=48) (len:=4) (v:=851959) (w:=37812) l92P48 (by decide +kernel)

private theorem l92 : MassCovered ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨0.239583,0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.99 3.35 0.1101 0.987 4 64 52 889771 (by decide +kernel) (by decide +kernel) l92P52
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.1 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s61 : MassCovered ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l91 l92

theorem FifthMassRootC063 : MassCovered ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := s61


end Borcea.InnerRadial
