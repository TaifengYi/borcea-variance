import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l19R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨650.5,738.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l19P16 : massPrefix l19R 0.996 3.23 256 16 ≤ 28977 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=28977) (by decide +kernel) (by decide +kernel)

private theorem l19P32 : massPrefix l19R 0.996 3.23 256 32 ≤ 102359 :=
  mass_block_step (off:=16) (len:=16) (v:=28977) (w:=73382) l19P16 (by decide +kernel)

private theorem l19P48 : massPrefix l19R 0.996 3.23 256 48 ≤ 202205 :=
  mass_block_step (off:=32) (len:=16) (v:=102359) (w:=99846) l19P32 (by decide +kernel)

private theorem l19P64 : massPrefix l19R 0.996 3.23 256 64 ≤ 313918 :=
  mass_block_step (off:=48) (len:=16) (v:=202205) (w:=111713) l19P48 (by decide +kernel)

private theorem l19P80 : massPrefix l19R 0.996 3.23 256 80 ≤ 426361 :=
  mass_block_step (off:=64) (len:=16) (v:=313918) (w:=112443) l19P64 (by decide +kernel)

private theorem l19P96 : massPrefix l19R 0.996 3.23 256 96 ≤ 534099 :=
  mass_block_step (off:=80) (len:=16) (v:=426361) (w:=107738) l19P80 (by decide +kernel)

private theorem l19P112 : massPrefix l19R 0.996 3.23 256 112 ≤ 635782 :=
  mass_block_step (off:=96) (len:=16) (v:=534099) (w:=101683) l19P96 (by decide +kernel)

private theorem l19P128 : massPrefix l19R 0.996 3.23 256 128 ≤ 728219 :=
  mass_block_step (off:=112) (len:=16) (v:=635782) (w:=92437) l19P112 (by decide +kernel)

private theorem l19P137 : massPrefix l19R 0.996 3.23 256 137 ≤ 776887 :=
  mass_block_step (off:=128) (len:=9) (v:=728219) (w:=48668) l19P128 (by decide +kernel)

private theorem l19 : MassCovered ⟨⟨0.14,0.15⟩,⟨650.5,738.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.223 0.991 1 256 137 776887 (by decide +kernel) (by decide +kernel) l19P137
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l20R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨738.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l20P16 : massPrefix l20R 0.997 3.29 128 16 ≤ 112158 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=112158) (by decide +kernel) (by decide +kernel)

private theorem l20P32 : massPrefix l20R 0.997 3.29 128 32 ≤ 334272 :=
  mass_block_step (off:=16) (len:=16) (v:=112158) (w:=222114) l20P16 (by decide +kernel)

private theorem l20P48 : massPrefix l20R 0.997 3.29 128 48 ≤ 556197 :=
  mass_block_step (off:=32) (len:=16) (v:=334272) (w:=221925) l20P32 (by decide +kernel)

private theorem l20P64 : massPrefix l20R 0.997 3.29 128 64 ≤ 743277 :=
  mass_block_step (off:=48) (len:=16) (v:=556197) (w:=187080) l20P48 (by decide +kernel)

private theorem l20P76 : massPrefix l20R 0.997 3.29 128 76 ≤ 860817 :=
  mass_block_step (off:=64) (len:=12) (v:=743277) (w:=117540) l20P64 (by decide +kernel)

private theorem l20 : MassCovered ⟨⟨0.14,0.15⟩,⟨738.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.997 3.29 0.1391 0.991 1 128 76 860817 (by decide +kernel) (by decide +kernel) l20P76
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s13 : MassCovered ⟨⟨0.14,0.15⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 738.5 l19 l20

private abbrev l21R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨650.5,738.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l21P16 : massPrefix l21R 0.996 3.23 64 16 ≤ 342656 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=342656) (by decide +kernel) (by decide +kernel)

private theorem l21P32 : massPrefix l21R 0.996 3.23 64 32 ≤ 759191 :=
  mass_block_step (off:=16) (len:=16) (v:=342656) (w:=416535) l21P16 (by decide +kernel)

private theorem l21P36 : massPrefix l21R 0.996 3.23 64 36 ≤ 836754 :=
  mass_block_step (off:=32) (len:=4) (v:=759191) (w:=77563) l21P32 (by decide +kernel)

private theorem l21 : MassCovered ⟨⟨0.15,0.16⟩,⟨650.5,738.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.1631 0.992 1 64 36 836754 (by decide +kernel) (by decide +kernel) l21P36
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l22R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨738.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l22P16 : massPrefix l22R 0.997 3.29 64 16 ≤ 360602 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=360602) (by decide +kernel) (by decide +kernel)

private theorem l22P32 : massPrefix l22R 0.997 3.29 64 32 ≤ 763210 :=
  mass_block_step (off:=16) (len:=16) (v:=360602) (w:=402608) l22P16 (by decide +kernel)

private theorem l22P40 : massPrefix l22R 0.997 3.29 64 40 ≤ 890570 :=
  mass_block_step (off:=32) (len:=8) (v:=763210) (w:=127360) l22P32 (by decide +kernel)

private theorem l22 : MassCovered ⟨⟨0.15,0.16⟩,⟨738.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.997 3.29 0.1093 0.992 1 64 40 890570 (by decide +kernel) (by decide +kernel) l22P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s14 : MassCovered ⟨⟨0.15,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 738.5 l21 l22

private abbrev l23R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l23P16 : massPrefix l23R 0.996 3.23 64 16 ≤ 312817 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=312817) (by decide +kernel) (by decide +kernel)

private theorem l23P32 : massPrefix l23R 0.996 3.23 64 32 ≤ 690240 :=
  mass_block_step (off:=16) (len:=16) (v:=312817) (w:=377423) l23P16 (by decide +kernel)

private theorem l23P40 : massPrefix l23R 0.996 3.23 64 40 ≤ 846852 :=
  mass_block_step (off:=32) (len:=8) (v:=690240) (w:=156612) l23P32 (by decide +kernel)

private theorem l23 : MassCovered ⟨⟨0.15,0.16⟩,⟨650.5,826⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.23 0.1531 0.99 1 64 40 846852 (by decide +kernel) (by decide +kernel) l23P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s15 : MassCovered ⟨⟨0.15,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s14 l23

private theorem s16 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.15 s13 s15

theorem EarlySmallC015 : MassCovered ⟨⟨0.14,0.16⟩,⟨650.5,826⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s16




private abbrev l24R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ 0.99).row

private theorem l24P16 : massPrefix l24R 0.99 4.01 256 16 ≤ 37764 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=37764) (by decide +kernel) (by decide +kernel)

private theorem l24P32 : massPrefix l24R 0.99 4.01 256 32 ≤ 127826 :=
  mass_block_step (off:=16) (len:=16) (v:=37764) (w:=90062) l24P16 (by decide +kernel)

private theorem l24P48 : massPrefix l24R 0.99 4.01 256 48 ≤ 241840 :=
  mass_block_step (off:=32) (len:=16) (v:=127826) (w:=114014) l24P32 (by decide +kernel)

private theorem l24P64 : massPrefix l24R 0.99 4.01 256 64 ≤ 359723 :=
  mass_block_step (off:=48) (len:=16) (v:=241840) (w:=117883) l24P48 (by decide +kernel)

private theorem l24P80 : massPrefix l24R 0.99 4.01 256 80 ≤ 472634 :=
  mass_block_step (off:=64) (len:=16) (v:=359723) (w:=112911) l24P64 (by decide +kernel)

private theorem l24P96 : massPrefix l24R 0.99 4.01 256 96 ≤ 578698 :=
  mass_block_step (off:=80) (len:=16) (v:=472634) (w:=106064) l24P80 (by decide +kernel)

private theorem l24P112 : massPrefix l24R 0.99 4.01 256 112 ≤ 673562 :=
  mass_block_step (off:=96) (len:=16) (v:=578698) (w:=94864) l24P96 (by decide +kernel)

private theorem l24P128 : massPrefix l24R 0.99 4.01 256 128 ≤ 754567 :=
  mass_block_step (off:=112) (len:=16) (v:=673562) (w:=81005) l24P112 (by decide +kernel)

private theorem l24P144 : massPrefix l24R 0.99 4.01 256 144 ≤ 826231 :=
  mass_block_step (off:=128) (len:=16) (v:=754567) (w:=71664) l24P128 (by decide +kernel)

private theorem l24P152 : massPrefix l24R 0.99 4.01 256 152 ≤ 860589 :=
  mass_block_step (off:=144) (len:=8) (v:=826231) (w:=34358) l24P144 (by decide +kernel)

private theorem l24 : MassCovered ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.99 4.01 0.1393 0.991 4 256 152 860589 (by decide +kernel) (by decide +kernel) l24P152
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l25R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l25P16 : massPrefix l25R 0.997 3.35 128 16 ≤ 128875 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=128875) (by decide +kernel) (by decide +kernel)

private theorem l25P32 : massPrefix l25R 0.997 3.35 128 32 ≤ 362833 :=
  mass_block_step (off:=16) (len:=16) (v:=128875) (w:=233958) l25P16 (by decide +kernel)

private theorem l25P48 : massPrefix l25R 0.997 3.35 128 48 ≤ 583268 :=
  mass_block_step (off:=32) (len:=16) (v:=362833) (w:=220435) l25P32 (by decide +kernel)

private theorem l25P64 : massPrefix l25R 0.997 3.35 128 64 ≤ 759732 :=
  mass_block_step (off:=48) (len:=16) (v:=583268) (w:=176464) l25P48 (by decide +kernel)

private theorem l25P80 : massPrefix l25R 0.997 3.35 128 80 ≤ 887870 :=
  mass_block_step (off:=64) (len:=16) (v:=759732) (w:=128138) l25P64 (by decide +kernel)

private theorem l25P83 : massPrefix l25R 0.997 3.35 128 83 ≤ 907734 :=
  mass_block_step (off:=80) (len:=3) (v:=887870) (w:=19864) l25P80 (by decide +kernel)

private theorem l25 : MassCovered ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.997 3.35 0.0922 0.993 1 128 83 907734 (by decide +kernel) (by decide +kernel) l25P83
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l26R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l26P16 : massPrefix l26R 0.997 3.35 32 16 ≤ 707231 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=707231) (by decide +kernel) (by decide +kernel)

private theorem l26P19 : massPrefix l26R 0.997 3.35 32 19 ≤ 816519 :=
  mass_block_step (off:=16) (len:=3) (v:=707231) (w:=109288) l26P16 (by decide +kernel)

private theorem l26 : MassCovered ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.997 3.35 0.1834 0.991 1 32 19 816519 (by decide +kernel) (by decide +kernel) l26P19
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s17 : MassCovered ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l25 l26

private theorem s18 : MassCovered ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l24 s17

theorem EarlySmallC017 : MassCovered ⟨⟨0.14,0.15⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := s18




private abbrev l27R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.03,0.515⟩⟩ 0.99).row

private theorem l27P16 : massPrefix l27R 0.99 4.01 128 16 ≤ 140738 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=140738) (by decide +kernel) (by decide +kernel)

private theorem l27P32 : massPrefix l27R 0.99 4.01 128 32 ≤ 380602 :=
  mass_block_step (off:=16) (len:=16) (v:=140738) (w:=239864) l27P16 (by decide +kernel)

private theorem l27P48 : massPrefix l27R 0.99 4.01 128 48 ≤ 598059 :=
  mass_block_step (off:=32) (len:=16) (v:=380602) (w:=217457) l27P32 (by decide +kernel)

private theorem l27P64 : massPrefix l27R 0.99 4.01 128 64 ≤ 760124 :=
  mass_block_step (off:=48) (len:=16) (v:=598059) (w:=162065) l27P48 (by decide +kernel)

private theorem l27P80 : massPrefix l27R 0.99 4.01 128 80 ≤ 869030 :=
  mass_block_step (off:=64) (len:=16) (v:=760124) (w:=108906) l27P64 (by decide +kernel)

private theorem l27P93 : massPrefix l27R 0.99 4.01 128 93 ≤ 930535 :=
  mass_block_step (off:=80) (len:=13) (v:=869030) (w:=61505) l27P80 (by decide +kernel)

private theorem l27 : MassCovered ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.99 4.01 0.0694 0.992 4 128 93 930535 (by decide +kernel) (by decide +kernel) l27P93
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l28R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨0.239583,0.3125⟩,⟨0.03,0.515⟩⟩ 0.99).row

private theorem l28P16 : massPrefix l28R 0.99 4.01 32 16 ≤ 702011 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=702011) (by decide +kernel) (by decide +kernel)

private theorem l28P21 : massPrefix l28R 0.99 4.01 32 21 ≤ 853898 :=
  mass_block_step (off:=16) (len:=5) (v:=702011) (w:=151887) l28P16 (by decide +kernel)

private theorem l28 : MassCovered ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨0.239583,0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.99 4.01 0.146 0.99 4 32 21 853898 (by decide +kernel) (by decide +kernel) l28P21
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s19 : MassCovered ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l27 l28

private abbrev l29R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.997).row

private theorem l29P16 : massPrefix l29R 0.997 3.35 256 16 ≤ 42089 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=42089) (by decide +kernel) (by decide +kernel)

private theorem l29P32 : massPrefix l29R 0.997 3.35 256 32 ≤ 139400 :=
  mass_block_step (off:=16) (len:=16) (v:=42089) (w:=97311) l29P16 (by decide +kernel)

private theorem l29P48 : massPrefix l29R 0.997 3.35 256 48 ≤ 258101 :=
  mass_block_step (off:=32) (len:=16) (v:=139400) (w:=118701) l29P32 (by decide +kernel)

private theorem l29P64 : massPrefix l29R 0.997 3.35 256 64 ≤ 376737 :=
  mass_block_step (off:=48) (len:=16) (v:=258101) (w:=118636) l29P48 (by decide +kernel)

private theorem l29P80 : massPrefix l29R 0.997 3.35 256 80 ≤ 489423 :=
  mass_block_step (off:=64) (len:=16) (v:=376737) (w:=112686) l29P64 (by decide +kernel)

private theorem l29P96 : massPrefix l29R 0.997 3.35 256 96 ≤ 591796 :=
  mass_block_step (off:=80) (len:=16) (v:=489423) (w:=102373) l29P80 (by decide +kernel)

private theorem l29P112 : massPrefix l29R 0.997 3.35 256 112 ≤ 679532 :=
  mass_block_step (off:=96) (len:=16) (v:=591796) (w:=87736) l29P96 (by decide +kernel)

private theorem l29P128 : massPrefix l29R 0.997 3.35 256 128 ≤ 751060 :=
  mass_block_step (off:=112) (len:=16) (v:=679532) (w:=71528) l29P112 (by decide +kernel)

private theorem l29P144 : massPrefix l29R 0.997 3.35 256 144 ≤ 811997 :=
  mass_block_step (off:=128) (len:=16) (v:=751060) (w:=60937) l29P128 (by decide +kernel)

private theorem l29P160 : massPrefix l29R 0.997 3.35 256 160 ≤ 868164 :=
  mass_block_step (off:=144) (len:=16) (v:=811997) (w:=56167) l29P144 (by decide +kernel)

private theorem l29P176 : massPrefix l29R 0.997 3.35 256 176 ≤ 920039 :=
  mass_block_step (off:=160) (len:=16) (v:=868164) (w:=51875) l29P160 (by decide +kernel)

private theorem l29 : MassCovered ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.997 3.35 0.0799 0.99 1 256 176 920039 (by decide +kernel) (by decide +kernel) l29P176
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s20 : MassCovered ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 s19 l29

theorem EarlySmallC018 : MassCovered ⟨⟨0.15,0.16⟩,⟨826,1001⟩,⟨(1/6),0.3125⟩,⟨0.03,1⟩⟩ := s20


end Borcea.InnerRadial
