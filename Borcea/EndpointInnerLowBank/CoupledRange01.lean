import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l10R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.952).row

private theorem l10P16 : massPrefix l10R 0.952 6.99 256 16 ≤ 45015 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=45015) (by decide +kernel) (by decide +kernel)

private theorem l10P32 : massPrefix l10R 0.952 6.99 256 32 ≤ 147695 :=
  mass_block_step (off:=16) (len:=16) (v:=45015) (w:=102680) l10P16 (by decide +kernel)

private theorem l10P48 : massPrefix l10R 0.952 6.99 256 48 ≤ 271445 :=
  mass_block_step (off:=32) (len:=16) (v:=147695) (w:=123750) l10P32 (by decide +kernel)

private theorem l10P64 : massPrefix l10R 0.952 6.99 256 64 ≤ 394592 :=
  mass_block_step (off:=48) (len:=16) (v:=271445) (w:=123147) l10P48 (by decide +kernel)

private theorem l10P80 : massPrefix l10R 0.952 6.99 256 80 ≤ 512911 :=
  mass_block_step (off:=64) (len:=16) (v:=394592) (w:=118319) l10P64 (by decide +kernel)

private theorem l10P96 : massPrefix l10R 0.952 6.99 256 96 ≤ 624304 :=
  mass_block_step (off:=80) (len:=16) (v:=512911) (w:=111393) l10P80 (by decide +kernel)

private theorem l10P112 : massPrefix l10R 0.952 6.99 256 112 ≤ 723953 :=
  mass_block_step (off:=96) (len:=16) (v:=624304) (w:=99649) l10P96 (by decide +kernel)

private theorem l10P128 : massPrefix l10R 0.952 6.99 256 128 ≤ 809063 :=
  mass_block_step (off:=112) (len:=16) (v:=723953) (w:=85110) l10P112 (by decide +kernel)

private theorem l10P144 : massPrefix l10R 0.952 6.99 256 144 ≤ 883043 :=
  mass_block_step (off:=128) (len:=16) (v:=809063) (w:=73980) l10P128 (by decide +kernel)

private theorem l10P148 : massPrefix l10R 0.952 6.99 256 148 ≤ 899761 :=
  mass_block_step (off:=144) (len:=4) (v:=883043) (w:=16718) l10P144 (by decide +kernel)

private theorem l10 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.952 6.99 0.1001 0.976 8 256 148 899761 (by decide +kernel) (by decide +kernel) l10P148
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l11R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ 0.966).row

private theorem l11P16 : massPrefix l11R 0.966 6.33 64 16 ≤ 406940 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=406940) (by decide +kernel) (by decide +kernel)

private theorem l11P32 : massPrefix l11R 0.966 6.33 64 32 ≤ 829485 :=
  mass_block_step (off:=16) (len:=16) (v:=406940) (w:=422545) l11P16 (by decide +kernel)

private theorem l11P37 : massPrefix l11R 0.966 6.33 64 37 ≤ 920825 :=
  mass_block_step (off:=32) (len:=5) (v:=829485) (w:=91340) l11P32 (by decide +kernel)

private theorem l11 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.966 6.33 0.0791 0.976 5 64 37 920825 (by decide +kernel) (by decide +kernel) l11P37
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.25,0.375⟩ 0.05 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.007 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s6 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .det 0.01545 l10 l11

private abbrev l12R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.946).row

private theorem l12P16 : massPrefix l12R 0.946 6.99 64 16 ≤ 414903 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=414903) (by decide +kernel) (by decide +kernel)

private theorem l12P32 : massPrefix l12R 0.946 6.99 64 32 ≤ 819641 :=
  mass_block_step (off:=16) (len:=16) (v:=414903) (w:=404738) l12P16 (by decide +kernel)

private theorem l12P38 : massPrefix l12R 0.946 6.99 64 38 ≤ 912134 :=
  mass_block_step (off:=32) (len:=6) (v:=819641) (w:=92493) l12P32 (by decide +kernel)

private theorem l12 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.946 6.99 0.0878 0.971 8 64 38 912134 (by decide +kernel) (by decide +kernel) l12P38
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l13R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.953).row

private theorem l13P16 : massPrefix l13R 0.953 7.06 64 16 ≤ 429602 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=429602) (by decide +kernel) (by decide +kernel)

private theorem l13P32 : massPrefix l13R 0.953 7.06 64 32 ≤ 799430 :=
  mass_block_step (off:=16) (len:=16) (v:=429602) (w:=369828) l13P16 (by decide +kernel)

private theorem l13P43 : massPrefix l13R 0.953 7.06 64 43 ≤ 918138 :=
  mass_block_step (off:=32) (len:=11) (v:=799430) (w:=118708) l13P32 (by decide +kernel)

private theorem l13 : MassCovered ⟨⟨0.2675,0.29⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.953 7.06 0.0818 0.971 8 64 43 918138 (by decide +kernel) (by decide +kernel) l13P43
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s7 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.split _ .degree 344 l12 l13

private abbrev l14R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ 0.966).row

private theorem l14P16 : massPrefix l14R 0.966 6.33 64 16 ≤ 429092 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=429092) (by decide +kernel) (by decide +kernel)

private theorem l14P32 : massPrefix l14R 0.966 6.33 64 32 ≤ 826850 :=
  mass_block_step (off:=16) (len:=16) (v:=429092) (w:=397758) l14P16 (by decide +kernel)

private theorem l14P40 : massPrefix l14R 0.966 6.33 64 40 ≤ 940503 :=
  mass_block_step (off:=32) (len:=8) (v:=826850) (w:=113653) l14P32 (by decide +kernel)

private theorem l14 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.966 6.33 0.0594 0.971 5 64 40 940503 (by decide +kernel) (by decide +kernel) l14P40
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.split _ _ _ (.split _ _ _ (.ordinary ⟨0.25,0.3125⟩ 0.05 (by decide +kernel)) (.radial ⟨0.3125,0.375⟩ 0.009 (by decide +kernel))) (.radial ⟨0.375,0.5⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s8 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .det 0.01545 s7 l14

private theorem s9 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.2675 s6 s8

theorem CoupledTwentyC016 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := s9




private abbrev l15R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.958).row

private theorem l15P16 : massPrefix l15R 0.958 6.46 256 16 ≤ 52960 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=52960) (by decide +kernel) (by decide +kernel)

private theorem l15P32 : massPrefix l15R 0.958 6.46 256 32 ≤ 166478 :=
  mass_block_step (off:=16) (len:=16) (v:=52960) (w:=113518) l15P16 (by decide +kernel)

private theorem l15P48 : massPrefix l15R 0.958 6.46 256 48 ≤ 293750 :=
  mass_block_step (off:=32) (len:=16) (v:=166478) (w:=127272) l15P32 (by decide +kernel)

private theorem l15P64 : massPrefix l15R 0.958 6.46 256 64 ≤ 416771 :=
  mass_block_step (off:=48) (len:=16) (v:=293750) (w:=123021) l15P48 (by decide +kernel)

private theorem l15P80 : massPrefix l15R 0.958 6.46 256 80 ≤ 531896 :=
  mass_block_step (off:=64) (len:=16) (v:=416771) (w:=115125) l15P64 (by decide +kernel)

private theorem l15P96 : massPrefix l15R 0.958 6.46 256 96 ≤ 632398 :=
  mass_block_step (off:=80) (len:=16) (v:=531896) (w:=100502) l15P80 (by decide +kernel)

private theorem l15P112 : massPrefix l15R 0.958 6.46 256 112 ≤ 714883 :=
  mass_block_step (off:=96) (len:=16) (v:=632398) (w:=82485) l15P96 (by decide +kernel)

private theorem l15P128 : massPrefix l15R 0.958 6.46 256 128 ≤ 779066 :=
  mass_block_step (off:=112) (len:=16) (v:=714883) (w:=64183) l15P112 (by decide +kernel)

private theorem l15P144 : massPrefix l15R 0.958 6.46 256 144 ≤ 830394 :=
  mass_block_step (off:=128) (len:=16) (v:=779066) (w:=51328) l15P128 (by decide +kernel)

private theorem l15P160 : massPrefix l15R 0.958 6.46 256 160 ≤ 873020 :=
  mass_block_step (off:=144) (len:=16) (v:=830394) (w:=42626) l15P144 (by decide +kernel)

private theorem l15P176 : massPrefix l15R 0.958 6.46 256 176 ≤ 907977 :=
  mass_block_step (off:=160) (len:=16) (v:=873020) (w:=34957) l15P160 (by decide +kernel)

private theorem l15P192 : massPrefix l15R 0.958 6.46 256 192 ≤ 936327 :=
  mass_block_step (off:=176) (len:=16) (v:=907977) (w:=28350) l15P176 (by decide +kernel)

private theorem l15 : MassCovered ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.958 6.46 0.0636 0.976 8 256 192 936327 (by decide +kernel) (by decide +kernel) l15P192
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l16R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.958).row

private theorem l16P16 : massPrefix l16R 0.958 6.46 64 16 ≤ 451333 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=451333) (by decide +kernel) (by decide +kernel)

private theorem l16P32 : massPrefix l16R 0.958 6.46 64 32 ≤ 784509 :=
  mass_block_step (off:=16) (len:=16) (v:=451333) (w:=333176) l16P16 (by decide +kernel)

private theorem l16P48 : massPrefix l16R 0.958 6.46 64 48 ≤ 898571 :=
  mass_block_step (off:=32) (len:=16) (v:=784509) (w:=114062) l16P32 (by decide +kernel)

private theorem l16P53 : massPrefix l16R 0.958 6.46 64 53 ≤ 918454 :=
  mass_block_step (off:=48) (len:=5) (v:=898571) (w:=19883) l16P48 (by decide +kernel)

private theorem l16 : MassCovered ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.958 6.46 0.0814 0.971 8 64 53 918454 (by decide +kernel) (by decide +kernel) l16P53
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s10 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.2675 l15 l16

theorem CoupledTwentyC017 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := s10




private abbrev l17R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.966).row

private theorem l17P16 : massPrefix l17R 0.966 6.56 64 16 ≤ 479481 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=479481) (by decide +kernel) (by decide +kernel)

private theorem l17P32 : massPrefix l17R 0.966 6.56 64 32 ≤ 800365 :=
  mass_block_step (off:=16) (len:=16) (v:=479481) (w:=320884) l17P16 (by decide +kernel)

private theorem l17P48 : massPrefix l17R 0.966 6.56 64 48 ≤ 903217 :=
  mass_block_step (off:=32) (len:=16) (v:=800365) (w:=102852) l17P32 (by decide +kernel)

private theorem l17P57 : massPrefix l17R 0.966 6.56 64 57 ≤ 933804 :=
  mass_block_step (off:=48) (len:=9) (v:=903217) (w:=30587) l17P48 (by decide +kernel)

private theorem l17 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.966 6.56 0.0661 0.971 8 64 57 933804 (by decide +kernel) (by decide +kernel) l17P57
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

theorem CoupledTwentyC018 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := l17




private abbrev l18R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.96).row

private theorem l18P16 : massPrefix l18R 0.96 6.72 128 16 ≤ 215128 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=215128) (by decide +kernel) (by decide +kernel)

private theorem l18P32 : massPrefix l18R 0.96 6.72 128 32 ≤ 467404 :=
  mass_block_step (off:=16) (len:=16) (v:=215128) (w:=252276) l18P16 (by decide +kernel)

private theorem l18P48 : massPrefix l18R 0.96 6.72 128 48 ≤ 671320 :=
  mass_block_step (off:=32) (len:=16) (v:=467404) (w:=203916) l18P32 (by decide +kernel)

private theorem l18P64 : massPrefix l18R 0.96 6.72 128 64 ≤ 797329 :=
  mass_block_step (off:=48) (len:=16) (v:=671320) (w:=126009) l18P48 (by decide +kernel)

private theorem l18P80 : massPrefix l18R 0.96 6.72 128 80 ≤ 869869 :=
  mass_block_step (off:=64) (len:=16) (v:=797329) (w:=72540) l18P64 (by decide +kernel)

private theorem l18P96 : massPrefix l18R 0.96 6.72 128 96 ≤ 914508 :=
  mass_block_step (off:=80) (len:=16) (v:=869869) (w:=44639) l18P80 (by decide +kernel)

private theorem l18P112 : massPrefix l18R 0.96 6.72 128 112 ≤ 945277 :=
  mass_block_step (off:=96) (len:=16) (v:=914508) (w:=30769) l18P96 (by decide +kernel)

private theorem l18P114 : massPrefix l18R 0.96 6.72 128 114 ≤ 948826 :=
  mass_block_step (off:=112) (len:=2) (v:=945277) (w:=3549) l18P112 (by decide +kernel)

private theorem l18 : MassCovered ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.96 6.72 0.0511 0.98 1000 128 114 948826 (by decide +kernel) (by decide +kernel) l18P114
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l19R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.942).row

private theorem l19P16 : massPrefix l19R 0.942 6.72 32 16 ≤ 792714 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=792714) (by decide +kernel) (by decide +kernel)

private theorem l19P31 : massPrefix l19R 0.942 6.72 32 31 ≤ 851905 :=
  mass_block_step (off:=16) (len:=15) (v:=792714) (w:=59191) l19P16 (by decide +kernel)

private theorem l19 : MassCovered ⟨⟨0.245,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.942 6.72 0.148 0.971 1000 32 31 851905 (by decide +kernel) (by decide +kernel) l19P31
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private theorem s11 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.245 l18 l19

theorem CoupledTwentyC019 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := s11




private abbrev l20R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ 0.925).row

private theorem l20P16 : massPrefix l20R 0.925 6.33 128 16 ≤ 174602 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=174602) (by decide +kernel) (by decide +kernel)

private theorem l20P32 : massPrefix l20R 0.925 6.33 128 32 ≤ 371169 :=
  mass_block_step (off:=16) (len:=16) (v:=174602) (w:=196567) l20P16 (by decide +kernel)

private theorem l20P48 : massPrefix l20R 0.925 6.33 128 48 ≤ 562971 :=
  mass_block_step (off:=32) (len:=16) (v:=371169) (w:=191802) l20P32 (by decide +kernel)

private theorem l20P64 : massPrefix l20R 0.925 6.33 128 64 ≤ 714576 :=
  mass_block_step (off:=48) (len:=16) (v:=562971) (w:=151605) l20P48 (by decide +kernel)

private theorem l20P80 : massPrefix l20R 0.925 6.33 128 80 ≤ 820334 :=
  mass_block_step (off:=64) (len:=16) (v:=714576) (w:=105758) l20P64 (by decide +kernel)

private theorem l20P96 : massPrefix l20R 0.925 6.33 128 96 ≤ 888525 :=
  mass_block_step (off:=80) (len:=16) (v:=820334) (w:=68191) l20P80 (by decide +kernel)

private theorem l20P112 : massPrefix l20R 0.925 6.33 128 112 ≤ 933709 :=
  mass_block_step (off:=96) (len:=16) (v:=888525) (w:=45184) l20P96 (by decide +kernel)

private theorem l20P119 : massPrefix l20R 0.925 6.33 128 119 ≤ 949605 :=
  mass_block_step (off:=112) (len:=7) (v:=933709) (w:=15896) l20P112 (by decide +kernel)

private theorem l20 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.925 6.33 0.0503 0.962 1000 128 119 949605 (by decide +kernel) (by decide +kernel) l20P119
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem CoupledTwentyC020 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,1001⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ := l20


end Borcea.InnerRadial
