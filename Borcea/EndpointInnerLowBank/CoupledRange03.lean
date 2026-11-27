import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l34R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ 0.868).row

private theorem l34P16 : massPrefix l34R 0.868 6.72 64 16 ≤ 529264 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=529264) (by decide +kernel) (by decide +kernel)

private theorem l34P32 : massPrefix l34R 0.868 6.72 64 32 ≤ 701093 :=
  mass_block_step (off:=16) (len:=16) (v:=529264) (w:=171829) l34P16 (by decide +kernel)

private theorem l34P48 : massPrefix l34R 0.868 6.72 64 48 ≤ 749580 :=
  mass_block_step (off:=32) (len:=16) (v:=701093) (w:=48487) l34P32 (by decide +kernel)

private theorem l34P57 : massPrefix l34R 0.868 6.72 64 57 ≤ 852451 :=
  mass_block_step (off:=48) (len:=9) (v:=749580) (w:=102871) l34P48 (by decide +kernel)

private theorem l34 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.868 6.72 0.1475 0.932 1000 64 57 852451 (by decide +kernel) (by decide +kernel) l34P57
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem CoupledTwentyC029 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := l34




private abbrev l35R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l35P16 : massPrefix l35R 0.973 4.72 64 16 ≤ 348728 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=348728) (by decide +kernel) (by decide +kernel)

private theorem l35P32 : massPrefix l35R 0.973 4.72 64 32 ≤ 791727 :=
  mass_block_step (off:=16) (len:=16) (v:=348728) (w:=442999) l35P16 (by decide +kernel)

private theorem l35P33 : massPrefix l35R 0.973 4.72 64 33 ≤ 815951 :=
  mass_block_step (off:=32) (len:=1) (v:=791727) (w:=24224) l35P32 (by decide +kernel)

private theorem l35 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.184 0.978 4 64 33 815951 (by decide +kernel) (by decide +kernel) l35P33
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l36R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l36P16 : massPrefix l36R 0.986 4.14 256 16 ≤ 32926 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=32926) (by decide +kernel) (by decide +kernel)

private theorem l36P32 : massPrefix l36R 0.986 4.14 256 32 ≤ 114439 :=
  mass_block_step (off:=16) (len:=16) (v:=32926) (w:=81513) l36P16 (by decide +kernel)

private theorem l36P48 : massPrefix l36R 0.986 4.14 256 48 ≤ 222559 :=
  mass_block_step (off:=32) (len:=16) (v:=114439) (w:=108120) l36P32 (by decide +kernel)

private theorem l36P64 : massPrefix l36R 0.986 4.14 256 64 ≤ 340314 :=
  mass_block_step (off:=48) (len:=16) (v:=222559) (w:=117755) l36P48 (by decide +kernel)

private theorem l36P80 : massPrefix l36R 0.986 4.14 256 80 ≤ 456099 :=
  mass_block_step (off:=64) (len:=16) (v:=340314) (w:=115785) l36P64 (by decide +kernel)

private theorem l36P96 : massPrefix l36R 0.986 4.14 256 96 ≤ 567043 :=
  mass_block_step (off:=80) (len:=16) (v:=456099) (w:=110944) l36P80 (by decide +kernel)

private theorem l36P112 : massPrefix l36R 0.986 4.14 256 112 ≤ 673126 :=
  mass_block_step (off:=96) (len:=16) (v:=567043) (w:=106083) l36P96 (by decide +kernel)

private theorem l36P128 : massPrefix l36R 0.986 4.14 256 128 ≤ 771961 :=
  mass_block_step (off:=112) (len:=16) (v:=673126) (w:=98835) l36P112 (by decide +kernel)

private theorem l36P144 : massPrefix l36R 0.986 4.14 256 144 ≤ 868152 :=
  mass_block_step (off:=128) (len:=16) (v:=771961) (w:=96191) l36P128 (by decide +kernel)

private theorem l36P146 : massPrefix l36R 0.986 4.14 256 146 ≤ 880392 :=
  mass_block_step (off:=144) (len:=2) (v:=868152) (w:=12240) l36P144 (by decide +kernel)

private theorem l36 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.1195 0.978 2 256 146 880392 (by decide +kernel) (by decide +kernel) l36P146
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s21 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l35 l36

theorem CoupledTwentyC038 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := s21




private abbrev l37R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l37P16 : massPrefix l37R 0.973 4.72 128 16 ≤ 121689 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=121689) (by decide +kernel) (by decide +kernel)

private theorem l37P32 : massPrefix l37R 0.973 4.72 128 32 ≤ 355850 :=
  mass_block_step (off:=16) (len:=16) (v:=121689) (w:=234161) l37P16 (by decide +kernel)

private theorem l37P48 : massPrefix l37R 0.973 4.72 128 48 ≤ 586842 :=
  mass_block_step (off:=32) (len:=16) (v:=355850) (w:=230992) l37P32 (by decide +kernel)

private theorem l37P64 : massPrefix l37R 0.973 4.72 128 64 ≤ 785905 :=
  mass_block_step (off:=48) (len:=16) (v:=586842) (w:=199063) l37P48 (by decide +kernel)

private theorem l37P69 : massPrefix l37R 0.973 4.72 128 69 ≤ 841021 :=
  mass_block_step (off:=64) (len:=5) (v:=785905) (w:=55116) l37P64 (by decide +kernel)

private theorem l37 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.1589 0.973 4 128 69 841021 (by decide +kernel) (by decide +kernel) l37P69
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.25,0.375⟩ 0.007 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.007 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l38R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ 0.976).row

private theorem l38P16 : massPrefix l38R 0.976 4.79 128 16 ≤ 132469 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=132469) (by decide +kernel) (by decide +kernel)

private theorem l38P32 : massPrefix l38R 0.976 4.79 128 32 ≤ 373204 :=
  mass_block_step (off:=16) (len:=16) (v:=132469) (w:=240735) l38P16 (by decide +kernel)

private theorem l38P48 : massPrefix l38R 0.976 4.79 128 48 ≤ 602073 :=
  mass_block_step (off:=32) (len:=16) (v:=373204) (w:=228869) l38P32 (by decide +kernel)

private theorem l38P64 : massPrefix l38R 0.976 4.79 128 64 ≤ 787331 :=
  mass_block_step (off:=48) (len:=16) (v:=602073) (w:=185258) l38P48 (by decide +kernel)

private theorem l38P73 : massPrefix l38R 0.976 4.79 128 73 ≤ 870168 :=
  mass_block_step (off:=64) (len:=9) (v:=787331) (w:=82837) l38P64 (by decide +kernel)

private theorem l38 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.976 4.79 0.1297 0.98 4 128 73 870168 (by decide +kernel) (by decide +kernel) l38P73
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l39R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.15125⟩⟩ 0.976).row

private theorem l39P16 : massPrefix l39R 0.976 4.79 32 16 ≤ 709684 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=709684) (by decide +kernel) (by decide +kernel)

private theorem l39P19 : massPrefix l39R 0.976 4.79 32 19 ≤ 828595 :=
  mass_block_step (off:=16) (len:=3) (v:=709684) (w:=118911) l39P16 (by decide +kernel)

private theorem l39 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.976 4.79 0.1713 0.973 4 32 19 828595 (by decide +kernel) (by decide +kernel) l39P19
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s22 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l38 l39

private theorem s23 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.split _ .degree 344 l37 s22

theorem CoupledTwentyC040 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ := s23




private abbrev l40R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l40P16 : massPrefix l40R 0.986 4.14 256 16 ≤ 35052 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=35052) (by decide +kernel) (by decide +kernel)

private theorem l40P32 : massPrefix l40R 0.986 4.14 256 32 ≤ 120667 :=
  mass_block_step (off:=16) (len:=16) (v:=35052) (w:=85615) l40P16 (by decide +kernel)

private theorem l40P48 : massPrefix l40R 0.986 4.14 256 48 ≤ 232486 :=
  mass_block_step (off:=32) (len:=16) (v:=120667) (w:=111819) l40P32 (by decide +kernel)

private theorem l40P64 : massPrefix l40R 0.986 4.14 256 64 ≤ 352275 :=
  mass_block_step (off:=48) (len:=16) (v:=232486) (w:=119789) l40P48 (by decide +kernel)

private theorem l40P80 : massPrefix l40R 0.986 4.14 256 80 ≤ 468884 :=
  mass_block_step (off:=64) (len:=16) (v:=352275) (w:=116609) l40P64 (by decide +kernel)

private theorem l40P96 : massPrefix l40R 0.986 4.14 256 96 ≤ 580407 :=
  mass_block_step (off:=80) (len:=16) (v:=468884) (w:=111523) l40P80 (by decide +kernel)

private theorem l40P112 : massPrefix l40R 0.986 4.14 256 112 ≤ 683787 :=
  mass_block_step (off:=96) (len:=16) (v:=580407) (w:=103380) l40P96 (by decide +kernel)

private theorem l40P128 : massPrefix l40R 0.986 4.14 256 128 ≤ 775542 :=
  mass_block_step (off:=112) (len:=16) (v:=683787) (w:=91755) l40P112 (by decide +kernel)

private theorem l40P141 : massPrefix l40R 0.986 4.14 256 141 ≤ 842935 :=
  mass_block_step (off:=128) (len:=13) (v:=775542) (w:=67393) l40P128 (by decide +kernel)

private theorem l40 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.157 0.98 2 256 141 842935 (by decide +kernel) (by decide +kernel) l40P141
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l41R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l41P16 : massPrefix l41R 0.986 4.14 32 16 ≤ 711835 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=711835) (by decide +kernel) (by decide +kernel)

private theorem l41P19 : massPrefix l41R 0.986 4.14 32 19 ≤ 846190 :=
  mass_block_step (off:=16) (len:=3) (v:=711835) (w:=134355) l41P16 (by decide +kernel)

private theorem l41 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.1537 0.973 2 32 19 846190 (by decide +kernel) (by decide +kernel) l41P19
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.125 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s24 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l40 l41

private abbrev l42R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.988).row

private theorem l42P16 : massPrefix l42R 0.988 4.21 128 16 ≤ 132421 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=132421) (by decide +kernel) (by decide +kernel)

private theorem l42P32 : massPrefix l42R 0.988 4.21 128 32 ≤ 372866 :=
  mass_block_step (off:=16) (len:=16) (v:=132421) (w:=240445) l42P16 (by decide +kernel)

private theorem l42P48 : massPrefix l42R 0.988 4.21 128 48 ≤ 600976 :=
  mass_block_step (off:=32) (len:=16) (v:=372866) (w:=228110) l42P32 (by decide +kernel)

private theorem l42P64 : massPrefix l42R 0.988 4.21 128 64 ≤ 784196 :=
  mass_block_step (off:=48) (len:=16) (v:=600976) (w:=183220) l42P48 (by decide +kernel)

private theorem l42P76 : massPrefix l42R 0.988 4.21 128 76 ≤ 890357 :=
  mass_block_step (off:=64) (len:=12) (v:=784196) (w:=106161) l42P64 (by decide +kernel)

private theorem l42 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.988 4.21 0.1095 0.98 2 128 76 890357 (by decide +kernel) (by decide +kernel) l42P76
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l43R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ 0.988).row

private theorem l43P16 : massPrefix l43R 0.988 4.21 32 16 ≤ 706486 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=706486) (by decide +kernel) (by decide +kernel)

private theorem l43P18 : massPrefix l43R 0.988 4.21 32 18 ≤ 785744 :=
  mass_block_step (off:=16) (len:=2) (v:=706486) (w:=79258) l43P16 (by decide +kernel)

private theorem l43 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.988 4.21 0.2142 0.973 2 32 18 785744 (by decide +kernel) (by decide +kernel) l43P18
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s25 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l42 l43

private theorem s26 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.split _ .degree 344 s24 s25

theorem CoupledTwentyC041 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ := s26




private abbrev l44R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ 0.979).row

private theorem l44P16 : massPrefix l44R 0.979 4.85 256 16 ≤ 39221 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=39221) (by decide +kernel) (by decide +kernel)

private theorem l44P32 : massPrefix l44R 0.979 4.85 256 32 ≤ 132207 :=
  mass_block_step (off:=16) (len:=16) (v:=39221) (w:=92986) l44P16 (by decide +kernel)

private theorem l44P48 : massPrefix l44R 0.979 4.85 256 48 ≤ 249331 :=
  mass_block_step (off:=32) (len:=16) (v:=132207) (w:=117124) l44P32 (by decide +kernel)

private theorem l44P64 : massPrefix l44R 0.979 4.85 256 64 ≤ 370015 :=
  mass_block_step (off:=48) (len:=16) (v:=249331) (w:=120684) l44P48 (by decide +kernel)

private theorem l44P80 : massPrefix l44R 0.979 4.85 256 80 ≤ 485930 :=
  mass_block_step (off:=64) (len:=16) (v:=370015) (w:=115915) l44P64 (by decide +kernel)

private theorem l44P96 : massPrefix l44R 0.979 4.85 256 96 ≤ 596340 :=
  mass_block_step (off:=80) (len:=16) (v:=485930) (w:=110410) l44P80 (by decide +kernel)

private theorem l44P112 : massPrefix l44R 0.979 4.85 256 112 ≤ 697499 :=
  mass_block_step (off:=96) (len:=16) (v:=596340) (w:=101159) l44P96 (by decide +kernel)

private theorem l44P128 : massPrefix l44R 0.979 4.85 256 128 ≤ 786125 :=
  mass_block_step (off:=112) (len:=16) (v:=697499) (w:=88626) l44P112 (by decide +kernel)

private theorem l44P143 : massPrefix l44R 0.979 4.85 256 143 ≤ 863420 :=
  mass_block_step (off:=128) (len:=15) (v:=786125) (w:=77295) l44P128 (by decide +kernel)

private theorem l44 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.979 4.85 0.1365 0.978 4 256 143 863420 (by decide +kernel) (by decide +kernel) l44P143
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l45R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.989).row

private theorem l45P16 : massPrefix l45R 0.989 4.27 256 16 ≤ 39209 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=39209) (by decide +kernel) (by decide +kernel)

private theorem l45P32 : massPrefix l45R 0.989 4.27 256 32 ≤ 132123 :=
  mass_block_step (off:=16) (len:=16) (v:=39209) (w:=92914) l45P16 (by decide +kernel)

private theorem l45P48 : massPrefix l45R 0.989 4.27 256 48 ≤ 249083 :=
  mass_block_step (off:=32) (len:=16) (v:=132123) (w:=116960) l45P32 (by decide +kernel)

private theorem l45P64 : massPrefix l45R 0.989 4.27 256 64 ≤ 369513 :=
  mass_block_step (off:=48) (len:=16) (v:=249083) (w:=120430) l45P48 (by decide +kernel)

private theorem l45P80 : massPrefix l45R 0.989 4.27 256 80 ≤ 485117 :=
  mass_block_step (off:=64) (len:=16) (v:=369513) (w:=115604) l45P64 (by decide +kernel)

private theorem l45P96 : massPrefix l45R 0.989 4.27 256 96 ≤ 595049 :=
  mass_block_step (off:=80) (len:=16) (v:=485117) (w:=109932) l45P80 (by decide +kernel)

private theorem l45P112 : massPrefix l45R 0.989 4.27 256 112 ≤ 695421 :=
  mass_block_step (off:=96) (len:=16) (v:=595049) (w:=100372) l45P96 (by decide +kernel)

private theorem l45P128 : massPrefix l45R 0.989 4.27 256 128 ≤ 783024 :=
  mass_block_step (off:=112) (len:=16) (v:=695421) (w:=87603) l45P112 (by decide +kernel)

private theorem l45P144 : massPrefix l45R 0.989 4.27 256 144 ≤ 860257 :=
  mass_block_step (off:=128) (len:=16) (v:=783024) (w:=77233) l45P128 (by decide +kernel)

private theorem l45P153 : massPrefix l45R 0.989 4.27 256 153 ≤ 900387 :=
  mass_block_step (off:=144) (len:=9) (v:=860257) (w:=40130) l45P144 (by decide +kernel)

private theorem l45 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.989 4.27 0.0995 0.984 2 256 153 900387 (by decide +kernel) (by decide +kernel) l45P153
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l46R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ 0.989).row

private theorem l46P16 : massPrefix l46R 0.989 4.27 32 16 ≤ 713818 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=713818) (by decide +kernel) (by decide +kernel)

private theorem l46P18 : massPrefix l46R 0.989 4.27 32 18 ≤ 797718 :=
  mass_block_step (off:=16) (len:=2) (v:=713818) (w:=83900) l46P16 (by decide +kernel)

private theorem l46 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.989 4.27 0.2022 0.978 2 32 18 797718 (by decide +kernel) (by decide +kernel) l46P18
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s27 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l45 l46

private theorem s28 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l44 s27

theorem CoupledTwentyC043 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,0.2725⟩⟩ := s28


end Borcea.InnerRadial
