import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l21R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.921).row

private theorem l21P16 : massPrefix l21R 0.921 9.81 64 16 ≤ 467059 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=467059) (by decide +kernel) (by decide +kernel)

private theorem l21P32 : massPrefix l21R 0.921 9.81 64 32 ≤ 859513 :=
  mass_block_step (off:=16) (len:=16) (v:=467059) (w:=392454) l21P16 (by decide +kernel)

private theorem l21P35 : massPrefix l21R 0.921 9.81 64 35 ≤ 903510 :=
  mass_block_step (off:=32) (len:=3) (v:=859513) (w:=43997) l21P32 (by decide +kernel)

private theorem l21 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  MassCovered.row _ 0.921 9.81 0.0964 0.96 1000 64 35 903510 (by decide +kernel) (by decide +kernel) l21P35
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l22R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.3125⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l22P16 : massPrefix l22R 0.946 6.33 256 16 ≤ 52476 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=52476) (by decide +kernel) (by decide +kernel)

private theorem l22P32 : massPrefix l22R 0.946 6.33 256 32 ≤ 165943 :=
  mass_block_step (off:=16) (len:=16) (v:=52476) (w:=113467) l22P16 (by decide +kernel)

private theorem l22P48 : massPrefix l22R 0.946 6.33 256 48 ≤ 294700 :=
  mass_block_step (off:=32) (len:=16) (v:=165943) (w:=128757) l22P32 (by decide +kernel)

private theorem l22P64 : massPrefix l22R 0.946 6.33 256 64 ≤ 419854 :=
  mass_block_step (off:=48) (len:=16) (v:=294700) (w:=125154) l22P48 (by decide +kernel)

private theorem l22P80 : massPrefix l22R 0.946 6.33 256 80 ≤ 536009 :=
  mass_block_step (off:=64) (len:=16) (v:=419854) (w:=116155) l22P64 (by decide +kernel)

private theorem l22P96 : massPrefix l22R 0.946 6.33 256 96 ≤ 636172 :=
  mass_block_step (off:=80) (len:=16) (v:=536009) (w:=100163) l22P80 (by decide +kernel)

private theorem l22P112 : massPrefix l22R 0.946 6.33 256 112 ≤ 717343 :=
  mass_block_step (off:=96) (len:=16) (v:=636172) (w:=81171) l22P96 (by decide +kernel)

private theorem l22P128 : massPrefix l22R 0.946 6.33 256 128 ≤ 779725 :=
  mass_block_step (off:=112) (len:=16) (v:=717343) (w:=62382) l22P112 (by decide +kernel)

private theorem l22P144 : massPrefix l22R 0.946 6.33 256 144 ≤ 829546 :=
  mass_block_step (off:=128) (len:=16) (v:=779725) (w:=49821) l22P128 (by decide +kernel)

private theorem l22P160 : massPrefix l22R 0.946 6.33 256 160 ≤ 870897 :=
  mass_block_step (off:=144) (len:=16) (v:=829546) (w:=41351) l22P144 (by decide +kernel)

private theorem l22P176 : massPrefix l22R 0.946 6.33 256 176 ≤ 904880 :=
  mass_block_step (off:=160) (len:=16) (v:=870897) (w:=33983) l22P160 (by decide +kernel)

private theorem l22P192 : massPrefix l22R 0.946 6.33 256 192 ≤ 932575 :=
  mass_block_step (off:=176) (len:=16) (v:=904880) (w:=27695) l22P176 (by decide +kernel)

private theorem l22P193 : massPrefix l22R 0.946 6.33 256 193 ≤ 934130 :=
  mass_block_step (off:=192) (len:=1) (v:=932575) (w:=1555) l22P192 (by decide +kernel)

private theorem l22 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.946 6.33 0.0658 0.966 8 256 193 934130 (by decide +kernel) (by decide +kernel) l22P193
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l23R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.3125⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.953).row

private theorem l23P16 : massPrefix l23R 0.953 6.4 32 16 ≤ 821809 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=821809) (by decide +kernel) (by decide +kernel)

private theorem l23P26 : massPrefix l23R 0.953 6.4 32 26 ≤ 955687 :=
  mass_block_step (off:=16) (len:=10) (v:=821809) (w:=133878) l23P16 (by decide +kernel)

private theorem l23 : MassCovered ⟨⟨0.29,0.3125⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.953 6.4 0.0442 0.966 8 32 26 955687 (by decide +kernel) (by decide +kernel) l23P26
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s12 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .degree 344 l22 l23

private abbrev l24R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.3125,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l24P16 : massPrefix l24R 0.946 6.33 64 16 ≤ 464741 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=464741) (by decide +kernel) (by decide +kernel)

private theorem l24P32 : massPrefix l24R 0.946 6.33 64 32 ≤ 801349 :=
  mass_block_step (off:=16) (len:=16) (v:=464741) (w:=336608) l24P16 (by decide +kernel)

private theorem l24P48 : massPrefix l24R 0.946 6.33 64 48 ≤ 919692 :=
  mass_block_step (off:=32) (len:=16) (v:=801349) (w:=118343) l24P32 (by decide +kernel)

private theorem l24P53 : massPrefix l24R 0.946 6.33 64 53 ≤ 942169 :=
  mass_block_step (off:=48) (len:=5) (v:=919692) (w:=22477) l24P48 (by decide +kernel)

private theorem l24 : MassCovered ⟨⟨0.3125,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.946 6.33 0.0577 0.96 8 64 53 942169 (by decide +kernel) (by decide +kernel) l24P53
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s13 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.3125 s12 l24

private theorem s14 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .det 0.0009 l21 s13

private abbrev l25R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.921).row

private theorem l25P16 : massPrefix l25R 0.921 6.46 64 16 ≤ 483440 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=483440) (by decide +kernel) (by decide +kernel)

private theorem l25P32 : massPrefix l25R 0.921 6.46 64 32 ≤ 796710 :=
  mass_block_step (off:=16) (len:=16) (v:=483440) (w:=313270) l25P16 (by decide +kernel)

private theorem l25P48 : massPrefix l25R 0.921 6.46 64 48 ≤ 894277 :=
  mass_block_step (off:=32) (len:=16) (v:=796710) (w:=97567) l25P32 (by decide +kernel)

private theorem l25P56 : massPrefix l25R 0.921 6.46 64 56 ≤ 923023 :=
  mass_block_step (off:=48) (len:=8) (v:=894277) (w:=28746) l25P48 (by decide +kernel)

private theorem l25 : MassCovered ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.921 6.46 0.0769 0.96 1000 64 56 923023 (by decide +kernel) (by decide +kernel) l25P56
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s15 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .degree 388 s14 l25

theorem CoupledTwentyC025 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ := s15




private abbrev l26R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.898).row

private theorem l26P11 : massPrefix l26R 0.898 9.81 16 11 ≤ 926507 :=
  mass_block_step (off:=0) (len:=11) (v:=0) (w:=926507) (by decide +kernel) (by decide +kernel)

private theorem l26 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  MassCovered.row _ 0.898 9.81 0.0734 0.948 1000 16 11 926507 (by decide +kernel) (by decide +kernel) l26P11
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l27R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l27P16 : massPrefix l27R 0.946 6.33 256 16 ≤ 62317 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=62317) (by decide +kernel) (by decide +kernel)

private theorem l27P32 : massPrefix l27R 0.946 6.33 256 32 ≤ 157427 :=
  mass_block_step (off:=16) (len:=16) (v:=62317) (w:=95110) l27P16 (by decide +kernel)

private theorem l27P48 : massPrefix l27R 0.946 6.33 256 48 ≤ 254569 :=
  mass_block_step (off:=32) (len:=16) (v:=157427) (w:=97142) l27P32 (by decide +kernel)

private theorem l27P64 : massPrefix l27R 0.946 6.33 256 64 ≤ 351619 :=
  mass_block_step (off:=48) (len:=16) (v:=254569) (w:=97050) l27P48 (by decide +kernel)

private theorem l27P80 : massPrefix l27R 0.946 6.33 256 80 ≤ 442691 :=
  mass_block_step (off:=64) (len:=16) (v:=351619) (w:=91072) l27P64 (by decide +kernel)

private theorem l27P96 : massPrefix l27R 0.946 6.33 256 96 ≤ 524642 :=
  mass_block_step (off:=80) (len:=16) (v:=442691) (w:=81951) l27P80 (by decide +kernel)

private theorem l27P112 : massPrefix l27R 0.946 6.33 256 112 ≤ 596451 :=
  mass_block_step (off:=96) (len:=16) (v:=524642) (w:=71809) l27P96 (by decide +kernel)

private theorem l27P128 : massPrefix l27R 0.946 6.33 256 128 ≤ 658313 :=
  mass_block_step (off:=112) (len:=16) (v:=596451) (w:=61862) l27P112 (by decide +kernel)

private theorem l27P144 : massPrefix l27R 0.946 6.33 256 144 ≤ 716031 :=
  mass_block_step (off:=128) (len:=16) (v:=658313) (w:=57718) l27P128 (by decide +kernel)

private theorem l27P160 : massPrefix l27R 0.946 6.33 256 160 ≤ 773818 :=
  mass_block_step (off:=144) (len:=16) (v:=716031) (w:=57787) l27P144 (by decide +kernel)

private theorem l27P176 : massPrefix l27R 0.946 6.33 256 176 ≤ 827763 :=
  mass_block_step (off:=160) (len:=16) (v:=773818) (w:=53945) l27P160 (by decide +kernel)

private theorem l27P192 : massPrefix l27R 0.946 6.33 256 192 ≤ 873836 :=
  mass_block_step (off:=176) (len:=16) (v:=827763) (w:=46073) l27P176 (by decide +kernel)

private theorem l27P208 : massPrefix l27R 0.946 6.33 256 208 ≤ 910846 :=
  mass_block_step (off:=192) (len:=16) (v:=873836) (w:=37010) l27P192 (by decide +kernel)

private theorem l27P224 : massPrefix l27R 0.946 6.33 256 224 ≤ 938113 :=
  mass_block_step (off:=208) (len:=16) (v:=910846) (w:=27267) l27P208 (by decide +kernel)

private theorem l27P227 : massPrefix l27R 0.946 6.33 256 227 ≤ 942167 :=
  mass_block_step (off:=224) (len:=3) (v:=938113) (w:=4054) l27P224 (by decide +kernel)

private theorem l27 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.946 6.33 0.0577 0.948 8 256 227 942167 (by decide +kernel) (by decide +kernel) l27P227
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private theorem s16 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .det 0.0009 l26 l27

theorem CoupledTwentyC026 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ := s16




private abbrev l28R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ 0.898).row

private theorem l28P16 : massPrefix l28R 0.898 6.56 64 16 ≤ 503325 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=503325) (by decide +kernel) (by decide +kernel)

private theorem l28P32 : massPrefix l28R 0.898 6.56 64 32 ≤ 757414 :=
  mass_block_step (off:=16) (len:=16) (v:=503325) (w:=254089) l28P16 (by decide +kernel)

private theorem l28P48 : massPrefix l28R 0.898 6.56 64 48 ≤ 852019 :=
  mass_block_step (off:=32) (len:=16) (v:=757414) (w:=94605) l28P32 (by decide +kernel)

private theorem l28P54 : massPrefix l28R 0.898 6.56 64 54 ≤ 907367 :=
  mass_block_step (off:=48) (len:=6) (v:=852019) (w:=55348) l28P48 (by decide +kernel)

private theorem l28 : MassCovered ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.898 6.56 0.0925 0.948 1000 64 54 907367 (by decide +kernel) (by decide +kernel) l28P54
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

theorem CoupledTwentyC027 : MassCovered ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := l28




private abbrev l29R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.896).row

private theorem l29P16 : massPrefix l29R 0.896 6.33 256 16 ≤ 76062 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=76062) (by decide +kernel) (by decide +kernel)

private theorem l29P32 : massPrefix l29R 0.896 6.33 256 32 ≤ 210185 :=
  mass_block_step (off:=16) (len:=16) (v:=76062) (w:=134123) l29P16 (by decide +kernel)

private theorem l29P48 : massPrefix l29R 0.896 6.33 256 48 ≤ 343862 :=
  mass_block_step (off:=32) (len:=16) (v:=210185) (w:=133677) l29P32 (by decide +kernel)

private theorem l29P64 : massPrefix l29R 0.896 6.33 256 64 ≤ 471446 :=
  mass_block_step (off:=48) (len:=16) (v:=343862) (w:=127584) l29P48 (by decide +kernel)

private theorem l29P80 : massPrefix l29R 0.896 6.33 256 80 ≤ 583153 :=
  mass_block_step (off:=64) (len:=16) (v:=471446) (w:=111707) l29P64 (by decide +kernel)

private theorem l29P96 : massPrefix l29R 0.896 6.33 256 96 ≤ 673481 :=
  mass_block_step (off:=80) (len:=16) (v:=583153) (w:=90328) l29P80 (by decide +kernel)

private theorem l29P112 : massPrefix l29R 0.896 6.33 256 112 ≤ 741957 :=
  mass_block_step (off:=96) (len:=16) (v:=673481) (w:=68476) l29P96 (by decide +kernel)

private theorem l29P128 : massPrefix l29R 0.896 6.33 256 128 ≤ 791193 :=
  mass_block_step (off:=112) (len:=16) (v:=741957) (w:=49236) l29P112 (by decide +kernel)

private theorem l29P144 : massPrefix l29R 0.896 6.33 256 144 ≤ 829266 :=
  mass_block_step (off:=128) (len:=16) (v:=791193) (w:=38073) l29P128 (by decide +kernel)

private theorem l29P160 : massPrefix l29R 0.896 6.33 256 160 ≤ 860178 :=
  mass_block_step (off:=144) (len:=16) (v:=829266) (w:=30912) l29P144 (by decide +kernel)

private theorem l29P176 : massPrefix l29R 0.896 6.33 256 176 ≤ 885268 :=
  mass_block_step (off:=160) (len:=16) (v:=860178) (w:=25090) l29P160 (by decide +kernel)

private theorem l29P192 : massPrefix l29R 0.896 6.33 256 192 ≤ 905683 :=
  mass_block_step (off:=176) (len:=16) (v:=885268) (w:=20415) l29P176 (by decide +kernel)

private theorem l29P208 : massPrefix l29R 0.896 6.33 256 208 ≤ 925024 :=
  mass_block_step (off:=192) (len:=16) (v:=905683) (w:=19341) l29P192 (by decide +kernel)

private theorem l29P220 : massPrefix l29R 0.896 6.33 256 220 ≤ 941706 :=
  mass_block_step (off:=208) (len:=12) (v:=925024) (w:=16682) l29P208 (by decide +kernel)

private theorem l29 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.896 6.33 0.0582 0.947 1000 256 220 941706 (by decide +kernel) (by decide +kernel) l29P220
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l30R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ 0.896).row

private theorem l30P16 : massPrefix l30R 0.896 6.46 32 16 ≤ 799414 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=799414) (by decide +kernel) (by decide +kernel)

private theorem l30P29 : massPrefix l30R 0.896 6.46 32 29 ≤ 877987 :=
  mass_block_step (off:=16) (len:=13) (v:=799414) (w:=78573) l30P16 (by decide +kernel)

private theorem l30 : MassCovered ⟨⟨0.335,0.38⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.896 6.46 0.1219 0.947 1000 32 29 877987 (by decide +kernel) (by decide +kernel) l30P29
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s17 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .degree 388 l29 l30

private abbrev l31R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ 0.868).row

private theorem l31P16 : massPrefix l31R 0.868 9.81 32 16 ≤ 711575 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=711575) (by decide +kernel) (by decide +kernel)

private theorem l31P22 : massPrefix l31R 0.868 9.81 32 22 ≤ 841746 :=
  mass_block_step (off:=16) (len:=6) (v:=711575) (w:=130171) l31P16 (by decide +kernel)

private theorem l31 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.0009⟩⟩ :=
  MassCovered.row _ 0.868 9.81 0.1582 0.932 1000 32 22 841746 (by decide +kernel) (by decide +kernel) l31P22
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l32R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ 0.946).row

private theorem l32P16 : massPrefix l32R 0.946 6.33 64 16 ≤ 373254 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=373254) (by decide +kernel) (by decide +kernel)

private theorem l32P32 : massPrefix l32R 0.946 6.33 64 32 ≤ 610514 :=
  mass_block_step (off:=16) (len:=16) (v:=373254) (w:=237260) l32P16 (by decide +kernel)

private theorem l32P48 : massPrefix l32R 0.946 6.33 64 48 ≤ 766400 :=
  mass_block_step (off:=32) (len:=16) (v:=610514) (w:=155886) l32P32 (by decide +kernel)

private theorem l32P54 : massPrefix l32R 0.946 6.33 64 54 ≤ 862310 :=
  mass_block_step (off:=48) (len:=6) (v:=766400) (w:=95910) l32P48 (by decide +kernel)

private theorem l32 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.946 6.33 0.1376 0.932 8 64 54 862310 (by decide +kernel) (by decide +kernel) l32P54
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

private theorem s18 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .det 0.0009 l31 l32

private theorem s19 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 s17 s18

private abbrev l33R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ 0.868).row

private theorem l33P16 : massPrefix l33R 0.868 6.56 32 16 ≤ 759024 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=759024) (by decide +kernel) (by decide +kernel)

private theorem l33P27 : massPrefix l33R 0.868 6.56 32 27 ≤ 866308 :=
  mass_block_step (off:=16) (len:=11) (v:=759024) (w:=107284) l33P16 (by decide +kernel)

private theorem l33 : MassCovered ⟨⟨0.335,0.38⟩,⟨475.5,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.row _ 0.868 6.56 0.1336 0.932 1000 32 27 866308 (by decide +kernel) (by decide +kernel) l33P27
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s20 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ :=
  MassCovered.split _ .degree 475.5 s19 l33

theorem CoupledTwentyC028 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨(1/6),0.35⟩,⟨0,0.03⟩⟩ := s20


end Borcea.InnerRadial
