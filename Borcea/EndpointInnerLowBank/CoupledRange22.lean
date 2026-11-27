import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l251R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.533333,0.9⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l251P16 : massPrefix l251R 0.973 3.5 64 16 ≤ 207440 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=207440) (by decide +kernel) (by decide +kernel)

private theorem l251P32 : massPrefix l251R 0.973 3.5 64 32 ≤ 418155 :=
  mass_block_step (off:=16) (len:=16) (v:=207440) (w:=210715) l251P16 (by decide +kernel)

private theorem l251P48 : massPrefix l251R 0.973 3.5 64 48 ≤ 595612 :=
  mass_block_step (off:=32) (len:=16) (v:=418155) (w:=177457) l251P32 (by decide +kernel)

private theorem l251P59 : massPrefix l251R 0.973 3.5 64 59 ≤ 716862 :=
  mass_block_step (off:=48) (len:=11) (v:=595612) (w:=121250) l251P48 (by decide +kernel)

private theorem l251 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.533333,0.9⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.283 0.913 4 64 59 716862 (by decide +kernel) (by decide +kernel) l251P59
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l252R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l252P16 : massPrefix l252R 0.993 2.84 32 16 ≤ 439931 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=439931) (by decide +kernel) (by decide +kernel)

private theorem l252P26 : massPrefix l252R 0.993 2.84 32 26 ≤ 714754 :=
  mass_block_step (off:=16) (len:=10) (v:=439931) (w:=274823) l252P16 (by decide +kernel)

private theorem l252 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2851 0.949 1 32 26 714754 (by decide +kernel) (by decide +kernel) l252P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l253R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l253P16 : massPrefix l253R 0.993 2.84 64 16 ≤ 196498 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=196498) (by decide +kernel) (by decide +kernel)

private theorem l253P32 : massPrefix l253R 0.993 2.84 64 32 ≤ 382873 :=
  mass_block_step (off:=16) (len:=16) (v:=196498) (w:=186375) l253P16 (by decide +kernel)

private theorem l253P48 : massPrefix l253R 0.993 2.84 64 48 ≤ 579370 :=
  mass_block_step (off:=32) (len:=16) (v:=382873) (w:=196497) l253P32 (by decide +kernel)

private theorem l253P56 : massPrefix l253R 0.993 2.84 64 56 ≤ 704580 :=
  mass_block_step (off:=48) (len:=8) (v:=579370) (w:=125210) l253P48 (by decide +kernel)

private theorem l253 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2953 0.928 1 64 56 704580 (by decide +kernel) (by decide +kernel) l253P56
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.075 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s169 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,475.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.245 l252 l253

private abbrev l254R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨475.5,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l254P16 : massPrefix l254R 0.995 3.07 32 16 ≤ 407060 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=407060) (by decide +kernel) (by decide +kernel)

private theorem l254P29 : massPrefix l254R 0.995 3.07 32 29 ≤ 754445 :=
  mass_block_step (off:=16) (len:=13) (v:=407060) (w:=347385) l254P16 (by decide +kernel)

private theorem l254 : MassCovered ⟨⟨0.2,0.29⟩,⟨475.5,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2455 0.928 1 32 29 754445 (by decide +kernel) (by decide +kernel) l254P29
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.05 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s170 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 475.5 s169 l254

private abbrev l255R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.716667,0.9⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l255P16 : massPrefix l255R 0.993 2.84 32 16 ≤ 299732 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=299732) (by decide +kernel) (by decide +kernel)

private theorem l255P30 : massPrefix l255R 0.993 2.84 32 30 ≤ 607767 :=
  mass_block_step (off:=16) (len:=14) (v:=299732) (w:=308035) l255P16 (by decide +kernel)

private theorem l255 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.716667,0.9⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.3921 0.913 1 32 30 607767 (by decide +kernel) (by decide +kernel) l255P30
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s171 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.533333,0.9⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.716667 s170 l255

private theorem s172 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l251 s171

theorem CoupledTwentyC166 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ := s172




private abbrev l256R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l256P16 : massPrefix l256R 0.987 3.23 64 16 ≤ 185462 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=185462) (by decide +kernel) (by decide +kernel)

private theorem l256P32 : massPrefix l256R 0.987 3.23 64 32 ≤ 296964 :=
  mass_block_step (off:=16) (len:=16) (v:=185462) (w:=111502) l256P16 (by decide +kernel)

private theorem l256P48 : massPrefix l256R 0.987 3.23 64 48 ≤ 417813 :=
  mass_block_step (off:=32) (len:=16) (v:=296964) (w:=120849) l256P32 (by decide +kernel)

private theorem l256P61 : massPrefix l256R 0.987 3.23 64 61 ≤ 601366 :=
  mass_block_step (off:=48) (len:=13) (v:=417813) (w:=183553) l256P48 (by decide +kernel)

private theorem l256 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.3985 0.913 4 64 61 601366 (by decide +kernel) (by decide +kernel) l256P61
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.009 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem CoupledTwentyC167 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ := l256




private abbrev l257R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l257P16 : massPrefix l257R 0.973 3.5 64 16 ≤ 192585 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=192585) (by decide +kernel) (by decide +kernel)

private theorem l257P32 : massPrefix l257R 0.973 3.5 64 32 ≤ 330520 :=
  mass_block_step (off:=16) (len:=16) (v:=192585) (w:=137935) l257P16 (by decide +kernel)

private theorem l257P48 : massPrefix l257R 0.973 3.5 64 48 ≤ 524435 :=
  mass_block_step (off:=32) (len:=16) (v:=330520) (w:=193915) l257P32 (by decide +kernel)

private theorem l257P59 : massPrefix l257R 0.973 3.5 64 59 ≤ 716947 :=
  mass_block_step (off:=48) (len:=11) (v:=524435) (w:=192512) l257P48 (by decide +kernel)

private theorem l257 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.283 0.879 4 64 59 716947 (by decide +kernel) (by decide +kernel) l257P59
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l258R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l258P16 : massPrefix l258R 0.993 2.84 256 16 ≤ 41802 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=41802) (by decide +kernel) (by decide +kernel)

private theorem l258P32 : massPrefix l258R 0.993 2.84 256 32 ≤ 89717 :=
  mass_block_step (off:=16) (len:=16) (v:=41802) (w:=47915) l258P16 (by decide +kernel)

private theorem l258P48 : massPrefix l258R 0.993 2.84 256 48 ≤ 132956 :=
  mass_block_step (off:=32) (len:=16) (v:=89717) (w:=43239) l258P32 (by decide +kernel)

private theorem l258P64 : massPrefix l258R 0.993 2.84 256 64 ≤ 169306 :=
  mass_block_step (off:=48) (len:=16) (v:=132956) (w:=36350) l258P48 (by decide +kernel)

private theorem l258P80 : massPrefix l258R 0.993 2.84 256 80 ≤ 200712 :=
  mass_block_step (off:=64) (len:=16) (v:=169306) (w:=31406) l258P64 (by decide +kernel)

private theorem l258P96 : massPrefix l258R 0.993 2.84 256 96 ≤ 229805 :=
  mass_block_step (off:=80) (len:=16) (v:=200712) (w:=29093) l258P80 (by decide +kernel)

private theorem l258P112 : massPrefix l258R 0.993 2.84 256 112 ≤ 259387 :=
  mass_block_step (off:=96) (len:=16) (v:=229805) (w:=29582) l258P96 (by decide +kernel)

private theorem l258P128 : massPrefix l258R 0.993 2.84 256 128 ≤ 291927 :=
  mass_block_step (off:=112) (len:=16) (v:=259387) (w:=32540) l258P112 (by decide +kernel)

private theorem l258P144 : massPrefix l258R 0.993 2.84 256 144 ≤ 326745 :=
  mass_block_step (off:=128) (len:=16) (v:=291927) (w:=34818) l258P128 (by decide +kernel)

private theorem l258P160 : massPrefix l258R 0.993 2.84 256 160 ≤ 365181 :=
  mass_block_step (off:=144) (len:=16) (v:=326745) (w:=38436) l258P144 (by decide +kernel)

private theorem l258P176 : massPrefix l258R 0.993 2.84 256 176 ≤ 409049 :=
  mass_block_step (off:=160) (len:=16) (v:=365181) (w:=43868) l258P160 (by decide +kernel)

private theorem l258P192 : massPrefix l258R 0.993 2.84 256 192 ≤ 460452 :=
  mass_block_step (off:=176) (len:=16) (v:=409049) (w:=51403) l258P176 (by decide +kernel)

private theorem l258P208 : massPrefix l258R 0.993 2.84 256 208 ≤ 521820 :=
  mass_block_step (off:=192) (len:=16) (v:=460452) (w:=61368) l258P192 (by decide +kernel)

private theorem l258P224 : massPrefix l258R 0.993 2.84 256 224 ≤ 596026 :=
  mass_block_step (off:=208) (len:=16) (v:=521820) (w:=74206) l258P208 (by decide +kernel)

private theorem l258P237 : massPrefix l258R 0.993 2.84 256 237 ≤ 673892 :=
  mass_block_step (off:=224) (len:=13) (v:=596026) (w:=77866) l258P224 (by decide +kernel)

private theorem l258 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.326 0.905 1 256 237 673892 (by decide +kernel) (by decide +kernel) l258P237
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l259R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l259P16 : massPrefix l259R 0.993 2.84 256 16 ≤ 43394 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=43394) (by decide +kernel) (by decide +kernel)

private theorem l259P32 : massPrefix l259R 0.993 2.84 256 32 ≤ 87584 :=
  mass_block_step (off:=16) (len:=16) (v:=43394) (w:=44190) l259P16 (by decide +kernel)

private theorem l259P48 : massPrefix l259R 0.993 2.84 256 48 ≤ 120199 :=
  mass_block_step (off:=32) (len:=16) (v:=87584) (w:=32615) l259P32 (by decide +kernel)

private theorem l259P64 : massPrefix l259R 0.993 2.84 256 64 ≤ 143370 :=
  mass_block_step (off:=48) (len:=16) (v:=120199) (w:=23171) l259P48 (by decide +kernel)

private theorem l259P80 : massPrefix l259R 0.993 2.84 256 80 ≤ 161007 :=
  mass_block_step (off:=64) (len:=16) (v:=143370) (w:=17637) l259P64 (by decide +kernel)

private theorem l259P96 : massPrefix l259R 0.993 2.84 256 96 ≤ 176077 :=
  mass_block_step (off:=80) (len:=16) (v:=161007) (w:=15070) l259P80 (by decide +kernel)

private theorem l259P112 : massPrefix l259R 0.993 2.84 256 112 ≤ 190936 :=
  mass_block_step (off:=96) (len:=16) (v:=176077) (w:=14859) l259P96 (by decide +kernel)

private theorem l259P128 : massPrefix l259R 0.993 2.84 256 128 ≤ 208235 :=
  mass_block_step (off:=112) (len:=16) (v:=190936) (w:=17299) l259P112 (by decide +kernel)

private theorem l259P144 : massPrefix l259R 0.993 2.84 256 144 ≤ 232599 :=
  mass_block_step (off:=128) (len:=16) (v:=208235) (w:=24364) l259P128 (by decide +kernel)

private theorem l259P160 : massPrefix l259R 0.993 2.84 256 160 ≤ 267947 :=
  mass_block_step (off:=144) (len:=16) (v:=232599) (w:=35348) l259P144 (by decide +kernel)

private theorem l259P176 : massPrefix l259R 0.993 2.84 256 176 ≤ 312477 :=
  mass_block_step (off:=160) (len:=16) (v:=267947) (w:=44530) l259P160 (by decide +kernel)

private theorem l259P192 : massPrefix l259R 0.993 2.84 256 192 ≤ 369886 :=
  mass_block_step (off:=176) (len:=16) (v:=312477) (w:=57409) l259P176 (by decide +kernel)

private theorem l259P208 : massPrefix l259R 0.993 2.84 256 208 ≤ 444761 :=
  mass_block_step (off:=192) (len:=16) (v:=369886) (w:=74875) l259P192 (by decide +kernel)

private theorem l259P224 : massPrefix l259R 0.993 2.84 256 224 ≤ 542178 :=
  mass_block_step (off:=208) (len:=16) (v:=444761) (w:=97417) l259P208 (by decide +kernel)

private theorem l259P237 : massPrefix l259R 0.993 2.84 256 237 ≤ 648865 :=
  mass_block_step (off:=224) (len:=13) (v:=542178) (w:=106687) l259P224 (by decide +kernel)

private theorem l259 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.351 0.879 1 256 237 648865 (by decide +kernel) (by decide +kernel) l259P237
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.019 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s173 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.335 l258 l259

private theorem s174 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.716667⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l257 s173

private abbrev l260R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.716667,0.9⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l260P16 : massPrefix l260R 0.973 2.84 32 16 ≤ 184886 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=184886) (by decide +kernel) (by decide +kernel)

private theorem l260P30 : massPrefix l260R 0.973 2.84 32 30 ≤ 408725 :=
  mass_block_step (off:=16) (len:=14) (v:=184886) (w:=223839) l260P16 (by decide +kernel)

private theorem l260 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.716667,0.9⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.973 2.84 0.5912 0.858 4 32 30 408725 (by decide +kernel) (by decide +kernel) l260P30
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s175 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,650.5⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.716667 s174 l260

private abbrev l261R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l261P16 : massPrefix l261R 0.987 3.23 64 16 ≤ 116070 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=116070) (by decide +kernel) (by decide +kernel)

private theorem l261P32 : massPrefix l261R 0.987 3.23 64 32 ≤ 126237 :=
  mass_block_step (off:=16) (len:=16) (v:=116070) (w:=10167) l261P16 (by decide +kernel)

private theorem l261P48 : massPrefix l261R 0.987 3.23 64 48 ≤ 182195 :=
  mass_block_step (off:=32) (len:=16) (v:=126237) (w:=55958) l261P32 (by decide +kernel)

private theorem l261P61 : massPrefix l261R 0.987 3.23 64 61 ≤ 455584 :=
  mass_block_step (off:=48) (len:=13) (v:=182195) (w:=273389) l261P48 (by decide +kernel)

private theorem l261 : MassCovered ⟨⟨0.29,0.38⟩,⟨650.5,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.5443 0.858 4 64 61 455584 (by decide +kernel) (by decide +kernel) l261P61
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.007 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s176 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 650.5 s175 l261

theorem CoupledTwentyC168 : MassCovered ⟨⟨0.29,0.38⟩,⟨300,1001⟩,⟨0.533333,0.9⟩,⟨0.03,1⟩⟩ := s176


end Borcea.InnerRadial
