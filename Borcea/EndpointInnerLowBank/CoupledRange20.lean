import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l227R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.2725⟩⟩ 0.973).row

private theorem l227P16 : massPrefix l227R 0.973 4.14 256 16 ≤ 53053 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=53053) (by decide +kernel) (by decide +kernel)

private theorem l227P32 : massPrefix l227R 0.973 4.14 256 32 ≤ 126312 :=
  mass_block_step (off:=16) (len:=16) (v:=53053) (w:=73259) l227P16 (by decide +kernel)

private theorem l227P48 : massPrefix l227R 0.973 4.14 256 48 ≤ 202263 :=
  mass_block_step (off:=32) (len:=16) (v:=126312) (w:=75951) l227P32 (by decide +kernel)

private theorem l227P64 : massPrefix l227R 0.973 4.14 256 64 ≤ 275758 :=
  mass_block_step (off:=48) (len:=16) (v:=202263) (w:=73495) l227P48 (by decide +kernel)

private theorem l227P80 : massPrefix l227R 0.973 4.14 256 80 ≤ 344107 :=
  mass_block_step (off:=64) (len:=16) (v:=275758) (w:=68349) l227P64 (by decide +kernel)

private theorem l227P96 : massPrefix l227R 0.973 4.14 256 96 ≤ 407260 :=
  mass_block_step (off:=80) (len:=16) (v:=344107) (w:=63153) l227P80 (by decide +kernel)

private theorem l227P112 : massPrefix l227R 0.973 4.14 256 112 ≤ 466128 :=
  mass_block_step (off:=96) (len:=16) (v:=407260) (w:=58868) l227P96 (by decide +kernel)

private theorem l227P128 : massPrefix l227R 0.973 4.14 256 128 ≤ 522030 :=
  mass_block_step (off:=112) (len:=16) (v:=466128) (w:=55902) l227P112 (by decide +kernel)

private theorem l227P144 : massPrefix l227R 0.973 4.14 256 144 ≤ 582038 :=
  mass_block_step (off:=128) (len:=16) (v:=522030) (w:=60008) l227P128 (by decide +kernel)

private theorem l227P160 : massPrefix l227R 0.973 4.14 256 160 ≤ 651711 :=
  mass_block_step (off:=144) (len:=16) (v:=582038) (w:=69673) l227P144 (by decide +kernel)

private theorem l227P176 : massPrefix l227R 0.973 4.14 256 176 ≤ 720534 :=
  mass_block_step (off:=160) (len:=16) (v:=651711) (w:=68823) l227P160 (by decide +kernel)

private theorem l227P192 : massPrefix l227R 0.973 4.14 256 192 ≤ 786331 :=
  mass_block_step (off:=176) (len:=16) (v:=720534) (w:=65797) l227P176 (by decide +kernel)

private theorem l227P208 : massPrefix l227R 0.973 4.14 256 208 ≤ 851130 :=
  mass_block_step (off:=192) (len:=16) (v:=786331) (w:=64799) l227P192 (by decide +kernel)

private theorem l227P214 : massPrefix l227R 0.973 4.14 256 214 ≤ 875964 :=
  mass_block_step (off:=208) (len:=6) (v:=851130) (w:=24834) l227P208 (by decide +kernel)

private theorem l227 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.973 4.14 0.124 0.936 4 256 214 875964 (by decide +kernel) (by decide +kernel) l227P214
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.05 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l228R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.2725⟩⟩ 0.973).row

private theorem l228P16 : massPrefix l228R 0.973 4.14 32 16 ≤ 476616 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=476616) (by decide +kernel) (by decide +kernel)

private theorem l228P28 : massPrefix l228R 0.973 4.14 32 28 ≤ 780096 :=
  mass_block_step (off:=16) (len:=12) (v:=476616) (w:=303480) l228P16 (by decide +kernel)

private theorem l228 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.973 4.14 0.2198 0.925 4 32 28 780096 (by decide +kernel) (by decide +kernel) l228P28
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.035 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s152 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 l227 l228

private abbrev l229R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l229P16 : massPrefix l229R 0.986 3.5 256 16 ≤ 53038 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=53038) (by decide +kernel) (by decide +kernel)

private theorem l229P32 : massPrefix l229R 0.986 3.5 256 32 ≤ 126243 :=
  mass_block_step (off:=16) (len:=16) (v:=53038) (w:=73205) l229P16 (by decide +kernel)

private theorem l229P48 : massPrefix l229R 0.986 3.5 256 48 ≤ 201923 :=
  mass_block_step (off:=32) (len:=16) (v:=126243) (w:=75680) l229P32 (by decide +kernel)

private theorem l229P64 : massPrefix l229R 0.986 3.5 256 64 ≤ 274724 :=
  mass_block_step (off:=48) (len:=16) (v:=201923) (w:=72801) l229P48 (by decide +kernel)

private theorem l229P80 : massPrefix l229R 0.986 3.5 256 80 ≤ 342055 :=
  mass_block_step (off:=64) (len:=16) (v:=274724) (w:=67331) l229P64 (by decide +kernel)

private theorem l229P96 : massPrefix l229R 0.986 3.5 256 96 ≤ 403943 :=
  mass_block_step (off:=80) (len:=16) (v:=342055) (w:=61888) l229P80 (by decide +kernel)

private theorem l229P112 : massPrefix l229R 0.986 3.5 256 112 ≤ 461354 :=
  mass_block_step (off:=96) (len:=16) (v:=403943) (w:=57411) l229P96 (by decide +kernel)

private theorem l229P128 : massPrefix l229R 0.986 3.5 256 128 ≤ 515625 :=
  mass_block_step (off:=112) (len:=16) (v:=461354) (w:=54271) l229P112 (by decide +kernel)

private theorem l229P144 : massPrefix l229R 0.986 3.5 256 144 ≤ 573705 :=
  mass_block_step (off:=128) (len:=16) (v:=515625) (w:=58080) l229P128 (by decide +kernel)

private theorem l229P160 : massPrefix l229R 0.986 3.5 256 160 ≤ 643151 :=
  mass_block_step (off:=144) (len:=16) (v:=573705) (w:=69446) l229P144 (by decide +kernel)

private theorem l229P176 : massPrefix l229R 0.986 3.5 256 176 ≤ 729420 :=
  mass_block_step (off:=160) (len:=16) (v:=643151) (w:=86269) l229P160 (by decide +kernel)

private theorem l229P192 : massPrefix l229R 0.986 3.5 256 192 ≤ 820519 :=
  mass_block_step (off:=176) (len:=16) (v:=729420) (w:=91099) l229P176 (by decide +kernel)

private theorem l229P201 : massPrefix l229R 0.986 3.5 256 201 ≤ 873238 :=
  mass_block_step (off:=192) (len:=9) (v:=820519) (w:=52719) l229P192 (by decide +kernel)

private theorem l229 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1267 0.936 2 256 201 873238 (by decide +kernel) (by decide +kernel) l229P201
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l230R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l230P16 : massPrefix l230R 0.986 3.5 32 16 ≤ 473022 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=473022) (by decide +kernel) (by decide +kernel)

private theorem l230P27 : massPrefix l230R 0.986 3.5 32 27 ≤ 838277 :=
  mass_block_step (off:=16) (len:=11) (v:=473022) (w:=365255) l230P16 (by decide +kernel)

private theorem l230 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1616 0.925 2 32 27 838277 (by decide +kernel) (by decide +kernel) l230P27
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s153 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 l229 l230

private theorem s154 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 s152 s153

private abbrev l231R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.515⟩⟩ 0.983).row

private theorem l231P16 : massPrefix l231R 0.983 3.73 64 16 ≤ 258859 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=258859) (by decide +kernel) (by decide +kernel)

private theorem l231P32 : massPrefix l231R 0.983 3.73 64 32 ≤ 367629 :=
  mass_block_step (off:=16) (len:=16) (v:=258859) (w:=108770) l231P16 (by decide +kernel)

private theorem l231P48 : massPrefix l231R 0.983 3.73 64 48 ≤ 590260 :=
  mass_block_step (off:=32) (len:=16) (v:=367629) (w:=222631) l231P32 (by decide +kernel)

private theorem l231P56 : massPrefix l231R 0.983 3.73 64 56 ≤ 781792 :=
  mass_block_step (off:=48) (len:=8) (v:=590260) (w:=191532) l231P48 (by decide +kernel)

private theorem l231 : MassCovered ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.983 3.73 0.2181 0.925 4 64 56 781792 (by decide +kernel) (by decide +kernel) l231P56
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.035 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s155 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .degree 475.5 s154 l231

theorem CoupledTwentyC154 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.35,0.533333⟩,⟨0.03,0.515⟩⟩ := s155




private abbrev l232R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l232P16 : massPrefix l232R 0.993 2.84 64 16 ≤ 278914 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=278914) (by decide +kernel) (by decide +kernel)

private theorem l232P32 : massPrefix l232R 0.993 2.84 64 32 ≤ 516914 :=
  mass_block_step (off:=16) (len:=16) (v:=278914) (w:=238000) l232P16 (by decide +kernel)

private theorem l232P47 : massPrefix l232R 0.993 2.84 64 47 ≤ 797587 :=
  mass_block_step (off:=32) (len:=15) (v:=516914) (w:=280673) l232P32 (by decide +kernel)

private theorem l232 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2023 0.945 1 64 47 797587 (by decide +kernel) (by decide +kernel) l232P47
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l233R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.3125,0.335⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l233P16 : massPrefix l233R 0.993 2.84 32 16 ≤ 505647 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=505647) (by decide +kernel) (by decide +kernel)

private theorem l233P24 : massPrefix l233R 0.993 2.84 32 24 ≤ 782212 :=
  mass_block_step (off:=16) (len:=8) (v:=505647) (w:=276565) l233P16 (by decide +kernel)

private theorem l233 : MassCovered ⟨⟨0.3125,0.335⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2177 0.936 1 32 24 782212 (by decide +kernel) (by decide +kernel) l233P24
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s156 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.3125 l232 l233

private abbrev l234R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l234P16 : massPrefix l234R 0.994 2.97 32 16 ≤ 470883 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=470883) (by decide +kernel) (by decide +kernel)

private theorem l234P25 : massPrefix l234R 0.994 2.97 32 25 ≤ 757738 :=
  mass_block_step (off:=16) (len:=9) (v:=470883) (w:=286855) l234P16 (by decide +kernel)

private theorem l234 : MassCovered ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.2422 0.936 1 32 25 757738 (by decide +kernel) (by decide +kernel) l234P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s157 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 388 s156 l234

private abbrev l235R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l235P13 : massPrefix l235R 0.995 3.07 16 13 ≤ 810993 :=
  mass_block_step (off:=0) (len:=13) (v:=0) (w:=810993) (by decide +kernel) (by decide +kernel)

private theorem l235 : MassCovered ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1889 0.936 1 16 13 810993 (by decide +kernel) (by decide +kernel) l235P13
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s158 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 475.5 s157 l235

theorem CoupledTwentyC156 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := s158




private abbrev l236R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.3125⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l236P16 : massPrefix l236R 0.993 2.84 64 16 ≤ 231036 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=231036) (by decide +kernel) (by decide +kernel)

private theorem l236P32 : massPrefix l236R 0.993 2.84 64 32 ≤ 428583 :=
  mass_block_step (off:=16) (len:=16) (v:=231036) (w:=197547) l236P16 (by decide +kernel)

private theorem l236P48 : massPrefix l236R 0.993 2.84 64 48 ≤ 692079 :=
  mass_block_step (off:=32) (len:=16) (v:=428583) (w:=263496) l236P32 (by decide +kernel)

private theorem l236P53 : massPrefix l236R 0.993 2.84 64 53 ≤ 799193 :=
  mass_block_step (off:=48) (len:=5) (v:=692079) (w:=107114) l236P48 (by decide +kernel)

private theorem l236 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2007 0.935 1 64 53 799193 (by decide +kernel) (by decide +kernel) l236P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l237R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.3125,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l237P16 : massPrefix l237R 0.993 2.84 32 16 ≤ 413179 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=413179) (by decide +kernel) (by decide +kernel)

private theorem l237P26 : massPrefix l237R 0.993 2.84 32 26 ≤ 808155 :=
  mass_block_step (off:=16) (len:=10) (v:=413179) (w:=394976) l237P16 (by decide +kernel)

private theorem l237 : MassCovered ⟨⟨0.3125,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1917 0.925 1 32 26 808155 (by decide +kernel) (by decide +kernel) l237P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s159 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.3125 l236 l237

private abbrev l238R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l238P13 : massPrefix l238R 0.995 3.07 16 13 ≤ 751339 :=
  mass_block_step (off:=0) (len:=13) (v:=0) (w:=751339) (by decide +kernel) (by decide +kernel)

private theorem l238 : MassCovered ⟨⟨0.29,0.335⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2486 0.925 1 16 13 751339 (by decide +kernel) (by decide +kernel) l238P13
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s160 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 475.5 s159 l238

theorem CoupledTwentyC157 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ := s160


end Borcea.InnerRadial
