import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l171R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨(1/6),0.2125⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l171P16 : massPrefix l171R 0.973 3.5 128 16 ≤ 179075 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=179075) (by decide +kernel) (by decide +kernel)

private theorem l171P32 : massPrefix l171R 0.973 3.5 128 32 ≤ 435707 :=
  mass_block_step (off:=16) (len:=16) (v:=179075) (w:=256632) l171P16 (by decide +kernel)

private theorem l171P48 : massPrefix l171R 0.973 3.5 128 48 ≤ 649628 :=
  mass_block_step (off:=32) (len:=16) (v:=435707) (w:=213921) l171P32 (by decide +kernel)

private theorem l171P64 : massPrefix l171R 0.973 3.5 128 64 ≤ 787930 :=
  mass_block_step (off:=48) (len:=16) (v:=649628) (w:=138302) l171P48 (by decide +kernel)

private theorem l171P80 : massPrefix l171R 0.973 3.5 128 80 ≤ 866249 :=
  mass_block_step (off:=64) (len:=16) (v:=787930) (w:=78319) l171P64 (by decide +kernel)

private theorem l171P96 : massPrefix l171R 0.973 3.5 128 96 ≤ 908085 :=
  mass_block_step (off:=80) (len:=16) (v:=866249) (w:=41836) l171P80 (by decide +kernel)

private theorem l171P112 : massPrefix l171R 0.973 3.5 128 112 ≤ 932642 :=
  mass_block_step (off:=96) (len:=16) (v:=908085) (w:=24557) l171P96 (by decide +kernel)

private theorem l171P116 : massPrefix l171R 0.973 3.5 128 116 ≤ 937851 :=
  mass_block_step (off:=112) (len:=4) (v:=932642) (w:=5209) l171P112 (by decide +kernel)

private theorem l171 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨(1/6),0.2125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.0621 0.971 4 128 116 937851 (by decide +kernel) (by decide +kernel) l171P116
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l172R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨0.2125,0.258333⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l172P16 : massPrefix l172R 0.973 3.5 64 16 ≤ 393936 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=393936) (by decide +kernel) (by decide +kernel)

private theorem l172P32 : massPrefix l172R 0.973 3.5 64 32 ≤ 721243 :=
  mass_block_step (off:=16) (len:=16) (v:=393936) (w:=327307) l172P16 (by decide +kernel)

private theorem l172P48 : massPrefix l172R 0.973 3.5 64 48 ≤ 866147 :=
  mass_block_step (off:=32) (len:=16) (v:=721243) (w:=144904) l172P32 (by decide +kernel)

private theorem l172P55 : massPrefix l172R 0.973 3.5 64 55 ≤ 905759 :=
  mass_block_step (off:=48) (len:=7) (v:=866147) (w:=39612) l172P48 (by decide +kernel)

private theorem l172 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨0.2125,0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.0941 0.966 4 64 55 905759 (by decide +kernel) (by decide +kernel) l172P55
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s115 : MassCovered ⟨⟨0.29,0.3125⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l171 l172

private abbrev l173R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.3125,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ 0.973).row

private theorem l173P16 : massPrefix l173R 0.973 3.5 64 16 ≤ 462896 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=462896) (by decide +kernel) (by decide +kernel)

private theorem l173P32 : massPrefix l173R 0.973 3.5 64 32 ≤ 786415 :=
  mass_block_step (off:=16) (len:=16) (v:=462896) (w:=323519) l173P16 (by decide +kernel)

private theorem l173P48 : massPrefix l173R 0.973 3.5 64 48 ≤ 892931 :=
  mass_block_step (off:=32) (len:=16) (v:=786415) (w:=106516) l173P32 (by decide +kernel)

private theorem l173P57 : massPrefix l173R 0.973 3.5 64 57 ≤ 928770 :=
  mass_block_step (off:=48) (len:=9) (v:=892931) (w:=35839) l173P48 (by decide +kernel)

private theorem l173 : MassCovered ⟨⟨0.3125,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.973 3.5 0.0711 0.96 4 64 57 928770 (by decide +kernel) (by decide +kernel) l173P57
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s116 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.3125 s115 l173

private abbrev l174R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l174P16 : massPrefix l174R 0.993 2.84 128 16 ≤ 191888 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=191888) (by decide +kernel) (by decide +kernel)

private theorem l174P32 : massPrefix l174R 0.993 2.84 128 32 ≤ 450062 :=
  mass_block_step (off:=16) (len:=16) (v:=191888) (w:=258174) l174P16 (by decide +kernel)

private theorem l174P48 : massPrefix l174R 0.993 2.84 128 48 ≤ 664060 :=
  mass_block_step (off:=32) (len:=16) (v:=450062) (w:=213998) l174P32 (by decide +kernel)

private theorem l174P64 : massPrefix l174R 0.993 2.84 128 64 ≤ 801441 :=
  mass_block_step (off:=48) (len:=16) (v:=664060) (w:=137381) l174P48 (by decide +kernel)

private theorem l174P80 : massPrefix l174R 0.993 2.84 128 80 ≤ 886057 :=
  mass_block_step (off:=64) (len:=16) (v:=801441) (w:=84616) l174P64 (by decide +kernel)

private theorem l174P96 : massPrefix l174R 0.993 2.84 128 96 ≤ 942167 :=
  mass_block_step (off:=80) (len:=16) (v:=886057) (w:=56110) l174P80 (by decide +kernel)

private theorem l174P101 : massPrefix l174R 0.993 2.84 128 101 ≤ 956150 :=
  mass_block_step (off:=96) (len:=5) (v:=942167) (w:=13983) l174P96 (by decide +kernel)

private theorem l174 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.0438 0.96 1 128 101 956150 (by decide +kernel) (by decide +kernel) l174P101
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s117 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 s116 l174

private abbrev l175R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.979).row

private theorem l175P16 : massPrefix l175R 0.979 2.97 32 16 ≤ 815257 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=815257) (by decide +kernel) (by decide +kernel)

private theorem l175P30 : massPrefix l175R 0.979 2.97 32 30 ≤ 929126 :=
  mass_block_step (off:=16) (len:=14) (v:=815257) (w:=113869) l175P16 (by decide +kernel)

private theorem l175 : MassCovered ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.979 2.97 0.0708 0.96 4 32 30 929126 (by decide +kernel) (by decide +kernel) l175P30
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s118 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 388 s117 l175

theorem CoupledTwentyC118 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ := s118




private abbrev l176R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ 0.973).row

private theorem l176P16 : massPrefix l176R 0.973 4.14 256 16 ≤ 55686 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=55686) (by decide +kernel) (by decide +kernel)

private theorem l176P32 : massPrefix l176R 0.973 4.14 256 32 ≤ 149675 :=
  mass_block_step (off:=16) (len:=16) (v:=55686) (w:=93989) l176P16 (by decide +kernel)

private theorem l176P48 : massPrefix l176R 0.973 4.14 256 48 ≤ 246493 :=
  mass_block_step (off:=32) (len:=16) (v:=149675) (w:=96818) l176P32 (by decide +kernel)

private theorem l176P64 : massPrefix l176R 0.973 4.14 256 64 ≤ 342411 :=
  mass_block_step (off:=48) (len:=16) (v:=246493) (w:=95918) l176P48 (by decide +kernel)

private theorem l176P80 : massPrefix l176R 0.973 4.14 256 80 ≤ 431380 :=
  mass_block_step (off:=64) (len:=16) (v:=342411) (w:=88969) l176P64 (by decide +kernel)

private theorem l176P96 : massPrefix l176R 0.973 4.14 256 96 ≤ 510495 :=
  mass_block_step (off:=80) (len:=16) (v:=431380) (w:=79115) l176P80 (by decide +kernel)

private theorem l176P112 : massPrefix l176R 0.973 4.14 256 112 ≤ 578983 :=
  mass_block_step (off:=96) (len:=16) (v:=510495) (w:=68488) l176P96 (by decide +kernel)

private theorem l176P128 : massPrefix l176R 0.973 4.14 256 128 ≤ 637255 :=
  mass_block_step (off:=112) (len:=16) (v:=578983) (w:=58272) l176P112 (by decide +kernel)

private theorem l176P144 : massPrefix l176R 0.973 4.14 256 144 ≤ 691068 :=
  mass_block_step (off:=128) (len:=16) (v:=637255) (w:=53813) l176P128 (by decide +kernel)

private theorem l176P160 : massPrefix l176R 0.973 4.14 256 160 ≤ 744503 :=
  mass_block_step (off:=144) (len:=16) (v:=691068) (w:=53435) l176P144 (by decide +kernel)

private theorem l176P176 : massPrefix l176R 0.973 4.14 256 176 ≤ 799026 :=
  mass_block_step (off:=160) (len:=16) (v:=744503) (w:=54523) l176P160 (by decide +kernel)

private theorem l176P192 : massPrefix l176R 0.973 4.14 256 192 ≤ 856326 :=
  mass_block_step (off:=176) (len:=16) (v:=799026) (w:=57300) l176P176 (by decide +kernel)

private theorem l176P201 : massPrefix l176R 0.973 4.14 256 201 ≤ 892632 :=
  mass_block_step (off:=192) (len:=9) (v:=856326) (w:=36306) l176P192 (by decide +kernel)

private theorem l176 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.973 4.14 0.1073 0.948 4 256 201 892632 (by decide +kernel) (by decide +kernel) l176P201
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l177R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l177P16 : massPrefix l177R 0.986 3.5 32 16 ≤ 695839 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=695839) (by decide +kernel) (by decide +kernel)

private theorem l177P24 : massPrefix l177R 0.986 3.5 32 24 ≤ 914908 :=
  mass_block_step (off:=16) (len:=8) (v:=695839) (w:=219069) l177P16 (by decide +kernel)

private theorem l177 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.085 0.948 2 32 24 914908 (by decide +kernel) (by decide +kernel) l177P24
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s119 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l176 l177

private abbrev l178R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ 0.979).row

private theorem l178P16 : massPrefix l178R 0.979 3.63 32 16 ≤ 617911 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=617911) (by decide +kernel) (by decide +kernel)

private theorem l178P27 : massPrefix l178R 0.979 3.63 32 27 ≤ 807432 :=
  mass_block_step (off:=16) (len:=11) (v:=617911) (w:=189521) l178P16 (by decide +kernel)

private theorem l178 : MassCovered ⟨⟨0.29,0.335⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.979 3.63 0.1925 0.948 4 32 27 807432 (by decide +kernel) (by decide +kernel) l178P27
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.019 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s120 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .degree 388 s119 l178

private abbrev l179R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l179P16 : massPrefix l179R 0.993 2.84 128 16 ≤ 160833 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=160833) (by decide +kernel) (by decide +kernel)

private theorem l179P32 : massPrefix l179R 0.993 2.84 128 32 ≤ 354743 :=
  mass_block_step (off:=16) (len:=16) (v:=160833) (w:=193910) l179P16 (by decide +kernel)

private theorem l179P48 : massPrefix l179R 0.993 2.84 128 48 ≤ 521013 :=
  mass_block_step (off:=32) (len:=16) (v:=354743) (w:=166270) l179P32 (by decide +kernel)

private theorem l179P64 : massPrefix l179R 0.993 2.84 128 64 ≤ 644173 :=
  mass_block_step (off:=48) (len:=16) (v:=521013) (w:=123160) l179P48 (by decide +kernel)

private theorem l179P80 : massPrefix l179R 0.993 2.84 128 80 ≤ 746273 :=
  mass_block_step (off:=64) (len:=16) (v:=644173) (w:=102100) l179P64 (by decide +kernel)

private theorem l179P96 : massPrefix l179R 0.993 2.84 128 96 ≤ 851425 :=
  mass_block_step (off:=80) (len:=16) (v:=746273) (w:=105152) l179P80 (by decide +kernel)

private theorem l179P102 : massPrefix l179R 0.993 2.84 128 102 ≤ 898216 :=
  mass_block_step (off:=96) (len:=6) (v:=851425) (w:=46791) l179P96 (by decide +kernel)

private theorem l179 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1017 0.948 1 128 102 898216 (by decide +kernel) (by decide +kernel) l179P102
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s121 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 s120 l179

theorem CoupledTwentyC119 : MassCovered ⟨⟨0.29,0.335⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ := s121




private abbrev l180R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l180P16 : massPrefix l180R 0.973 2.84 64 16 ≤ 503324 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=503324) (by decide +kernel) (by decide +kernel)

private theorem l180P32 : massPrefix l180R 0.973 2.84 64 32 ≤ 794433 :=
  mass_block_step (off:=16) (len:=16) (v:=503324) (w:=291109) l180P16 (by decide +kernel)

private theorem l180P48 : massPrefix l180R 0.973 2.84 64 48 ≤ 878250 :=
  mass_block_step (off:=32) (len:=16) (v:=794433) (w:=83817) l180P32 (by decide +kernel)

private theorem l180P60 : massPrefix l180R 0.973 2.84 64 60 ≤ 924134 :=
  mass_block_step (off:=48) (len:=12) (v:=878250) (w:=45884) l180P48 (by decide +kernel)

private theorem l180 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.973 2.84 0.0758 0.947 4 64 60 924134 (by decide +kernel) (by decide +kernel) l180P60
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l181R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.973).row

private theorem l181P16 : massPrefix l181R 0.973 2.84 256 16 ≤ 63902 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=63902) (by decide +kernel) (by decide +kernel)

private theorem l181P32 : massPrefix l181R 0.973 2.84 256 32 ≤ 159572 :=
  mass_block_step (off:=16) (len:=16) (v:=63902) (w:=95670) l181P16 (by decide +kernel)

private theorem l181P48 : massPrefix l181R 0.973 2.84 256 48 ≤ 255097 :=
  mass_block_step (off:=32) (len:=16) (v:=159572) (w:=95525) l181P32 (by decide +kernel)

private theorem l181P64 : massPrefix l181R 0.973 2.84 256 64 ≤ 341248 :=
  mass_block_step (off:=48) (len:=16) (v:=255097) (w:=86151) l181P48 (by decide +kernel)

private theorem l181P80 : massPrefix l181R 0.973 2.84 256 80 ≤ 413756 :=
  mass_block_step (off:=64) (len:=16) (v:=341248) (w:=72508) l181P64 (by decide +kernel)

private theorem l181P96 : massPrefix l181R 0.973 2.84 256 96 ≤ 472599 :=
  mass_block_step (off:=80) (len:=16) (v:=413756) (w:=58843) l181P80 (by decide +kernel)

private theorem l181P112 : massPrefix l181R 0.973 2.84 256 112 ≤ 519336 :=
  mass_block_step (off:=96) (len:=16) (v:=472599) (w:=46737) l181P96 (by decide +kernel)

private theorem l181P128 : massPrefix l181R 0.973 2.84 256 128 ≤ 556104 :=
  mass_block_step (off:=112) (len:=16) (v:=519336) (w:=36768) l181P112 (by decide +kernel)

private theorem l181P144 : massPrefix l181R 0.973 2.84 256 144 ≤ 588994 :=
  mass_block_step (off:=128) (len:=16) (v:=556104) (w:=32890) l181P128 (by decide +kernel)

private theorem l181P160 : massPrefix l181R 0.973 2.84 256 160 ≤ 621469 :=
  mass_block_step (off:=144) (len:=16) (v:=588994) (w:=32475) l181P144 (by decide +kernel)

private theorem l181P176 : massPrefix l181R 0.973 2.84 256 176 ≤ 655067 :=
  mass_block_step (off:=160) (len:=16) (v:=621469) (w:=33598) l181P160 (by decide +kernel)

private theorem l181P192 : massPrefix l181R 0.973 2.84 256 192 ≤ 691682 :=
  mass_block_step (off:=176) (len:=16) (v:=655067) (w:=36615) l181P176 (by decide +kernel)

private theorem l181P208 : massPrefix l181R 0.973 2.84 256 208 ≤ 741671 :=
  mass_block_step (off:=192) (len:=16) (v:=691682) (w:=49989) l181P192 (by decide +kernel)

private theorem l181P220 : massPrefix l181R 0.973 2.84 256 220 ≤ 803690 :=
  mass_block_step (off:=208) (len:=12) (v:=741671) (w:=62019) l181P208 (by decide +kernel)

private theorem l181 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.973 2.84 0.1962 0.932 4 256 220 803690 (by decide +kernel) (by decide +kernel) l181P220
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l182R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.335,0.38⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ 0.979).row

private theorem l182P14 : massPrefix l182R 0.979 2.97 16 14 ≤ 804823 :=
  mass_block_step (off:=0) (len:=14) (v:=0) (w:=804823) (by decide +kernel) (by decide +kernel)

private theorem l182 : MassCovered ⟨⟨0.335,0.38⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.979 2.97 0.1951 0.932 4 16 14 804823 (by decide +kernel) (by decide +kernel) l182P14
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.015 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s122 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 388 l181 l182

private theorem s123 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l180 s122

theorem CoupledTwentyC120 : MassCovered ⟨⟨0.335,0.38⟩,⟨300,475.5⟩,⟨(1/6),0.35⟩,⟨0.03,1⟩⟩ := s123


end Borcea.InnerRadial
