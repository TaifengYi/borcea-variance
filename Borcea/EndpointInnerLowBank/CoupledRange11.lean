import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l124R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ 0.983).row

private theorem l124P16 : massPrefix l124R 0.983 4.37 32 16 ≤ 698419 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=698419) (by decide +kernel) (by decide +kernel)

private theorem l124P22 : massPrefix l124R 0.983 4.37 32 22 ≤ 901489 :=
  mass_block_step (off:=16) (len:=6) (v:=698419) (w:=203070) l124P16 (by decide +kernel)

private theorem l124 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.983 4.37 0.0984 0.978 4 32 22 901489 (by decide +kernel) (by decide +kernel) l124P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l125R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l125P16 : massPrefix l125R 0.991 3.73 32 16 ≤ 695983 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=695983) (by decide +kernel) (by decide +kernel)

private theorem l125P22 : massPrefix l125R 0.991 3.73 32 22 ≤ 896032 :=
  mass_block_step (off:=16) (len:=6) (v:=695983) (w:=200049) l125P16 (by decide +kernel)

private theorem l125 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.1039 0.978 2 32 22 896032 (by decide +kernel) (by decide +kernel) l125P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s83 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,563⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 l124 l125

private abbrev l126R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨563,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ 0.985).row

private theorem l126P16 : massPrefix l126R 0.985 3.82 32 16 ≤ 669434 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=669434) (by decide +kernel) (by decide +kernel)

private theorem l126P24 : massPrefix l126R 0.985 3.82 32 24 ≤ 874231 :=
  mass_block_step (off:=16) (len:=8) (v:=669434) (w:=204797) l126P16 (by decide +kernel)

private theorem l126 : MassCovered ⟨⟨0.2,0.2225⟩,⟨563,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.985 3.82 0.1257 0.978 4 32 24 874231 (by decide +kernel) (by decide +kernel) l126P24
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s84 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .degree 563 s83 l126

private abbrev l127R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l127P16 : massPrefix l127R 0.995 3.07 256 16 ≤ 45747 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=45747) (by decide +kernel) (by decide +kernel)

private theorem l127P32 : massPrefix l127R 0.995 3.07 256 32 ≤ 134066 :=
  mass_block_step (off:=16) (len:=16) (v:=45747) (w:=88319) l127P16 (by decide +kernel)

private theorem l127P48 : massPrefix l127R 0.995 3.07 256 48 ≤ 228349 :=
  mass_block_step (off:=32) (len:=16) (v:=134066) (w:=94283) l127P32 (by decide +kernel)

private theorem l127P64 : massPrefix l127R 0.995 3.07 256 64 ≤ 323603 :=
  mass_block_step (off:=48) (len:=16) (v:=228349) (w:=95254) l127P48 (by decide +kernel)

private theorem l127P80 : massPrefix l127R 0.995 3.07 256 80 ≤ 416923 :=
  mass_block_step (off:=64) (len:=16) (v:=323603) (w:=93320) l127P64 (by decide +kernel)

private theorem l127P96 : massPrefix l127R 0.995 3.07 256 96 ≤ 504259 :=
  mass_block_step (off:=80) (len:=16) (v:=416923) (w:=87336) l127P80 (by decide +kernel)

private theorem l127P112 : massPrefix l127R 0.995 3.07 256 112 ≤ 583460 :=
  mass_block_step (off:=96) (len:=16) (v:=504259) (w:=79201) l127P96 (by decide +kernel)

private theorem l127P128 : massPrefix l127R 0.995 3.07 256 128 ≤ 653649 :=
  mass_block_step (off:=112) (len:=16) (v:=583460) (w:=70189) l127P112 (by decide +kernel)

private theorem l127P144 : massPrefix l127R 0.995 3.07 256 144 ≤ 718656 :=
  mass_block_step (off:=128) (len:=16) (v:=653649) (w:=65007) l127P128 (by decide +kernel)

private theorem l127P160 : massPrefix l127R 0.995 3.07 256 160 ≤ 782472 :=
  mass_block_step (off:=144) (len:=16) (v:=718656) (w:=63816) l127P144 (by decide +kernel)

private theorem l127P176 : massPrefix l127R 0.995 3.07 256 176 ≤ 845973 :=
  mass_block_step (off:=160) (len:=16) (v:=782472) (w:=63501) l127P160 (by decide +kernel)

private theorem l127P189 : massPrefix l127R 0.995 3.07 256 189 ≤ 897981 :=
  mass_block_step (off:=176) (len:=13) (v:=845973) (w:=52008) l127P176 (by decide +kernel)

private theorem l127 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1019 0.978 1 256 189 897981 (by decide +kernel) (by decide +kernel) l127P189
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s85 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 s84 l127

theorem CoupledTwentyC088 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ := s85




private abbrev l128R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ 0.983).row

private theorem l128P16 : massPrefix l128R 0.983 3.73 64 16 ≤ 347847 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=347847) (by decide +kernel) (by decide +kernel)

private theorem l128P32 : massPrefix l128R 0.983 3.73 64 32 ≤ 643137 :=
  mass_block_step (off:=16) (len:=16) (v:=347847) (w:=295290) l128P16 (by decide +kernel)

private theorem l128P48 : massPrefix l128R 0.983 3.73 64 48 ≤ 837048 :=
  mass_block_step (off:=32) (len:=16) (v:=643137) (w:=193911) l128P32 (by decide +kernel)

private theorem l128P52 : massPrefix l128R 0.983 3.73 64 52 ≤ 889103 :=
  mass_block_step (off:=48) (len:=4) (v:=837048) (w:=52055) l128P48 (by decide +kernel)

private theorem l128 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.983 3.73 0.1108 0.973 4 64 52 889103 (by decide +kernel) (by decide +kernel) l128P52
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l129R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l129P16 : massPrefix l129R 0.995 3.07 32 16 ≤ 674021 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=674021) (by decide +kernel) (by decide +kernel)

private theorem l129P24 : massPrefix l129R 0.995 3.07 32 24 ≤ 865788 :=
  mass_block_step (off:=16) (len:=8) (v:=674021) (w:=191767) l129P16 (by decide +kernel)

private theorem l129 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1341 0.973 1 32 24 865788 (by decide +kernel) (by decide +kernel) l129P24
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s86 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .det 0.515 l128 l129

theorem CoupledTwentyC089 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨0.258333,0.35⟩,⟨0.03,1⟩⟩ := s86




private abbrev l130R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.03,0.090625⟩⟩ 0.973).row

private theorem l130P16 : massPrefix l130R 0.973 5.23 64 16 ≤ 389982 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=389982) (by decide +kernel) (by decide +kernel)

private theorem l130P32 : massPrefix l130R 0.973 5.23 64 32 ≤ 810686 :=
  mass_block_step (off:=16) (len:=16) (v:=389982) (w:=420704) l130P16 (by decide +kernel)

private theorem l130P39 : massPrefix l130R 0.973 5.23 64 39 ≤ 933431 :=
  mass_block_step (off:=32) (len:=7) (v:=810686) (w:=122745) l130P32 (by decide +kernel)

private theorem l130 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.03,0.090625⟩⟩ :=
  MassCovered.row _ 0.973 5.23 0.0665 0.976 4 64 39 933431 (by decide +kernel) (by decide +kernel) l130P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l131R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.090625,0.15125⟩⟩ 0.979).row

private theorem l131P16 : massPrefix l131R 0.979 4.72 128 16 ≤ 137711 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=137711) (by decide +kernel) (by decide +kernel)

private theorem l131P32 : massPrefix l131R 0.979 4.72 128 32 ≤ 382222 :=
  mass_block_step (off:=16) (len:=16) (v:=137711) (w:=244511) l131P16 (by decide +kernel)

private theorem l131P48 : massPrefix l131R 0.979 4.72 128 48 ≤ 611909 :=
  mass_block_step (off:=32) (len:=16) (v:=382222) (w:=229687) l131P32 (by decide +kernel)

private theorem l131P64 : massPrefix l131R 0.979 4.72 128 64 ≤ 793409 :=
  mass_block_step (off:=48) (len:=16) (v:=611909) (w:=181500) l131P48 (by decide +kernel)

private theorem l131P75 : massPrefix l131R 0.979 4.72 128 75 ≤ 889407 :=
  mass_block_step (off:=64) (len:=11) (v:=793409) (w:=95998) l131P64 (by decide +kernel)

private theorem l131 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.090625,0.15125⟩⟩ :=
  MassCovered.row _ 0.979 4.72 0.1105 0.976 3 128 75 889407 (by decide +kernel) (by decide +kernel) l131P75
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s87 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.split _ .det 0.090625 l130 l131

private abbrev l132R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ 0.976).row

private theorem l132P16 : massPrefix l132R 0.976 4.79 256 16 ≤ 44998 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=44998) (by decide +kernel) (by decide +kernel)

private theorem l132P32 : massPrefix l132R 0.976 4.79 256 32 ≤ 147564 :=
  mass_block_step (off:=16) (len:=16) (v:=44998) (w:=102566) l132P16 (by decide +kernel)

private theorem l132P48 : massPrefix l132R 0.976 4.79 256 48 ≤ 271036 :=
  mass_block_step (off:=32) (len:=16) (v:=147564) (w:=123472) l132P32 (by decide +kernel)

private theorem l132P64 : massPrefix l132R 0.976 4.79 256 64 ≤ 393759 :=
  mass_block_step (off:=48) (len:=16) (v:=271036) (w:=122723) l132P48 (by decide +kernel)

private theorem l132P80 : massPrefix l132R 0.976 4.79 256 80 ≤ 510523 :=
  mass_block_step (off:=64) (len:=16) (v:=393759) (w:=116764) l132P64 (by decide +kernel)

private theorem l132P96 : massPrefix l132R 0.976 4.79 256 96 ≤ 615744 :=
  mass_block_step (off:=80) (len:=16) (v:=510523) (w:=105221) l132P80 (by decide +kernel)

private theorem l132P112 : massPrefix l132R 0.976 4.79 256 112 ≤ 705118 :=
  mass_block_step (off:=96) (len:=16) (v:=615744) (w:=89374) l132P96 (by decide +kernel)

private theorem l132P128 : massPrefix l132R 0.976 4.79 256 128 ≤ 777280 :=
  mass_block_step (off:=112) (len:=16) (v:=705118) (w:=72162) l132P112 (by decide +kernel)

private theorem l132P144 : massPrefix l132R 0.976 4.79 256 144 ≤ 836915 :=
  mass_block_step (off:=128) (len:=16) (v:=777280) (w:=59635) l132P128 (by decide +kernel)

private theorem l132P160 : massPrefix l132R 0.976 4.79 256 160 ≤ 887817 :=
  mass_block_step (off:=144) (len:=16) (v:=836915) (w:=50902) l132P144 (by decide +kernel)

private theorem l132P176 : massPrefix l132R 0.976 4.79 256 176 ≤ 930722 :=
  mass_block_step (off:=160) (len:=16) (v:=887817) (w:=42905) l132P160 (by decide +kernel)

private theorem l132P177 : massPrefix l132R 0.976 4.79 256 177 ≤ 933158 :=
  mass_block_step (off:=176) (len:=1) (v:=930722) (w:=2436) l132P176 (by decide +kernel)

private theorem l132 : MassCovered ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.976 4.79 0.0668 0.976 4 256 177 933158 (by decide +kernel) (by decide +kernel) l132P177
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s88 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.split _ .degree 344 s87 l132

private abbrev l133R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l133P16 : massPrefix l133R 0.986 4.14 256 16 ≤ 40717 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=40717) (by decide +kernel) (by decide +kernel)

private theorem l133P32 : massPrefix l133R 0.986 4.14 256 32 ≤ 136444 :=
  mass_block_step (off:=16) (len:=16) (v:=40717) (w:=95727) l133P16 (by decide +kernel)

private theorem l133P48 : massPrefix l133R 0.986 4.14 256 48 ≤ 255994 :=
  mass_block_step (off:=32) (len:=16) (v:=136444) (w:=119550) l133P32 (by decide +kernel)

private theorem l133P64 : massPrefix l133R 0.986 4.14 256 64 ≤ 378327 :=
  mass_block_step (off:=48) (len:=16) (v:=255994) (w:=122333) l133P48 (by decide +kernel)

private theorem l133P80 : massPrefix l133R 0.986 4.14 256 80 ≤ 495850 :=
  mass_block_step (off:=64) (len:=16) (v:=378327) (w:=117523) l133P64 (by decide +kernel)

private theorem l133P96 : massPrefix l133R 0.986 4.14 256 96 ≤ 605434 :=
  mass_block_step (off:=80) (len:=16) (v:=495850) (w:=109584) l133P80 (by decide +kernel)

private theorem l133P112 : massPrefix l133R 0.986 4.14 256 112 ≤ 702231 :=
  mass_block_step (off:=96) (len:=16) (v:=605434) (w:=96797) l133P96 (by decide +kernel)

private theorem l133P128 : massPrefix l133R 0.986 4.14 256 128 ≤ 783771 :=
  mass_block_step (off:=112) (len:=16) (v:=702231) (w:=81540) l133P112 (by decide +kernel)

private theorem l133P144 : massPrefix l133R 0.986 4.14 256 144 ≤ 853751 :=
  mass_block_step (off:=128) (len:=16) (v:=783771) (w:=69980) l133P128 (by decide +kernel)

private theorem l133P160 : massPrefix l133R 0.986 4.14 256 160 ≤ 915425 :=
  mass_block_step (off:=144) (len:=16) (v:=853751) (w:=61674) l133P144 (by decide +kernel)

private theorem l133P165 : massPrefix l133R 0.986 4.14 256 165 ≤ 933041 :=
  mass_block_step (off:=160) (len:=5) (v:=915425) (w:=17616) l133P160 (by decide +kernel)

private theorem l133 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.0669 0.976 2 256 165 933041 (by decide +kernel) (by decide +kernel) l133P165
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l134R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.988).row

private theorem l134P16 : massPrefix l134R 0.988 4.21 64 16 ≤ 406181 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=406181) (by decide +kernel) (by decide +kernel)

private theorem l134P32 : massPrefix l134R 0.988 4.21 64 32 ≤ 798359 :=
  mass_block_step (off:=16) (len:=16) (v:=406181) (w:=392178) l134P16 (by decide +kernel)

private theorem l134P43 : massPrefix l134R 0.988 4.21 64 43 ≤ 941967 :=
  mass_block_step (off:=32) (len:=11) (v:=798359) (w:=143608) l134P32 (by decide +kernel)

private theorem l134 : MassCovered ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.988 4.21 0.0579 0.976 2 64 43 941967 (by decide +kernel) (by decide +kernel) l134P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s89 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.split _ .degree 344 l133 l134

private theorem s90 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 s88 s89

theorem CoupledTwentyC096 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ := s90


end Borcea.InnerRadial
