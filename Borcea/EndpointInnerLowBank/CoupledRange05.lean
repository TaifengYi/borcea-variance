import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l57R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l57P16 : massPrefix l57R 0.986 3.5 256 16 ≤ 32294 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=32294) (by decide +kernel) (by decide +kernel)

private theorem l57P32 : massPrefix l57R 0.986 3.5 256 32 ≤ 112608 :=
  mass_block_step (off:=16) (len:=16) (v:=32294) (w:=80314) l57P16 (by decide +kernel)

private theorem l57P48 : massPrefix l57R 0.986 3.5 256 48 ≤ 219741 :=
  mass_block_step (off:=32) (len:=16) (v:=112608) (w:=107133) l57P32 (by decide +kernel)

private theorem l57P64 : massPrefix l57R 0.986 3.5 256 64 ≤ 337175 :=
  mass_block_step (off:=48) (len:=16) (v:=219741) (w:=117434) l57P48 (by decide +kernel)

private theorem l57P80 : massPrefix l57R 0.986 3.5 256 80 ≤ 453258 :=
  mass_block_step (off:=64) (len:=16) (v:=337175) (w:=116083) l57P64 (by decide +kernel)

private theorem l57P96 : massPrefix l57R 0.986 3.5 256 96 ≤ 564221 :=
  mass_block_step (off:=80) (len:=16) (v:=453258) (w:=110963) l57P80 (by decide +kernel)

private theorem l57P112 : massPrefix l57R 0.986 3.5 256 112 ≤ 666924 :=
  mass_block_step (off:=96) (len:=16) (v:=564221) (w:=102703) l57P96 (by decide +kernel)

private theorem l57P128 : massPrefix l57R 0.986 3.5 256 128 ≤ 757920 :=
  mass_block_step (off:=112) (len:=16) (v:=666924) (w:=90996) l57P112 (by decide +kernel)

private theorem l57P144 : massPrefix l57R 0.986 3.5 256 144 ≤ 839331 :=
  mass_block_step (off:=128) (len:=16) (v:=757920) (w:=81411) l57P128 (by decide +kernel)

private theorem l57P151 : massPrefix l57R 0.986 3.5 256 151 ≤ 872751 :=
  mass_block_step (off:=144) (len:=7) (v:=839331) (w:=33420) l57P144 (by decide +kernel)

private theorem l57 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1272 0.982 2 256 151 872751 (by decide +kernel) (by decide +kernel) l57P151
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l58R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l58P16 : massPrefix l58R 0.986 3.5 256 16 ≤ 35052 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=35052) (by decide +kernel) (by decide +kernel)

private theorem l58P32 : massPrefix l58R 0.986 3.5 256 32 ≤ 120667 :=
  mass_block_step (off:=16) (len:=16) (v:=35052) (w:=85615) l58P16 (by decide +kernel)

private theorem l58P48 : massPrefix l58R 0.986 3.5 256 48 ≤ 232486 :=
  mass_block_step (off:=32) (len:=16) (v:=120667) (w:=111819) l58P32 (by decide +kernel)

private theorem l58P64 : massPrefix l58R 0.986 3.5 256 64 ≤ 352275 :=
  mass_block_step (off:=48) (len:=16) (v:=232486) (w:=119789) l58P48 (by decide +kernel)

private theorem l58P80 : massPrefix l58R 0.986 3.5 256 80 ≤ 468885 :=
  mass_block_step (off:=64) (len:=16) (v:=352275) (w:=116610) l58P64 (by decide +kernel)

private theorem l58P96 : massPrefix l58R 0.986 3.5 256 96 ≤ 579304 :=
  mass_block_step (off:=80) (len:=16) (v:=468885) (w:=110419) l58P80 (by decide +kernel)

private theorem l58P112 : massPrefix l58R 0.986 3.5 256 112 ≤ 679103 :=
  mass_block_step (off:=96) (len:=16) (v:=579304) (w:=99799) l58P96 (by decide +kernel)

private theorem l58P128 : massPrefix l58R 0.986 3.5 256 128 ≤ 765266 :=
  mass_block_step (off:=112) (len:=16) (v:=679103) (w:=86163) l58P112 (by decide +kernel)

private theorem l58P144 : massPrefix l58R 0.986 3.5 256 144 ≤ 840654 :=
  mass_block_step (off:=128) (len:=16) (v:=765266) (w:=75388) l58P128 (by decide +kernel)

private theorem l58P160 : massPrefix l58R 0.986 3.5 256 160 ≤ 908209 :=
  mass_block_step (off:=144) (len:=16) (v:=840654) (w:=67555) l58P144 (by decide +kernel)

private theorem l58P162 : massPrefix l58R 0.986 3.5 256 162 ≤ 916103 :=
  mass_block_step (off:=160) (len:=2) (v:=908209) (w:=7894) l58P160 (by decide +kernel)

private theorem l58 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.0838 0.98 2 256 162 916103 (by decide +kernel) (by decide +kernel) l58P162
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s36 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.23375 l57 l58

private abbrev l59R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l59P16 : massPrefix l59R 0.988 3.57 64 16 ≤ 364840 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=364840) (by decide +kernel) (by decide +kernel)

private theorem l59P32 : massPrefix l59R 0.988 3.57 64 32 ≤ 781238 :=
  mass_block_step (off:=16) (len:=16) (v:=364840) (w:=416398) l59P16 (by decide +kernel)

private theorem l59P40 : massPrefix l59R 0.988 3.57 64 40 ≤ 919079 :=
  mass_block_step (off:=32) (len:=8) (v:=781238) (w:=137841) l59P32 (by decide +kernel)

private theorem l59 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.0808 0.982 2 64 40 919079 (by decide +kernel) (by decide +kernel) l59P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l60R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l60P16 : massPrefix l60R 0.988 3.57 64 16 ≤ 379954 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=379954) (by decide +kernel) (by decide +kernel)

private theorem l60P32 : massPrefix l60R 0.988 3.57 64 32 ≤ 784136 :=
  mass_block_step (off:=16) (len:=16) (v:=379954) (w:=404182) l60P16 (by decide +kernel)

private theorem l60P41 : massPrefix l60R 0.988 3.57 64 41 ≤ 920451 :=
  mass_block_step (off:=32) (len:=9) (v:=784136) (w:=136315) l60P32 (by decide +kernel)

private theorem l60 : MassCovered ⟨⟨0.23375,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.0795 0.98 2 64 41 920451 (by decide +kernel) (by decide +kernel) l60P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s37 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.23375 l59 l60

private theorem s38 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 344 s36 s37

theorem CoupledTwentyC051 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ := s38




private abbrev l61R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l61P16 : massPrefix l61R 0.986 3.5 256 16 ≤ 32806 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=32806) (by decide +kernel) (by decide +kernel)

private theorem l61P32 : massPrefix l61R 0.986 3.5 256 32 ≤ 107108 :=
  mass_block_step (off:=16) (len:=16) (v:=32806) (w:=74302) l61P16 (by decide +kernel)

private theorem l61P48 : massPrefix l61R 0.986 3.5 256 48 ≤ 198791 :=
  mass_block_step (off:=32) (len:=16) (v:=107108) (w:=91683) l61P32 (by decide +kernel)

private theorem l61P64 : massPrefix l61R 0.986 3.5 256 64 ≤ 294856 :=
  mass_block_step (off:=48) (len:=16) (v:=198791) (w:=96065) l61P48 (by decide +kernel)

private theorem l61P80 : massPrefix l61R 0.986 3.5 256 80 ≤ 392239 :=
  mass_block_step (off:=64) (len:=16) (v:=294856) (w:=97383) l61P64 (by decide +kernel)

private theorem l61P96 : massPrefix l61R 0.986 3.5 256 96 ≤ 489328 :=
  mass_block_step (off:=80) (len:=16) (v:=392239) (w:=97089) l61P80 (by decide +kernel)

private theorem l61P112 : massPrefix l61R 0.986 3.5 256 112 ≤ 583270 :=
  mass_block_step (off:=96) (len:=16) (v:=489328) (w:=93942) l61P96 (by decide +kernel)

private theorem l61P128 : massPrefix l61R 0.986 3.5 256 128 ≤ 672124 :=
  mass_block_step (off:=112) (len:=16) (v:=583270) (w:=88854) l61P112 (by decide +kernel)

private theorem l61P144 : massPrefix l61R 0.986 3.5 256 144 ≤ 758934 :=
  mass_block_step (off:=128) (len:=16) (v:=672124) (w:=86810) l61P128 (by decide +kernel)

private theorem l61P160 : massPrefix l61R 0.986 3.5 256 160 ≤ 847282 :=
  mass_block_step (off:=144) (len:=16) (v:=758934) (w:=88348) l61P144 (by decide +kernel)

private theorem l61P162 : massPrefix l61R 0.986 3.5 256 162 ≤ 858472 :=
  mass_block_step (off:=160) (len:=2) (v:=847282) (w:=11190) l61P160 (by decide +kernel)

private theorem l61 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,344⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.1414 0.973 2 256 162 858472 (by decide +kernel) (by decide +kernel) l61P162
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l62R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l62P16 : massPrefix l62R 0.988 3.57 64 16 ≤ 314290 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=314290) (by decide +kernel) (by decide +kernel)

private theorem l62P32 : massPrefix l62R 0.988 3.57 64 32 ≤ 680671 :=
  mass_block_step (off:=16) (len:=16) (v:=314290) (w:=366381) l62P16 (by decide +kernel)

private theorem l62P41 : massPrefix l62R 0.988 3.57 64 41 ≤ 855933 :=
  mass_block_step (off:=32) (len:=9) (v:=680671) (w:=175262) l62P32 (by decide +kernel)

private theorem l62 : MassCovered ⟨⟨0.2225,0.245⟩,⟨344,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.144 0.973 2 64 41 855933 (by decide +kernel) (by decide +kernel) l62P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s39 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 344 l61 l62

theorem CoupledTwentyC052 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ := s39




private abbrev l63R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l63P16 : massPrefix l63R 0.989 3.63 256 16 ≤ 35886 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=35886) (by decide +kernel) (by decide +kernel)

private theorem l63P32 : massPrefix l63R 0.989 3.63 256 32 ≤ 122879 :=
  mass_block_step (off:=16) (len:=16) (v:=35886) (w:=86993) l63P16 (by decide +kernel)

private theorem l63P48 : massPrefix l63R 0.989 3.63 256 48 ≤ 235360 :=
  mass_block_step (off:=32) (len:=16) (v:=122879) (w:=112481) l63P32 (by decide +kernel)

private theorem l63P64 : massPrefix l63R 0.989 3.63 256 64 ≤ 354442 :=
  mass_block_step (off:=48) (len:=16) (v:=235360) (w:=119082) l63P48 (by decide +kernel)

private theorem l63P80 : massPrefix l63R 0.989 3.63 256 80 ≤ 469590 :=
  mass_block_step (off:=64) (len:=16) (v:=354442) (w:=115148) l63P64 (by decide +kernel)

private theorem l63P96 : massPrefix l63R 0.989 3.63 256 96 ≤ 578985 :=
  mass_block_step (off:=80) (len:=16) (v:=469590) (w:=109395) l63P80 (by decide +kernel)

private theorem l63P112 : massPrefix l63R 0.989 3.63 256 112 ≤ 678719 :=
  mass_block_step (off:=96) (len:=16) (v:=578985) (w:=99734) l63P96 (by decide +kernel)

private theorem l63P128 : massPrefix l63R 0.989 3.63 256 128 ≤ 765629 :=
  mass_block_step (off:=112) (len:=16) (v:=678719) (w:=86910) l63P112 (by decide +kernel)

private theorem l63P144 : massPrefix l63R 0.989 3.63 256 144 ≤ 842064 :=
  mass_block_step (off:=128) (len:=16) (v:=765629) (w:=76435) l63P128 (by decide +kernel)

private theorem l63P156 : massPrefix l63R 0.989 3.63 256 156 ≤ 894393 :=
  mass_block_step (off:=144) (len:=12) (v:=842064) (w:=52329) l63P144 (by decide +kernel)

private theorem l63 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.1055 0.985 2 256 156 894393 (by decide +kernel) (by decide +kernel) l63P156
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l64R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l64P16 : massPrefix l64R 0.989 3.63 128 16 ≤ 133277 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=133277) (by decide +kernel) (by decide +kernel)

private theorem l64P32 : massPrefix l64R 0.989 3.63 128 32 ≤ 373000 :=
  mass_block_step (off:=16) (len:=16) (v:=133277) (w:=239723) l64P16 (by decide +kernel)

private theorem l64P48 : massPrefix l64R 0.989 3.63 128 48 ≤ 598471 :=
  mass_block_step (off:=32) (len:=16) (v:=373000) (w:=225471) l64P32 (by decide +kernel)

private theorem l64P64 : massPrefix l64R 0.989 3.63 128 64 ≤ 776672 :=
  mass_block_step (off:=48) (len:=16) (v:=598471) (w:=178201) l64P48 (by decide +kernel)

private theorem l64P80 : massPrefix l64R 0.989 3.63 128 80 ≤ 907662 :=
  mass_block_step (off:=64) (len:=16) (v:=776672) (w:=130990) l64P64 (by decide +kernel)

private theorem l64P81 : massPrefix l64R 0.989 3.63 128 81 ≤ 914748 :=
  mass_block_step (off:=80) (len:=1) (v:=907662) (w:=7086) l64P80 (by decide +kernel)

private theorem l64 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.0852 0.984 2 128 81 914748 (by decide +kernel) (by decide +kernel) l64P81
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s40 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.21125 l63 l64

private abbrev l65R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l65P16 : massPrefix l65R 0.989 3.63 128 16 ≤ 116763 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=116763) (by decide +kernel) (by decide +kernel)

private theorem l65P32 : massPrefix l65R 0.989 3.63 128 32 ≤ 307327 :=
  mass_block_step (off:=16) (len:=16) (v:=116763) (w:=190564) l65P16 (by decide +kernel)

private theorem l65P48 : massPrefix l65R 0.989 3.63 128 48 ≤ 500066 :=
  mass_block_step (off:=32) (len:=16) (v:=307327) (w:=192739) l65P32 (by decide +kernel)

private theorem l65P64 : massPrefix l65R 0.989 3.63 128 64 ≤ 676470 :=
  mass_block_step (off:=48) (len:=16) (v:=500066) (w:=176404) l65P48 (by decide +kernel)

private theorem l65P80 : massPrefix l65R 0.989 3.63 128 80 ≤ 840646 :=
  mass_block_step (off:=64) (len:=16) (v:=676470) (w:=164176) l65P64 (by decide +kernel)

private theorem l65P82 : massPrefix l65R 0.989 3.63 128 82 ≤ 861416 :=
  mass_block_step (off:=80) (len:=2) (v:=840646) (w:=20770) l65P80 (by decide +kernel)

private theorem l65 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.1385 0.978 2 128 82 861416 (by decide +kernel) (by decide +kernel) l65P82
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s41 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 s40 l65

private abbrev l66R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l66P16 : massPrefix l66R 0.989 3.63 256 16 ≤ 46010 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=46010) (by decide +kernel) (by decide +kernel)

private theorem l66P32 : massPrefix l66R 0.989 3.63 256 32 ≤ 149871 :=
  mass_block_step (off:=16) (len:=16) (v:=46010) (w:=103861) l66P16 (by decide +kernel)

private theorem l66P48 : massPrefix l66R 0.989 3.63 256 48 ≤ 273341 :=
  mass_block_step (off:=32) (len:=16) (v:=149871) (w:=123470) l66P32 (by decide +kernel)

private theorem l66P64 : massPrefix l66R 0.989 3.63 256 64 ≤ 394973 :=
  mass_block_step (off:=48) (len:=16) (v:=273341) (w:=121632) l66P48 (by decide +kernel)

private theorem l66P80 : massPrefix l66R 0.989 3.63 256 80 ≤ 511020 :=
  mass_block_step (off:=64) (len:=16) (v:=394973) (w:=116047) l66P64 (by decide +kernel)

private theorem l66P96 : massPrefix l66R 0.989 3.63 256 96 ≤ 616949 :=
  mass_block_step (off:=80) (len:=16) (v:=511020) (w:=105929) l66P80 (by decide +kernel)

private theorem l66P112 : massPrefix l66R 0.989 3.63 256 112 ≤ 708195 :=
  mass_block_step (off:=96) (len:=16) (v:=616949) (w:=91246) l66P96 (by decide +kernel)

private theorem l66P128 : massPrefix l66R 0.989 3.63 256 128 ≤ 782981 :=
  mass_block_step (off:=112) (len:=16) (v:=708195) (w:=74786) l66P112 (by decide +kernel)

private theorem l66P144 : massPrefix l66R 0.989 3.63 256 144 ≤ 845402 :=
  mass_block_step (off:=128) (len:=16) (v:=782981) (w:=62421) l66P128 (by decide +kernel)

private theorem l66P160 : massPrefix l66R 0.989 3.63 256 160 ≤ 899129 :=
  mass_block_step (off:=144) (len:=16) (v:=845402) (w:=53727) l66P144 (by decide +kernel)

private theorem l66P174 : massPrefix l66R 0.989 3.63 256 174 ≤ 939482 :=
  mass_block_step (off:=160) (len:=14) (v:=899129) (w:=40353) l66P160 (by decide +kernel)

private theorem l66 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.0604 0.98 2 256 174 939482 (by decide +kernel) (by decide +kernel) l66P174
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l67R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.989).row

private theorem l67P16 : massPrefix l67R 0.989 3.63 32 16 ≤ 703126 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=703126) (by decide +kernel) (by decide +kernel)

private theorem l67P22 : massPrefix l67R 0.989 3.63 32 22 ≤ 908392 :=
  mass_block_step (off:=16) (len:=6) (v:=703126) (w:=205266) l67P16 (by decide +kernel)

private theorem l67 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.989 3.63 0.0915 0.973 2 32 22 908392 (by decide +kernel) (by decide +kernel) l67P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s42 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.258333 l66 l67

private theorem s43 : MassCovered ⟨⟨0.2,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.2225 s41 s42

theorem CoupledTwentyC053 : MassCovered ⟨⟨0.2,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.35⟩,⟨0.2725,0.515⟩⟩ := s43


end Borcea.InnerRadial
