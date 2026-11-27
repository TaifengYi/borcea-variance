import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l32R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l32P16 : massPrefix l32R 0.991 3.73 256 16 ≤ 37760 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=37760) (by decide +kernel) (by decide +kernel)

private theorem l32P32 : massPrefix l32R 0.991 3.73 256 32 ≤ 128040 :=
  mass_block_step (off:=16) (len:=16) (v:=37760) (w:=90280) l32P16 (by decide +kernel)

private theorem l32P48 : massPrefix l32R 0.991 3.73 256 48 ≤ 242824 :=
  mass_block_step (off:=32) (len:=16) (v:=128040) (w:=114784) l32P32 (by decide +kernel)

private theorem l32P64 : massPrefix l32R 0.991 3.73 256 64 ≤ 362152 :=
  mass_block_step (off:=48) (len:=16) (v:=242824) (w:=119328) l32P48 (by decide +kernel)

private theorem l32P80 : massPrefix l32R 0.991 3.73 256 80 ≤ 476803 :=
  mass_block_step (off:=64) (len:=16) (v:=362152) (w:=114651) l32P64 (by decide +kernel)

private theorem l32P96 : massPrefix l32R 0.991 3.73 256 96 ≤ 585673 :=
  mass_block_step (off:=80) (len:=16) (v:=476803) (w:=108870) l32P80 (by decide +kernel)

private theorem l32P112 : massPrefix l32R 0.991 3.73 256 112 ≤ 684901 :=
  mass_block_step (off:=96) (len:=16) (v:=585673) (w:=99228) l32P96 (by decide +kernel)

private theorem l32P128 : massPrefix l32R 0.991 3.73 256 128 ≤ 771346 :=
  mass_block_step (off:=112) (len:=16) (v:=684901) (w:=86445) l32P112 (by decide +kernel)

private theorem l32P144 : massPrefix l32R 0.991 3.73 256 144 ≤ 846527 :=
  mass_block_step (off:=128) (len:=16) (v:=771346) (w:=75181) l32P128 (by decide +kernel)

private theorem l32P159 : massPrefix l32R 0.991 3.73 256 159 ≤ 908787 :=
  mass_block_step (off:=144) (len:=15) (v:=846527) (w:=62260) l32P144 (by decide +kernel)

private theorem l32 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.0911 0.988 2 256 159 908787 (by decide +kernel) (by decide +kernel) l32P159
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l33R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ 0.992).row

private theorem l33P16 : massPrefix l33R 0.992 3.82 64 16 ≤ 392860 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=392860) (by decide +kernel) (by decide +kernel)

private theorem l33P32 : massPrefix l33R 0.992 3.82 64 32 ≤ 790585 :=
  mass_block_step (off:=16) (len:=16) (v:=392860) (w:=397725) l33P16 (by decide +kernel)

private theorem l33P41 : massPrefix l33R 0.992 3.82 64 41 ≤ 920708 :=
  mass_block_step (off:=32) (len:=9) (v:=790585) (w:=130123) l33P32 (by decide +kernel)

private theorem l33 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.992 3.82 0.0792 0.988 2 64 41 920708 (by decide +kernel) (by decide +kernel) l33P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s21 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.239583⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 563 l32 l33

private abbrev l34R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨0.239583,0.3125⟩,⟨0.2725,0.515⟩⟩ 0.991).row

private theorem l34P16 : massPrefix l34R 0.991 3.73 128 16 ≤ 126805 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=126805) (by decide +kernel) (by decide +kernel)

private theorem l34P32 : massPrefix l34R 0.991 3.73 128 32 ≤ 326276 :=
  mass_block_step (off:=16) (len:=16) (v:=126805) (w:=199471) l34P16 (by decide +kernel)

private theorem l34P48 : massPrefix l34R 0.991 3.73 128 48 ≤ 523675 :=
  mass_block_step (off:=32) (len:=16) (v:=326276) (w:=197399) l34P32 (by decide +kernel)

private theorem l34P64 : massPrefix l34R 0.991 3.73 128 64 ≤ 700351 :=
  mass_block_step (off:=48) (len:=16) (v:=523675) (w:=176676) l34P48 (by decide +kernel)

private theorem l34P80 : massPrefix l34R 0.991 3.73 128 80 ≤ 854571 :=
  mass_block_step (off:=64) (len:=16) (v:=700351) (w:=154220) l34P64 (by decide +kernel)

private theorem l34P82 : massPrefix l34R 0.991 3.73 128 82 ≤ 872962 :=
  mass_block_step (off:=80) (len:=2) (v:=854571) (w:=18391) l34P80 (by decide +kernel)

private theorem l34 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨0.239583,0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.991 3.73 0.1269 0.984 2 128 82 872962 (by decide +kernel) (by decide +kernel) l34P82
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s22 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s21 l34

theorem FifthMassRootC026 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.2725,0.515⟩⟩ := s22




private abbrev l35R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ 0.983).row

private theorem l35P16 : massPrefix l35R 0.983 3.73 256 16 ≤ 37370 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=37370) (by decide +kernel) (by decide +kernel)

private theorem l35P32 : massPrefix l35R 0.983 3.73 256 32 ≤ 111486 :=
  mass_block_step (off:=16) (len:=16) (v:=37370) (w:=74116) l35P16 (by decide +kernel)

private theorem l35P48 : massPrefix l35R 0.983 3.73 256 48 ≤ 193243 :=
  mass_block_step (off:=32) (len:=16) (v:=111486) (w:=81757) l35P32 (by decide +kernel)

private theorem l35P64 : massPrefix l35R 0.983 3.73 256 64 ≤ 277792 :=
  mass_block_step (off:=48) (len:=16) (v:=193243) (w:=84549) l35P48 (by decide +kernel)

private theorem l35P80 : massPrefix l35R 0.983 3.73 256 80 ≤ 363831 :=
  mass_block_step (off:=64) (len:=16) (v:=277792) (w:=86039) l35P64 (by decide +kernel)

private theorem l35P96 : massPrefix l35R 0.983 3.73 256 96 ≤ 447535 :=
  mass_block_step (off:=80) (len:=16) (v:=363831) (w:=83704) l35P80 (by decide +kernel)

private theorem l35P112 : massPrefix l35R 0.983 3.73 256 112 ≤ 527403 :=
  mass_block_step (off:=96) (len:=16) (v:=447535) (w:=79868) l35P96 (by decide +kernel)

private theorem l35P128 : massPrefix l35R 0.983 3.73 256 128 ≤ 602356 :=
  mass_block_step (off:=112) (len:=16) (v:=527403) (w:=74953) l35P112 (by decide +kernel)

private theorem l35P144 : massPrefix l35R 0.983 3.73 256 144 ≤ 671731 :=
  mass_block_step (off:=128) (len:=16) (v:=602356) (w:=69375) l35P128 (by decide +kernel)

private theorem l35P160 : massPrefix l35R 0.983 3.73 256 160 ≤ 735317 :=
  mass_block_step (off:=144) (len:=16) (v:=671731) (w:=63586) l35P144 (by decide +kernel)

private theorem l35P176 : massPrefix l35R 0.983 3.73 256 176 ≤ 793391 :=
  mass_block_step (off:=160) (len:=16) (v:=735317) (w:=58074) l35P160 (by decide +kernel)

private theorem l35P190 : massPrefix l35R 0.983 3.73 256 190 ≤ 840314 :=
  mass_block_step (off:=176) (len:=14) (v:=793391) (w:=46923) l35P176 (by decide +kernel)

private theorem l35 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.983 3.73 0.1596 0.978 4 256 190 840314 (by decide +kernel) (by decide +kernel) l35P190
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.05 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.015 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem FifthMassRootC027 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨0.3125,0.458333⟩,⟨0.03,0.515⟩⟩ := l35




private abbrev l36R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l36P16 : massPrefix l36R 0.993 2.84 64 16 ≤ 272315 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=272315) (by decide +kernel) (by decide +kernel)

private theorem l36P32 : massPrefix l36R 0.993 2.84 64 32 ≤ 700690 :=
  mass_block_step (off:=16) (len:=16) (v:=272315) (w:=428375) l36P16 (by decide +kernel)

private theorem l36P35 : massPrefix l36R 0.993 2.84 64 35 ≤ 775645 :=
  mass_block_step (off:=32) (len:=3) (v:=700690) (w:=74955) l36P32 (by decide +kernel)

private theorem l36 : MassCovered ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2243 0.987 1 64 35 775645 (by decide +kernel) (by decide +kernel) l36P35
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem FifthMassRootC032 : MassCovered ⟨⟨0.16,0.18⟩,⟨300,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := l36




private abbrev l37R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨300,344⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l37P16 : massPrefix l37R 0.993 2.84 256 16 ≤ 24440 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=24440) (by decide +kernel) (by decide +kernel)

private theorem l37P32 : massPrefix l37R 0.993 2.84 256 32 ≤ 88274 :=
  mass_block_step (off:=16) (len:=16) (v:=24440) (w:=63834) l37P16 (by decide +kernel)

private theorem l37P48 : massPrefix l37R 0.993 2.84 256 48 ≤ 178488 :=
  mass_block_step (off:=32) (len:=16) (v:=88274) (w:=90214) l37P32 (by decide +kernel)

private theorem l37P64 : massPrefix l37R 0.993 2.84 256 64 ≤ 283811 :=
  mass_block_step (off:=48) (len:=16) (v:=178488) (w:=105323) l37P48 (by decide +kernel)

private theorem l37P80 : massPrefix l37R 0.993 2.84 256 80 ≤ 394877 :=
  mass_block_step (off:=64) (len:=16) (v:=283811) (w:=111066) l37P64 (by decide +kernel)

private theorem l37P96 : massPrefix l37R 0.993 2.84 256 96 ≤ 504395 :=
  mass_block_step (off:=80) (len:=16) (v:=394877) (w:=109518) l37P80 (by decide +kernel)

private theorem l37P112 : massPrefix l37R 0.993 2.84 256 112 ≤ 609363 :=
  mass_block_step (off:=96) (len:=16) (v:=504395) (w:=104968) l37P96 (by decide +kernel)

private theorem l37P127 : massPrefix l37R 0.993 2.84 256 127 ≤ 703620 :=
  mass_block_step (off:=112) (len:=15) (v:=609363) (w:=94257) l37P112 (by decide +kernel)

private theorem l37 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,344⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2963 0.988 1 256 127 703620 (by decide +kernel) (by decide +kernel) l37P127
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l38R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨300,344⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l38P16 : massPrefix l38R 0.993 2.84 32 16 ≤ 680610 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=680610) (by decide +kernel) (by decide +kernel)

private theorem l38P17 : massPrefix l38R 0.993 2.84 32 17 ≤ 731083 :=
  mass_block_step (off:=16) (len:=1) (v:=680610) (w:=50473) l38P16 (by decide +kernel)

private theorem l38 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,344⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.2688 0.984 1 32 17 731083 (by decide +kernel) (by decide +kernel) l38P17
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.024 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s23 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,344⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 l37 l38

theorem FifthMassRootC034 : MassCovered ⟨⟨0.18,0.2⟩,⟨300,344⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s23




private abbrev l39R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨344,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l39P16 : massPrefix l39R 0.994 2.91 64 16 ≤ 291710 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=291710) (by decide +kernel) (by decide +kernel)

private theorem l39P31 : massPrefix l39R 0.994 2.91 64 31 ≤ 699535 :=
  mass_block_step (off:=16) (len:=15) (v:=291710) (w:=407825) l39P16 (by decide +kernel)

private theorem l39 : MassCovered ⟨⟨0.18,0.19⟩,⟨344,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.3004 0.986 1 64 31 699535 (by decide +kernel) (by decide +kernel) l39P31
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

theorem FifthMassRootC036 : MassCovered ⟨⟨0.18,0.19⟩,⟨344,388⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := l39


end Borcea.InnerRadial
