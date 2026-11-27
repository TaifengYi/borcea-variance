import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l68R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨300,322⟩,⟨(1/6),0.258333⟩,⟨0.515,0.7575⟩⟩ 0.993).row

private theorem l68P16 : massPrefix l68R 0.993 3.12 32 16 ≤ 751125 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=751125) (by decide +kernel) (by decide +kernel)

private theorem l68 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,322⟩,⟨(1/6),0.258333⟩,⟨0.515,0.7575⟩⟩ :=
  MassCovered.row _ 0.993 3.12 0.2488 0.985 1 32 16 751125 (by decide +kernel) (by decide +kernel) l68P16
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.15 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l69R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨300,322⟩,⟨(1/6),0.258333⟩,⟨0.7575,1⟩⟩ 0.993).row

private theorem l69P16 : massPrefix l69R 0.993 2.84 256 16 ≤ 25419 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=25419) (by decide +kernel) (by decide +kernel)

private theorem l69P32 : massPrefix l69R 0.993 2.84 256 32 ≤ 91434 :=
  mass_block_step (off:=16) (len:=16) (v:=25419) (w:=66015) l69P16 (by decide +kernel)

private theorem l69P48 : massPrefix l69R 0.993 2.84 256 48 ≤ 184116 :=
  mass_block_step (off:=32) (len:=16) (v:=91434) (w:=92682) l69P32 (by decide +kernel)

private theorem l69P64 : massPrefix l69R 0.993 2.84 256 64 ≤ 291560 :=
  mass_block_step (off:=48) (len:=16) (v:=184116) (w:=107444) l69P48 (by decide +kernel)

private theorem l69P80 : massPrefix l69R 0.993 2.84 256 80 ≤ 403994 :=
  mass_block_step (off:=64) (len:=16) (v:=291560) (w:=112434) l69P64 (by decide +kernel)

private theorem l69P96 : massPrefix l69R 0.993 2.84 256 96 ≤ 514106 :=
  mass_block_step (off:=80) (len:=16) (v:=403994) (w:=110112) l69P80 (by decide +kernel)

private theorem l69P112 : massPrefix l69R 0.993 2.84 256 112 ≤ 619247 :=
  mass_block_step (off:=96) (len:=16) (v:=514106) (w:=105141) l69P96 (by decide +kernel)

private theorem l69P128 : massPrefix l69R 0.993 2.84 256 128 ≤ 716866 :=
  mass_block_step (off:=112) (len:=16) (v:=619247) (w:=97619) l69P112 (by decide +kernel)

private theorem l69P144 : massPrefix l69R 0.993 2.84 256 144 ≤ 807824 :=
  mass_block_step (off:=128) (len:=16) (v:=716866) (w:=90958) l69P128 (by decide +kernel)

private theorem l69P147 : massPrefix l69R 0.993 2.84 256 147 ≤ 824357 :=
  mass_block_step (off:=144) (len:=3) (v:=807824) (w:=16533) l69P144 (by decide +kernel)

private theorem l69 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,322⟩,⟨(1/6),0.258333⟩,⟨0.7575,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1756 0.985 1 256 147 824357 (by decide +kernel) (by decide +kernel) l69P147
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s44 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,322⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .det 0.7575 l68 l69

private abbrev l70R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l70P16 : massPrefix l70R 0.993 2.88 64 16 ≤ 308480 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=308480) (by decide +kernel) (by decide +kernel)

private theorem l70P32 : massPrefix l70R 0.993 2.88 64 32 ≤ 741277 :=
  mass_block_step (off:=16) (len:=16) (v:=308480) (w:=432797) l70P16 (by decide +kernel)

private theorem l70P35 : massPrefix l70R 0.993 2.88 64 35 ≤ 807787 :=
  mass_block_step (off:=32) (len:=3) (v:=741277) (w:=66510) l70P32 (by decide +kernel)

private theorem l70 : MassCovered ⟨⟨0.2,0.21125⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.1921 0.988 1 64 35 807787 (by decide +kernel) (by decide +kernel) l70P35
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l71R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨322,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l71P16 : massPrefix l71R 0.993 2.88 64 16 ≤ 288526 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=288526) (by decide +kernel) (by decide +kernel)

private theorem l71P32 : massPrefix l71R 0.993 2.88 64 32 ≤ 698143 :=
  mass_block_step (off:=16) (len:=16) (v:=288526) (w:=409617) l71P16 (by decide +kernel)

private theorem l71P37 : massPrefix l71R 0.993 2.88 64 37 ≤ 808689 :=
  mass_block_step (off:=32) (len:=5) (v:=698143) (w:=110546) l71P32 (by decide +kernel)

private theorem l71 : MassCovered ⟨⟨0.2,0.21125⟩,⟨322,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.1912 0.985 1 64 37 808689 (by decide +kernel) (by decide +kernel) l71P37
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.2 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s45 : MassCovered ⟨⟨0.2,0.21125⟩,⟨322,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l70 l71

private theorem s46 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 322 s44 s45

theorem CoupledTwentyC059 : MassCovered ⟨⟨0.2,0.21125⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s46




private abbrev l72R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l72P16 : massPrefix l72R 0.993 2.84 256 16 ≤ 27905 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=27905) (by decide +kernel) (by decide +kernel)

private theorem l72P32 : massPrefix l72R 0.993 2.84 256 32 ≤ 99259 :=
  mass_block_step (off:=16) (len:=16) (v:=27905) (w:=71354) l72P16 (by decide +kernel)

private theorem l72P48 : massPrefix l72R 0.993 2.84 256 48 ≤ 197630 :=
  mass_block_step (off:=32) (len:=16) (v:=99259) (w:=98371) l72P32 (by decide +kernel)

private theorem l72P64 : massPrefix l72R 0.993 2.84 256 64 ≤ 309416 :=
  mass_block_step (off:=48) (len:=16) (v:=197630) (w:=111786) l72P48 (by decide +kernel)

private theorem l72P80 : massPrefix l72R 0.993 2.84 256 80 ≤ 423892 :=
  mass_block_step (off:=64) (len:=16) (v:=309416) (w:=114476) l72P64 (by decide +kernel)

private theorem l72P96 : massPrefix l72R 0.993 2.84 256 96 ≤ 534430 :=
  mass_block_step (off:=80) (len:=16) (v:=423892) (w:=110538) l72P80 (by decide +kernel)

private theorem l72P112 : massPrefix l72R 0.993 2.84 256 112 ≤ 638635 :=
  mass_block_step (off:=96) (len:=16) (v:=534430) (w:=104205) l72P96 (by decide +kernel)

private theorem l72P128 : massPrefix l72R 0.993 2.84 256 128 ≤ 733075 :=
  mass_block_step (off:=112) (len:=16) (v:=638635) (w:=94440) l72P112 (by decide +kernel)

private theorem l72P144 : massPrefix l72R 0.993 2.84 256 144 ≤ 817362 :=
  mass_block_step (off:=128) (len:=16) (v:=733075) (w:=84287) l72P128 (by decide +kernel)

private theorem l72P153 : massPrefix l72R 0.993 2.84 256 153 ≤ 860564 :=
  mass_block_step (off:=144) (len:=9) (v:=817362) (w:=43202) l72P144 (by decide +kernel)

private theorem l72 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1393 0.986 1 256 153 860564 (by decide +kernel) (by decide +kernel) l72P153
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l73R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l73P16 : massPrefix l73R 0.993 2.88 128 16 ≤ 105120 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=105120) (by decide +kernel) (by decide +kernel)

private theorem l73P32 : massPrefix l73R 0.993 2.88 128 32 ≤ 322658 :=
  mass_block_step (off:=16) (len:=16) (v:=105120) (w:=217538) l73P16 (by decide +kernel)

private theorem l73P48 : massPrefix l73R 0.993 2.88 128 48 ≤ 549852 :=
  mass_block_step (off:=32) (len:=16) (v:=322658) (w:=227194) l73P32 (by decide +kernel)

private theorem l73P64 : massPrefix l73R 0.993 2.88 128 64 ≤ 745325 :=
  mass_block_step (off:=48) (len:=16) (v:=549852) (w:=195473) l73P48 (by decide +kernel)

private theorem l73P80 : massPrefix l73R 0.993 2.88 128 80 ≤ 896228 :=
  mass_block_step (off:=64) (len:=16) (v:=745325) (w:=150903) l73P64 (by decide +kernel)

private theorem l73 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.1037 0.986 1 128 80 896228 (by decide +kernel) (by decide +kernel) l73P80
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s47 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 322 l72 l73

private abbrev l74R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l74P16 : massPrefix l74R 0.993 2.84 64 16 ≤ 294443 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=294443) (by decide +kernel) (by decide +kernel)

private theorem l74P32 : massPrefix l74R 0.993 2.84 64 32 ≤ 704172 :=
  mass_block_step (off:=16) (len:=16) (v:=294443) (w:=409729) l74P16 (by decide +kernel)

private theorem l74P40 : massPrefix l74R 0.993 2.84 64 40 ≤ 873748 :=
  mass_block_step (off:=32) (len:=8) (v:=704172) (w:=169576) l74P32 (by decide +kernel)

private theorem l74 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,322⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1262 0.984 1 64 40 873748 (by decide +kernel) (by decide +kernel) l74P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l75R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨322,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l75P16 : massPrefix l75R 0.993 2.88 64 16 ≤ 303975 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=303975) (by decide +kernel) (by decide +kernel)

private theorem l75P32 : massPrefix l75R 0.993 2.88 64 32 ≤ 708610 :=
  mass_block_step (off:=16) (len:=16) (v:=303975) (w:=404635) l75P16 (by decide +kernel)

private theorem l75P40 : massPrefix l75R 0.993 2.88 64 40 ≤ 868995 :=
  mass_block_step (off:=32) (len:=8) (v:=708610) (w:=160385) l75P32 (by decide +kernel)

private theorem l75 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨322,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.1309 0.984 1 64 40 868995 (by decide +kernel) (by decide +kernel) l75P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s48 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 322 l74 l75

private theorem s49 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 s47 s48

theorem CoupledTwentyC060 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s49




private abbrev l76R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.205625⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l76P16 : massPrefix l76R 0.994 2.91 64 16 ≤ 320030 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=320030) (by decide +kernel) (by decide +kernel)

private theorem l76P32 : massPrefix l76R 0.994 2.91 64 32 ≤ 748880 :=
  mass_block_step (off:=16) (len:=16) (v:=320030) (w:=428850) l76P16 (by decide +kernel)

private theorem l76P38 : massPrefix l76R 0.994 2.91 64 38 ≤ 870240 :=
  mass_block_step (off:=32) (len:=6) (v:=748880) (w:=121360) l76P32 (by decide +kernel)

private theorem l76 : MassCovered ⟨⟨0.2,0.205625⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1297 0.988 1 64 38 870240 (by decide +kernel) (by decide +kernel) l76P38
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l77R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.205625,0.21125⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l77P16 : massPrefix l77R 0.994 2.91 64 16 ≤ 329676 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=329676) (by decide +kernel) (by decide +kernel)

private theorem l77P32 : massPrefix l77R 0.994 2.91 64 32 ≤ 756031 :=
  mass_block_step (off:=16) (len:=16) (v:=329676) (w:=426355) l77P16 (by decide +kernel)

private theorem l77P39 : massPrefix l77R 0.994 2.91 64 39 ≤ 889662 :=
  mass_block_step (off:=32) (len:=7) (v:=756031) (w:=133631) l77P32 (by decide +kernel)

private theorem l77 : MassCovered ⟨⟨0.205625,0.21125⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1102 0.988 1 64 39 889662 (by decide +kernel) (by decide +kernel) l77P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s50 : MassCovered ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.205625 l76 l77

private abbrev l78R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l78P16 : massPrefix l78R 0.994 2.91 128 16 ≤ 101309 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=101309) (by decide +kernel) (by decide +kernel)

private theorem l78P32 : massPrefix l78R 0.994 2.91 128 32 ≤ 301153 :=
  mass_block_step (off:=16) (len:=16) (v:=101309) (w:=199844) l78P16 (by decide +kernel)

private theorem l78P48 : massPrefix l78R 0.994 2.91 128 48 ≤ 510243 :=
  mass_block_step (off:=32) (len:=16) (v:=301153) (w:=209090) l78P32 (by decide +kernel)

private theorem l78P64 : massPrefix l78R 0.994 2.91 128 64 ≤ 701074 :=
  mass_block_step (off:=48) (len:=16) (v:=510243) (w:=190831) l78P48 (by decide +kernel)

private theorem l78P79 : massPrefix l78R 0.994 2.91 128 79 ≤ 853787 :=
  mass_block_step (off:=64) (len:=15) (v:=701074) (w:=152713) l78P64 (by decide +kernel)

private theorem l78 : MassCovered ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1461 0.985 1 128 79 853787 (by decide +kernel) (by decide +kernel) l78P79
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s51 : MassCovered ⟨⟨0.2,0.21125⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 s50 l78

private abbrev l79R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l79P16 : massPrefix l79R 0.994 2.91 256 16 ≤ 32912 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=32912) (by decide +kernel) (by decide +kernel)

private theorem l79P32 : massPrefix l79R 0.994 2.91 256 32 ≤ 114347 :=
  mass_block_step (off:=16) (len:=16) (v:=32912) (w:=81435) l79P16 (by decide +kernel)

private theorem l79P48 : massPrefix l79R 0.994 2.91 256 48 ≤ 222297 :=
  mass_block_step (off:=32) (len:=16) (v:=114347) (w:=107950) l79P32 (by decide +kernel)

private theorem l79P64 : massPrefix l79R 0.994 2.91 256 64 ≤ 339781 :=
  mass_block_step (off:=48) (len:=16) (v:=222297) (w:=117484) l79P48 (by decide +kernel)

private theorem l79P80 : massPrefix l79R 0.994 2.91 256 80 ≤ 455214 :=
  mass_block_step (off:=64) (len:=16) (v:=339781) (w:=115433) l79P64 (by decide +kernel)

private theorem l79P96 : massPrefix l79R 0.994 2.91 256 96 ≤ 565030 :=
  mass_block_step (off:=80) (len:=16) (v:=455214) (w:=109816) l79P80 (by decide +kernel)

private theorem l79P112 : massPrefix l79R 0.994 2.91 256 112 ≤ 665418 :=
  mass_block_step (off:=96) (len:=16) (v:=565030) (w:=100388) l79P96 (by decide +kernel)

private theorem l79P128 : massPrefix l79R 0.994 2.91 256 128 ≤ 753151 :=
  mass_block_step (off:=112) (len:=16) (v:=665418) (w:=87733) l79P112 (by decide +kernel)

private theorem l79P144 : massPrefix l79R 0.994 2.91 256 144 ≤ 828671 :=
  mass_block_step (off:=128) (len:=16) (v:=753151) (w:=75520) l79P128 (by decide +kernel)

private theorem l79P160 : massPrefix l79R 0.994 2.91 256 160 ≤ 893222 :=
  mass_block_step (off:=144) (len:=16) (v:=828671) (w:=64551) l79P144 (by decide +kernel)

private theorem l79P161 : massPrefix l79R 0.994 2.91 256 161 ≤ 896897 :=
  mass_block_step (off:=160) (len:=1) (v:=893222) (w:=3675) l79P160 (by decide +kernel)

private theorem l79 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.103 0.986 1 256 161 896897 (by decide +kernel) (by decide +kernel) l79P161
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l80R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l80P16 : massPrefix l80R 0.994 2.91 64 16 ≤ 320338 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=320338) (by decide +kernel) (by decide +kernel)

private theorem l80P32 : massPrefix l80R 0.994 2.91 64 32 ≤ 718373 :=
  mass_block_step (off:=16) (len:=16) (v:=320338) (w:=398035) l80P16 (by decide +kernel)

private theorem l80P41 : massPrefix l80R 0.994 2.91 64 41 ≤ 885834 :=
  mass_block_step (off:=32) (len:=9) (v:=718373) (w:=167461) l80P32 (by decide +kernel)

private theorem l80 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.1141 0.984 1 64 41 885834 (by decide +kernel) (by decide +kernel) l80P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s52 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l79 l80

private theorem s53 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.21125 s51 s52

theorem CoupledTwentyC061 : MassCovered ⟨⟨0.2,0.2225⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s53


end Borcea.InnerRadial
