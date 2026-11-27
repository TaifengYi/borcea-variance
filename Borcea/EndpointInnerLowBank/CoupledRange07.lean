import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l81R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨388,432⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l81P16 : massPrefix l81R 0.994 2.97 128 16 ≤ 115439 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=115439) (by decide +kernel) (by decide +kernel)

private theorem l81P32 : massPrefix l81R 0.994 2.97 128 32 ≤ 342515 :=
  mass_block_step (off:=16) (len:=16) (v:=115439) (w:=227076) l81P16 (by decide +kernel)

private theorem l81P48 : massPrefix l81R 0.994 2.97 128 48 ≤ 568541 :=
  mass_block_step (off:=32) (len:=16) (v:=342515) (w:=226026) l81P32 (by decide +kernel)

private theorem l81P64 : massPrefix l81R 0.994 2.97 128 64 ≤ 756019 :=
  mass_block_step (off:=48) (len:=16) (v:=568541) (w:=187478) l81P48 (by decide +kernel)

private theorem l81P80 : massPrefix l81R 0.994 2.97 128 80 ≤ 894206 :=
  mass_block_step (off:=64) (len:=16) (v:=756019) (w:=138187) l81P64 (by decide +kernel)

private theorem l81 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,432⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1057 0.988 1 128 80 894206 (by decide +kernel) (by decide +kernel) l81P80
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l82R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨432,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l82P16 : massPrefix l82R 0.995 3.02 64 16 ≤ 363544 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=363544) (by decide +kernel) (by decide +kernel)

private theorem l82P32 : massPrefix l82R 0.995 3.02 64 32 ≤ 771026 :=
  mass_block_step (off:=16) (len:=16) (v:=363544) (w:=407482) l82P16 (by decide +kernel)

private theorem l82P41 : massPrefix l82R 0.995 3.02 64 41 ≤ 907258 :=
  mass_block_step (off:=32) (len:=9) (v:=771026) (w:=136232) l82P32 (by decide +kernel)

private theorem l82 : MassCovered ⟨⟨0.2,0.21125⟩,⟨432,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.02 0.0926 0.988 1 64 41 907258 (by decide +kernel) (by decide +kernel) l82P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s54 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 432 l81 l82

private abbrev l83R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l83P16 : massPrefix l83R 0.994 2.97 128 16 ≤ 116581 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=116581) (by decide +kernel) (by decide +kernel)

private theorem l83P32 : massPrefix l83R 0.994 2.97 128 32 ≤ 326003 :=
  mass_block_step (off:=16) (len:=16) (v:=116581) (w:=209422) l83P16 (by decide +kernel)

private theorem l83P48 : massPrefix l83R 0.994 2.97 128 48 ≤ 533671 :=
  mass_block_step (off:=32) (len:=16) (v:=326003) (w:=207668) l83P32 (by decide +kernel)

private theorem l83P64 : massPrefix l83R 0.994 2.97 128 64 ≤ 714328 :=
  mass_block_step (off:=48) (len:=16) (v:=533671) (w:=180657) l83P48 (by decide +kernel)

private theorem l83P80 : massPrefix l83R 0.994 2.97 128 80 ≤ 859613 :=
  mass_block_step (off:=64) (len:=16) (v:=714328) (w:=145285) l83P64 (by decide +kernel)

private theorem l83P84 : massPrefix l83R 0.994 2.97 128 84 ≤ 891089 :=
  mass_block_step (off:=80) (len:=4) (v:=859613) (w:=31476) l83P80 (by decide +kernel)

private theorem l83 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1088 0.985 1 128 84 891089 (by decide +kernel) (by decide +kernel) l83P84
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s55 : MassCovered ⟨⟨0.2,0.21125⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 s54 l83

private abbrev l84R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l84P16 : massPrefix l84R 0.994 2.97 128 16 ≤ 133230 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=133230) (by decide +kernel) (by decide +kernel)

private theorem l84P32 : massPrefix l84R 0.994 2.97 128 32 ≤ 372741 :=
  mass_block_step (off:=16) (len:=16) (v:=133230) (w:=239511) l84P16 (by decide +kernel)

private theorem l84P48 : massPrefix l84R 0.994 2.97 128 48 ≤ 597733 :=
  mass_block_step (off:=32) (len:=16) (v:=372741) (w:=224992) l84P32 (by decide +kernel)

private theorem l84P64 : massPrefix l84R 0.994 2.97 128 64 ≤ 774921 :=
  mass_block_step (off:=48) (len:=16) (v:=597733) (w:=177188) l84P48 (by decide +kernel)

private theorem l84P80 : massPrefix l84R 0.994 2.97 128 80 ≤ 897775 :=
  mass_block_step (off:=64) (len:=16) (v:=774921) (w:=122854) l84P64 (by decide +kernel)

private theorem l84P86 : massPrefix l84R 0.994 2.97 128 86 ≤ 932280 :=
  mass_block_step (off:=80) (len:=6) (v:=897775) (w:=34505) l84P80 (by decide +kernel)

private theorem l84 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.0676 0.986 1 128 86 932280 (by decide +kernel) (by decide +kernel) l84P86
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l85R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l85P16 : massPrefix l85R 0.994 2.97 64 16 ≤ 344600 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=344600) (by decide +kernel) (by decide +kernel)

private theorem l85P32 : massPrefix l85R 0.994 2.97 64 32 ≤ 726656 :=
  mass_block_step (off:=16) (len:=16) (v:=344600) (w:=382056) l85P16 (by decide +kernel)

private theorem l85P43 : massPrefix l85R 0.994 2.97 64 43 ≤ 899612 :=
  mass_block_step (off:=32) (len:=11) (v:=726656) (w:=172956) l85P32 (by decide +kernel)

private theorem l85 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1003 0.984 1 64 43 899612 (by decide +kernel) (by decide +kernel) l85P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s56 : MassCovered ⟨⟨0.21125,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l84 l85

private theorem s57 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.21125 s55 s56

theorem CoupledTwentyC062 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s57




private abbrev l86R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨300,322⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l86P16 : massPrefix l86R 0.993 2.84 256 16 ≤ 30464 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=30464) (by decide +kernel) (by decide +kernel)

private theorem l86P32 : massPrefix l86R 0.993 2.84 256 32 ≤ 107119 :=
  mass_block_step (off:=16) (len:=16) (v:=30464) (w:=76655) l86P16 (by decide +kernel)

private theorem l86P48 : massPrefix l86R 0.993 2.84 256 48 ≤ 210811 :=
  mass_block_step (off:=32) (len:=16) (v:=107119) (w:=103692) l86P32 (by decide +kernel)

private theorem l86P64 : massPrefix l86R 0.993 2.84 256 64 ≤ 326235 :=
  mass_block_step (off:=48) (len:=16) (v:=210811) (w:=115424) l86P48 (by decide +kernel)

private theorem l86P80 : massPrefix l86R 0.993 2.84 256 80 ≤ 441926 :=
  mass_block_step (off:=64) (len:=16) (v:=326235) (w:=115691) l86P64 (by decide +kernel)

private theorem l86P96 : massPrefix l86R 0.993 2.84 256 96 ≤ 552602 :=
  mass_block_step (off:=80) (len:=16) (v:=441926) (w:=110676) l86P80 (by decide +kernel)

private theorem l86P112 : massPrefix l86R 0.993 2.84 256 112 ≤ 654814 :=
  mass_block_step (off:=96) (len:=16) (v:=552602) (w:=102212) l86P96 (by decide +kernel)

private theorem l86P128 : massPrefix l86R 0.993 2.84 256 128 ≤ 745147 :=
  mass_block_step (off:=112) (len:=16) (v:=654814) (w:=90333) l86P112 (by decide +kernel)

private theorem l86P144 : massPrefix l86R 0.993 2.84 256 144 ≤ 823815 :=
  mass_block_step (off:=128) (len:=16) (v:=745147) (w:=78668) l86P128 (by decide +kernel)

private theorem l86P158 : massPrefix l86R 0.993 2.84 256 158 ≤ 883904 :=
  mass_block_step (off:=144) (len:=14) (v:=823815) (w:=60089) l86P144 (by decide +kernel)

private theorem l86 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,322⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.116 0.985 1 256 158 883904 (by decide +kernel) (by decide +kernel) l86P158
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l87R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l87P16 : massPrefix l87R 0.993 2.88 128 16 ≤ 113346 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=113346) (by decide +kernel) (by decide +kernel)

private theorem l87P32 : massPrefix l87R 0.993 2.88 128 32 ≤ 339456 :=
  mass_block_step (off:=16) (len:=16) (v:=113346) (w:=226110) l87P16 (by decide +kernel)

private theorem l87P48 : massPrefix l87R 0.993 2.88 128 48 ≤ 567145 :=
  mass_block_step (off:=32) (len:=16) (v:=339456) (w:=227689) l87P32 (by decide +kernel)

private theorem l87P64 : massPrefix l87R 0.993 2.88 128 64 ≤ 754919 :=
  mass_block_step (off:=48) (len:=16) (v:=567145) (w:=187774) l87P48 (by decide +kernel)

private theorem l87P79 : massPrefix l87R 0.993 2.88 128 79 ≤ 885162 :=
  mass_block_step (off:=64) (len:=15) (v:=754919) (w:=130243) l87P64 (by decide +kernel)

private theorem l87 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.1147 0.985 1 128 79 885162 (by decide +kernel) (by decide +kernel) l87P79
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s58 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 322 l86 l87

private abbrev l88R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l88P16 : massPrefix l88R 0.993 2.84 256 16 ≤ 31327 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=31327) (by decide +kernel) (by decide +kernel)

private theorem l88P32 : massPrefix l88R 0.993 2.84 256 32 ≤ 106580 :=
  mass_block_step (off:=16) (len:=16) (v:=31327) (w:=75253) l88P16 (by decide +kernel)

private theorem l88P48 : massPrefix l88R 0.993 2.84 256 48 ≤ 204363 :=
  mass_block_step (off:=32) (len:=16) (v:=106580) (w:=97783) l88P32 (by decide +kernel)

private theorem l88P64 : massPrefix l88R 0.993 2.84 256 64 ≤ 310113 :=
  mass_block_step (off:=48) (len:=16) (v:=204363) (w:=105750) l88P48 (by decide +kernel)

private theorem l88P80 : massPrefix l88R 0.993 2.84 256 80 ≤ 415642 :=
  mass_block_step (off:=64) (len:=16) (v:=310113) (w:=105529) l88P64 (by decide +kernel)

private theorem l88P96 : massPrefix l88R 0.993 2.84 256 96 ≤ 518828 :=
  mass_block_step (off:=80) (len:=16) (v:=415642) (w:=103186) l88P80 (by decide +kernel)

private theorem l88P112 : massPrefix l88R 0.993 2.84 256 112 ≤ 616193 :=
  mass_block_step (off:=96) (len:=16) (v:=518828) (w:=97365) l88P96 (by decide +kernel)

private theorem l88P128 : massPrefix l88R 0.993 2.84 256 128 ≤ 705029 :=
  mass_block_step (off:=112) (len:=16) (v:=616193) (w:=88836) l88P112 (by decide +kernel)

private theorem l88P144 : massPrefix l88R 0.993 2.84 256 144 ≤ 785765 :=
  mass_block_step (off:=128) (len:=16) (v:=705029) (w:=80736) l88P128 (by decide +kernel)

private theorem l88P160 : massPrefix l88R 0.993 2.84 256 160 ≤ 859357 :=
  mass_block_step (off:=144) (len:=16) (v:=785765) (w:=73592) l88P144 (by decide +kernel)

private theorem l88P165 : massPrefix l88R 0.993 2.84 256 165 ≤ 880847 :=
  mass_block_step (off:=160) (len:=5) (v:=859357) (w:=21490) l88P160 (by decide +kernel)

private theorem l88 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1191 0.982 1 256 165 880847 (by decide +kernel) (by decide +kernel) l88P165
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s59 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 s58 l88

theorem CoupledTwentyC066 : MassCovered ⟨⟨0.2225,0.23375⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s59




private abbrev l89R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨300,322⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l89P16 : massPrefix l89R 0.993 2.84 128 16 ≤ 115771 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=115771) (by decide +kernel) (by decide +kernel)

private theorem l89P32 : massPrefix l89R 0.993 2.84 128 32 ≤ 344482 :=
  mass_block_step (off:=16) (len:=16) (v:=115771) (w:=228711) l89P16 (by decide +kernel)

private theorem l89P48 : massPrefix l89R 0.993 2.84 128 48 ≤ 572826 :=
  mass_block_step (off:=32) (len:=16) (v:=344482) (w:=228344) l89P32 (by decide +kernel)

private theorem l89P64 : massPrefix l89R 0.993 2.84 128 64 ≤ 759207 :=
  mass_block_step (off:=48) (len:=16) (v:=572826) (w:=186381) l89P48 (by decide +kernel)

private theorem l89P80 : massPrefix l89R 0.993 2.84 128 80 ≤ 894140 :=
  mass_block_step (off:=64) (len:=16) (v:=759207) (w:=134933) l89P64 (by decide +kernel)

private theorem l89P81 : massPrefix l89R 0.993 2.84 128 81 ≤ 901075 :=
  mass_block_step (off:=80) (len:=1) (v:=894140) (w:=6935) l89P80 (by decide +kernel)

private theorem l89 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,322⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.0988 0.983 1 128 81 901075 (by decide +kernel) (by decide +kernel) l89P81
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l90R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l90P16 : massPrefix l90R 0.993 2.88 64 16 ≤ 360910 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=360910) (by decide +kernel) (by decide +kernel)

private theorem l90P32 : massPrefix l90R 0.993 2.88 64 32 ≤ 773837 :=
  mass_block_step (off:=16) (len:=16) (v:=360910) (w:=412927) l90P16 (by decide +kernel)

private theorem l90P41 : massPrefix l90R 0.993 2.88 64 41 ≤ 912597 :=
  mass_block_step (off:=32) (len:=9) (v:=773837) (w:=138760) l90P32 (by decide +kernel)

private theorem l90 : MassCovered ⟨⟨0.23375,0.245⟩,⟨322,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.88 0.0873 0.983 1 64 41 912597 (by decide +kernel) (by decide +kernel) l90P41
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s60 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 322 l89 l90

private abbrev l91R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l91P16 : massPrefix l91R 0.993 2.84 128 16 ≤ 114627 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=114627) (by decide +kernel) (by decide +kernel)

private theorem l91P32 : massPrefix l91R 0.993 2.84 128 32 ≤ 324532 :=
  mass_block_step (off:=16) (len:=16) (v:=114627) (w:=209905) l91P16 (by decide +kernel)

private theorem l91P48 : massPrefix l91R 0.993 2.84 128 48 ≤ 533886 :=
  mass_block_step (off:=32) (len:=16) (v:=324532) (w:=209354) l91P32 (by decide +kernel)

private theorem l91P64 : massPrefix l91R 0.993 2.84 128 64 ≤ 713316 :=
  mass_block_step (off:=48) (len:=16) (v:=533886) (w:=179430) l91P48 (by decide +kernel)

private theorem l91P80 : massPrefix l91R 0.993 2.84 128 80 ≤ 855803 :=
  mass_block_step (off:=64) (len:=16) (v:=713316) (w:=142487) l91P64 (by decide +kernel)

private theorem l91P85 : massPrefix l91R 0.993 2.84 128 85 ≤ 893831 :=
  mass_block_step (off:=80) (len:=5) (v:=855803) (w:=38028) l91P80 (by decide +kernel)

private theorem l91 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1061 0.98 1 128 85 893831 (by decide +kernel) (by decide +kernel) l91P85
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s61 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 s60 l91

theorem CoupledTwentyC067 : MassCovered ⟨⟨0.23375,0.245⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s61


end Borcea.InnerRadial
