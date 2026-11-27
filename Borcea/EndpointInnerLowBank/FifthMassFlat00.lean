import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l0R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.3125⟩,⟨0,0.0009⟩⟩ 0.968).row

private theorem l0P16 : massPrefix l0R 0.968 9.81 32 16 ≤ 826168 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=826168) (by decide +kernel) (by decide +kernel)

private theorem l0P20 : massPrefix l0R 0.968 9.81 32 20 ≤ 885304 :=
  mass_block_step (off:=16) (len:=4) (v:=826168) (w:=59136) l0P16 (by decide +kernel)

private theorem l0 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.3125⟩,⟨0,0.0009⟩⟩ :=
  MassCovered.row _ 0.968 9.81 0.1146 0.984 1000 32 20 885304 (by decide +kernel) (by decide +kernel) l0P20
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

theorem FifthMassRootC004 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,1001⟩,⟨(1/6),0.3125⟩,⟨0,0.0009⟩⟩ := l0




private abbrev l1R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨300,475.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ 0.968).row

private theorem l1P16 : massPrefix l1R 0.968 6.33 32 16 ≤ 796818 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=796818) (by decide +kernel) (by decide +kernel)

private theorem l1 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,475.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.968 6.33 0.2031 0.984 8 32 16 796818 (by decide +kernel) (by decide +kernel) l1P16
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l2R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.01545⟩⟩ 0.968).row

private theorem l2P16 : massPrefix l2R 0.968 7.22 64 16 ≤ 393625 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=393625) (by decide +kernel) (by decide +kernel)

private theorem l2P32 : massPrefix l2R 0.968 7.22 64 32 ≤ 805539 :=
  mass_block_step (off:=16) (len:=16) (v:=393625) (w:=411914) l2P16 (by decide +kernel)

private theorem l2P37 : massPrefix l2R 0.968 7.22 64 37 ≤ 879432 :=
  mass_block_step (off:=32) (len:=5) (v:=805539) (w:=73893) l2P32 (by decide +kernel)

private theorem l2 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.968 7.22 0.1205 0.984 8 64 37 879432 (by decide +kernel) (by decide +kernel) l2P37
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l3R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.01545,0.03⟩⟩ 0.978).row

private theorem l3P15 : massPrefix l3R 0.978 6.56 32 15 ≤ 811066 :=
  mass_block_step (off:=0) (len:=15) (v:=0) (w:=811066) (by decide +kernel) (by decide +kernel)

private theorem l3 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.978 6.56 0.1888 0.984 5 32 15 811066 (by decide +kernel) (by decide +kernel) l3P15
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.25,0.375⟩ 0.009 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s0 : MassCovered ⟨⟨0.16,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .det 0.01545 l2 l3

private theorem s1 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .degree 475.5 l1 s0

theorem FifthMassRootC006 : MassCovered ⟨⟨0.16,0.2⟩,⟨300,650.5⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ := s1




private abbrev l4R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ 0.98).row

private theorem l4P16 : massPrefix l4R 0.98 6.72 128 16 ≤ 144938 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=144938) (by decide +kernel) (by decide +kernel)

private theorem l4P32 : massPrefix l4R 0.98 6.72 128 32 ≤ 387387 :=
  mass_block_step (off:=16) (len:=16) (v:=144938) (w:=242449) l4P16 (by decide +kernel)

private theorem l4P48 : massPrefix l4R 0.98 6.72 128 48 ≤ 610420 :=
  mass_block_step (off:=32) (len:=16) (v:=387387) (w:=223033) l4P32 (by decide +kernel)

private theorem l4P64 : massPrefix l4R 0.98 6.72 128 64 ≤ 788814 :=
  mass_block_step (off:=48) (len:=16) (v:=610420) (w:=178394) l4P48 (by decide +kernel)

private theorem l4P80 : massPrefix l4R 0.98 6.72 128 80 ≤ 900726 :=
  mass_block_step (off:=64) (len:=16) (v:=788814) (w:=111912) l4P64 (by decide +kernel)

private theorem l4P82 : massPrefix l4R 0.98 6.72 128 82 ≤ 910446 :=
  mass_block_step (off:=80) (len:=2) (v:=900726) (w:=9720) l4P80 (by decide +kernel)

private theorem l4 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.98 6.72 0.0895 0.99 8 128 82 910446 (by decide +kernel) (by decide +kernel) l4P82
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l5R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ 0.98).row

private theorem l5P16 : massPrefix l5R 0.98 6.84 64 16 ≤ 419476 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=419476) (by decide +kernel) (by decide +kernel)

private theorem l5P32 : massPrefix l5R 0.98 6.84 64 32 ≤ 788241 :=
  mass_block_step (off:=16) (len:=16) (v:=419476) (w:=368765) l5P16 (by decide +kernel)

private theorem l5P45 : massPrefix l5R 0.98 6.84 64 45 ≤ 922435 :=
  mass_block_step (off:=32) (len:=13) (v:=788241) (w:=134194) l5P32 (by decide +kernel)

private theorem l5 : MassCovered ⟨⟨0.16,0.18⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.98 6.84 0.0775 0.99 8 64 45 922435 (by decide +kernel) (by decide +kernel) l5P45
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s2 : MassCovered ⟨⟨0.16,0.18⟩,⟨650.5,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .degree 826 l4 l5

private abbrev l6R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ 0.976).row

private theorem l6P16 : massPrefix l6R 0.976 6.72 128 16 ≤ 164957 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=164957) (by decide +kernel) (by decide +kernel)

private theorem l6P32 : massPrefix l6R 0.976 6.72 128 32 ≤ 412882 :=
  mass_block_step (off:=16) (len:=16) (v:=164957) (w:=247925) l6P16 (by decide +kernel)

private theorem l6P48 : massPrefix l6R 0.976 6.72 128 48 ≤ 628436 :=
  mass_block_step (off:=32) (len:=16) (v:=412882) (w:=215554) l6P32 (by decide +kernel)

private theorem l6P64 : massPrefix l6R 0.976 6.72 128 64 ≤ 779628 :=
  mass_block_step (off:=48) (len:=16) (v:=628436) (w:=151192) l6P48 (by decide +kernel)

private theorem l6P80 : massPrefix l6R 0.976 6.72 128 80 ≤ 875221 :=
  mass_block_step (off:=64) (len:=16) (v:=779628) (w:=95593) l6P64 (by decide +kernel)

private theorem l6P93 : massPrefix l6R 0.976 6.72 128 93 ≤ 926494 :=
  mass_block_step (off:=80) (len:=13) (v:=875221) (w:=51273) l6P80 (by decide +kernel)

private theorem l6 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,826⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.976 6.72 0.0734 0.988 8 128 93 926494 (by decide +kernel) (by decide +kernel) l6P93
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l7R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ 0.98).row

private theorem l7P16 : massPrefix l7R 0.98 6.84 32 16 ≤ 798895 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=798895) (by decide +kernel) (by decide +kernel)

private theorem l7P27 : massPrefix l7R 0.98 6.84 32 27 ≤ 908923 :=
  mass_block_step (off:=16) (len:=11) (v:=798895) (w:=110028) l7P16 (by decide +kernel)

private theorem l7 : MassCovered ⟨⟨0.18,0.2⟩,⟨826,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.98 6.84 0.091 0.988 8 32 27 908923 (by decide +kernel) (by decide +kernel) l7P27
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s3 : MassCovered ⟨⟨0.18,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .degree 826 l6 l7

private theorem s4 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.239583⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.18 s2 s3

private abbrev l8R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨0.239583,0.3125⟩,⟨0.0009,0.03⟩⟩ 0.975).row

private theorem l8P16 : massPrefix l8R 0.975 6.72 32 16 ≤ 722333 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=722333) (by decide +kernel) (by decide +kernel)

private theorem l8P28 : massPrefix l8R 0.975 6.72 32 28 ≤ 883725 :=
  mass_block_step (off:=16) (len:=12) (v:=722333) (w:=161392) l8P16 (by decide +kernel)

private theorem l8 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨0.239583,0.3125⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.975 6.72 0.1162 0.984 8 32 28 883725 (by decide +kernel) (by decide +kernel) l8P28
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s5 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s4 l8

theorem FifthMassRootC007 : MassCovered ⟨⟨0.16,0.2⟩,⟨650.5,1001⟩,⟨(1/6),0.3125⟩,⟨0.0009,0.03⟩⟩ := s5


end Borcea.InnerRadial
