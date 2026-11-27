import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l0R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ 0.942).row

private theorem l0P16 : massPrefix l0R 0.942 9.81 256 16 ≤ 74586 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=74586) (by decide +kernel) (by decide +kernel)

private theorem l0P32 : massPrefix l0R 0.942 9.81 256 32 ≤ 205719 :=
  mass_block_step (off:=16) (len:=16) (v:=74586) (w:=131133) l0P16 (by decide +kernel)

private theorem l0P48 : massPrefix l0R 0.942 9.81 256 48 ≤ 334923 :=
  mass_block_step (off:=32) (len:=16) (v:=205719) (w:=129204) l0P32 (by decide +kernel)

private theorem l0P64 : massPrefix l0R 0.942 9.81 256 64 ≤ 459246 :=
  mass_block_step (off:=48) (len:=16) (v:=334923) (w:=124323) l0P48 (by decide +kernel)

private theorem l0P80 : massPrefix l0R 0.942 9.81 256 80 ≤ 578982 :=
  mass_block_step (off:=64) (len:=16) (v:=459246) (w:=119736) l0P64 (by decide +kernel)

private theorem l0P96 : massPrefix l0R 0.942 9.81 256 96 ≤ 691747 :=
  mass_block_step (off:=80) (len:=16) (v:=578982) (w:=112765) l0P80 (by decide +kernel)

private theorem l0P112 : massPrefix l0R 0.942 9.81 256 112 ≤ 783671 :=
  mass_block_step (off:=96) (len:=16) (v:=691747) (w:=91924) l0P96 (by decide +kernel)

private theorem l0P128 : massPrefix l0R 0.942 9.81 256 128 ≤ 854034 :=
  mass_block_step (off:=112) (len:=16) (v:=783671) (w:=70363) l0P112 (by decide +kernel)

private theorem l0P144 : massPrefix l0R 0.942 9.81 256 144 ≤ 905454 :=
  mass_block_step (off:=128) (len:=16) (v:=854034) (w:=51420) l0P128 (by decide +kernel)

private theorem l0P160 : massPrefix l0R 0.942 9.81 256 160 ≤ 940671 :=
  mass_block_step (off:=144) (len:=16) (v:=905454) (w:=35217) l0P144 (by decide +kernel)

private theorem l0P176 : massPrefix l0R 0.942 9.81 256 176 ≤ 962981 :=
  mass_block_step (off:=160) (len:=16) (v:=940671) (w:=22310) l0P160 (by decide +kernel)

private theorem l0P187 : massPrefix l0R 0.942 9.81 256 187 ≤ 972660 :=
  mass_block_step (off:=176) (len:=11) (v:=962981) (w:=9679) l0P176 (by decide +kernel)

private theorem l0 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ :=
  MassCovered.row _ 0.942 9.81 0.0273 0.971 1000 256 187 972660 (by decide +kernel) (by decide +kernel) l0P187
    (.radial ⟨0,1⟩ 0.007 (by decide +kernel))

theorem CoupledTwentyC007 : MassCovered ⟨⟨0.2,0.29⟩,⟨300,650.5⟩,⟨(1/6),0.258333⟩,⟨0,0.0009⟩⟩ := l0




private abbrev l1R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.96).row

private theorem l1P16 : massPrefix l1R 0.96 6.99 32 16 ≤ 850020 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=850020) (by decide +kernel) (by decide +kernel)

private theorem l1 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.96 6.99 0.1499 0.98 8 32 16 850020 (by decide +kernel) (by decide +kernel) l1P16
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l2R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.968).row

private theorem l2P16 : massPrefix l2R 0.968 7.12 32 16 ≤ 834571 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=834571) (by decide +kernel) (by decide +kernel)

private theorem l2 : MassCovered ⟨⟨0.2,0.2225⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.968 7.12 0.1653 0.984 8 32 16 834571 (by decide +kernel) (by decide +kernel) l2P16
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l3R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.96).row

private theorem l3P16 : massPrefix l3R 0.96 7.12 64 16 ≤ 409083 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=409083) (by decide +kernel) (by decide +kernel)

private theorem l3P32 : massPrefix l3R 0.96 7.12 64 32 ≤ 817260 :=
  mass_block_step (off:=16) (len:=16) (v:=409083) (w:=408177) l3P16 (by decide +kernel)

private theorem l3P37 : massPrefix l3R 0.96 7.12 64 37 ≤ 900231 :=
  mass_block_step (off:=32) (len:=5) (v:=817260) (w:=82971) l3P32 (by decide +kernel)

private theorem l3 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.96 7.12 0.0997 0.98 8 64 37 900231 (by decide +kernel) (by decide +kernel) l3P37
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s0 : MassCovered ⟨⟨0.2,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.split _ .radius 0.2225 l2 l3

private theorem s1 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.split _ .degree 388 l1 s0

theorem CoupledTwentyC011 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ := s1




private abbrev l4R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ 0.968).row

private theorem l4P16 : massPrefix l4R 0.968 6.33 32 16 ≤ 851914 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=851914) (by decide +kernel) (by decide +kernel)

private theorem l4 : MassCovered ⟨⟨0.2,0.2225⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.968 6.33 0.148 0.984 5 32 16 851914 (by decide +kernel) (by decide +kernel) l4P16
    (.split _ _ _ (.ordinary ⟨0,0.5⟩ 0.035 (by decide +kernel)) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l5R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ 0.966).row

private theorem l5P16 : massPrefix l5R 0.966 6.33 32 16 ≤ 848087 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=848087) (by decide +kernel) (by decide +kernel)

private theorem l5P18 : massPrefix l5R 0.966 6.33 32 18 ≤ 936455 :=
  mass_block_step (off:=16) (len:=2) (v:=848087) (w:=88368) l5P16 (by decide +kernel)

private theorem l5 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.966 6.33 0.0634 0.98 5 32 18 936455 (by decide +kernel) (by decide +kernel) l5P18
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.25,0.375⟩ 0.05 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.012 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l6R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ 0.974).row

private theorem l6P16 : massPrefix l6R 0.974 6.46 32 16 ≤ 848396 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=848396) (by decide +kernel) (by decide +kernel)

private theorem l6P18 : massPrefix l6R 0.974 6.46 32 18 ≤ 916578 :=
  mass_block_step (off:=16) (len:=2) (v:=848396) (w:=68182) l6P16 (by decide +kernel)

private theorem l6 : MassCovered ⟨⟨0.2225,0.245⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.974 6.46 0.0833 0.98 5 32 18 916578 (by decide +kernel) (by decide +kernel) l6P18
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.25,0.375⟩ 0.012 (by decide +kernel)) (.radial ⟨0.375,0.5⟩ 0.009 (by decide +kernel)))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s2 : MassCovered ⟨⟨0.2225,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.split _ .degree 388 l5 l6

private theorem s3 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.2225 l4 s2

theorem CoupledTwentyC012 : MassCovered ⟨⟨0.2,0.245⟩,⟨300,475.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ := s3




private abbrev l7R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ 0.968).row

private theorem l7P16 : massPrefix l7R 0.968 7.22 128 16 ≤ 162811 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=162811) (by decide +kernel) (by decide +kernel)

private theorem l7P32 : massPrefix l7R 0.968 7.22 128 32 ≤ 412052 :=
  mass_block_step (off:=16) (len:=16) (v:=162811) (w:=249241) l7P16 (by decide +kernel)

private theorem l7P48 : massPrefix l7R 0.968 7.22 128 48 ≤ 635988 :=
  mass_block_step (off:=32) (len:=16) (v:=412052) (w:=223936) l7P32 (by decide +kernel)

private theorem l7P64 : massPrefix l7R 0.968 7.22 128 64 ≤ 806171 :=
  mass_block_step (off:=48) (len:=16) (v:=635988) (w:=170183) l7P48 (by decide +kernel)

private theorem l7P80 : massPrefix l7R 0.968 7.22 128 80 ≤ 919568 :=
  mass_block_step (off:=64) (len:=16) (v:=806171) (w:=113397) l7P64 (by decide +kernel)

private theorem l7P84 : massPrefix l7R 0.968 7.22 128 84 ≤ 938569 :=
  mass_block_step (off:=80) (len:=4) (v:=919568) (w:=19001) l7P80 (by decide +kernel)

private theorem l7 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.01545⟩⟩ :=
  MassCovered.row _ 0.968 7.22 0.0613 0.984 8 128 84 938569 (by decide +kernel) (by decide +kernel) l7P84
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private abbrev l8R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ 0.978).row

private theorem l8P16 : massPrefix l8R 0.978 6.56 64 16 ≤ 421742 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=421742) (by decide +kernel) (by decide +kernel)

private theorem l8P32 : massPrefix l8R 0.978 6.56 64 32 ≤ 821129 :=
  mass_block_step (off:=16) (len:=16) (v:=421742) (w:=399387) l8P16 (by decide +kernel)

private theorem l8P37 : massPrefix l8R 0.978 6.56 64 37 ≤ 900276 :=
  mass_block_step (off:=32) (len:=5) (v:=821129) (w:=79147) l8P32 (by decide +kernel)

private theorem l8 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.01545,0.03⟩⟩ :=
  MassCovered.row _ 0.978 6.56 0.0996 0.984 5 64 37 900276 (by decide +kernel) (by decide +kernel) l8P37
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.05 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s4 : MassCovered ⟨⟨0.2,0.2225⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .det 0.01545 l7 l8

private abbrev l9R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ 0.966).row

private theorem l9P16 : massPrefix l9R 0.966 6.56 128 16 ≤ 181024 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=181024) (by decide +kernel) (by decide +kernel)

private theorem l9P32 : massPrefix l9R 0.966 6.56 128 32 ≤ 433327 :=
  mass_block_step (off:=16) (len:=16) (v:=181024) (w:=252303) l9P16 (by decide +kernel)

private theorem l9P48 : massPrefix l9R 0.966 6.56 128 48 ≤ 646503 :=
  mass_block_step (off:=32) (len:=16) (v:=433327) (w:=213176) l9P32 (by decide +kernel)

private theorem l9P64 : massPrefix l9R 0.966 6.56 128 64 ≤ 788172 :=
  mass_block_step (off:=48) (len:=16) (v:=646503) (w:=141669) l9P48 (by decide +kernel)

private theorem l9P80 : massPrefix l9R 0.966 6.56 128 80 ≤ 875919 :=
  mass_block_step (off:=64) (len:=16) (v:=788172) (w:=87747) l9P64 (by decide +kernel)

private theorem l9P96 : massPrefix l9R 0.966 6.56 128 96 ≤ 933335 :=
  mass_block_step (off:=80) (len:=16) (v:=875919) (w:=57416) l9P80 (by decide +kernel)

private theorem l9P102 : massPrefix l9R 0.966 6.56 128 102 ≤ 949683 :=
  mass_block_step (off:=96) (len:=6) (v:=933335) (w:=16348) l9P96 (by decide +kernel)

private theorem l9 : MassCovered ⟨⟨0.2225,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.row _ 0.966 6.56 0.0502 0.98 8 128 102 949683 (by decide +kernel) (by decide +kernel) l9P102
    (.ordinary ⟨0,1⟩ 0.035 (by decide +kernel))

private theorem s5 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ :=
  MassCovered.split _ .radius 0.2225 s4 l9

theorem CoupledTwentyC013 : MassCovered ⟨⟨0.2,0.245⟩,⟨475.5,650.5⟩,⟨(1/6),0.258333⟩,⟨0.0009,0.03⟩⟩ := s5


end Borcea.InnerRadial
