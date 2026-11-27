import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l69R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.17⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l69P16 : massPrefix l69R 0.996 3.16 256 16 ≤ 32308 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=32308) (by decide +kernel) (by decide +kernel)

private theorem l69P32 : massPrefix l69R 0.996 3.16 256 32 ≤ 112388 :=
  mass_block_step (off:=16) (len:=16) (v:=32308) (w:=80080) l69P16 (by decide +kernel)

private theorem l69P48 : massPrefix l69R 0.996 3.16 256 48 ≤ 218617 :=
  mass_block_step (off:=32) (len:=16) (v:=112388) (w:=106229) l69P32 (by decide +kernel)

private theorem l69P64 : massPrefix l69R 0.996 3.16 256 64 ≤ 334222 :=
  mass_block_step (off:=48) (len:=16) (v:=218617) (w:=115605) l69P48 (by decide +kernel)

private theorem l69P80 : massPrefix l69R 0.996 3.16 256 80 ≤ 447686 :=
  mass_block_step (off:=64) (len:=16) (v:=334222) (w:=113464) l69P64 (by decide +kernel)

private theorem l69P96 : massPrefix l69R 0.996 3.16 256 96 ≤ 555763 :=
  mass_block_step (off:=80) (len:=16) (v:=447686) (w:=108077) l69P80 (by decide +kernel)

private theorem l69P112 : massPrefix l69R 0.996 3.16 256 112 ≤ 655451 :=
  mass_block_step (off:=96) (len:=16) (v:=555763) (w:=99688) l69P96 (by decide +kernel)

private theorem l69P128 : massPrefix l69R 0.996 3.16 256 128 ≤ 743454 :=
  mass_block_step (off:=112) (len:=16) (v:=655451) (w:=88003) l69P112 (by decide +kernel)

private theorem l69P144 : massPrefix l69R 0.996 3.16 256 144 ≤ 820837 :=
  mass_block_step (off:=128) (len:=16) (v:=743454) (w:=77383) l69P128 (by decide +kernel)

private theorem l69P158 : massPrefix l69R 0.996 3.16 256 158 ≤ 881496 :=
  mass_block_step (off:=144) (len:=14) (v:=820837) (w:=60659) l69P144 (by decide +kernel)

private theorem l69 : MassCovered ⟨⟨0.16,0.17⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.1184 0.991 1 256 158 881496 (by decide +kernel) (by decide +kernel) l69P158
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l70R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.17,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l70P16 : massPrefix l70R 0.996 3.16 128 16 ≤ 123089 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=123089) (by decide +kernel) (by decide +kernel)

private theorem l70P32 : massPrefix l70R 0.996 3.16 128 32 ≤ 354775 :=
  mass_block_step (off:=16) (len:=16) (v:=123089) (w:=231686) l70P16 (by decide +kernel)

private theorem l70P48 : massPrefix l70R 0.996 3.16 128 48 ≤ 577479 :=
  mass_block_step (off:=32) (len:=16) (v:=354775) (w:=222704) l70P32 (by decide +kernel)

private theorem l70P64 : massPrefix l70R 0.996 3.16 128 64 ≤ 756552 :=
  mass_block_step (off:=48) (len:=16) (v:=577479) (w:=179073) l70P48 (by decide +kernel)

private theorem l70P80 : massPrefix l70R 0.996 3.16 128 80 ≤ 887355 :=
  mass_block_step (off:=64) (len:=16) (v:=756552) (w:=130803) l70P64 (by decide +kernel)

private theorem l70P82 : massPrefix l70R 0.996 3.16 128 82 ≤ 901057 :=
  mass_block_step (off:=80) (len:=2) (v:=887355) (w:=13702) l70P80 (by decide +kernel)

private theorem l70 : MassCovered ⟨⟨0.17,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.0988 0.99 1 128 82 901057 (by decide +kernel) (by decide +kernel) l70P82
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s45 : MassCovered ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.17 l69 l70

private abbrev l71R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l71P16 : massPrefix l71R 0.996 3.16 256 16 ≤ 33800 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=33800) (by decide +kernel) (by decide +kernel)

private theorem l71P32 : massPrefix l71R 0.996 3.16 256 32 ≤ 110819 :=
  mass_block_step (off:=16) (len:=16) (v:=33800) (w:=77019) l71P16 (by decide +kernel)

private theorem l71P48 : massPrefix l71R 0.996 3.16 256 48 ≤ 205752 :=
  mass_block_step (off:=32) (len:=16) (v:=110819) (w:=94933) l71P32 (by decide +kernel)

private theorem l71P64 : massPrefix l71R 0.996 3.16 256 64 ≤ 304287 :=
  mass_block_step (off:=48) (len:=16) (v:=205752) (w:=98535) l71P48 (by decide +kernel)

private theorem l71P80 : massPrefix l71R 0.996 3.16 256 80 ≤ 402786 :=
  mass_block_step (off:=64) (len:=16) (v:=304287) (w:=98499) l71P64 (by decide +kernel)

private theorem l71P96 : massPrefix l71R 0.996 3.16 256 96 ≤ 499931 :=
  mass_block_step (off:=80) (len:=16) (v:=402786) (w:=97145) l71P80 (by decide +kernel)

private theorem l71P112 : massPrefix l71R 0.996 3.16 256 112 ≤ 592616 :=
  mass_block_step (off:=96) (len:=16) (v:=499931) (w:=92685) l71P96 (by decide +kernel)

private theorem l71P128 : massPrefix l71R 0.996 3.16 256 128 ≤ 678628 :=
  mass_block_step (off:=112) (len:=16) (v:=592616) (w:=86012) l71P112 (by decide +kernel)

private theorem l71P144 : massPrefix l71R 0.996 3.16 256 144 ≤ 759513 :=
  mass_block_step (off:=128) (len:=16) (v:=678628) (w:=80885) l71P128 (by decide +kernel)

private theorem l71P160 : massPrefix l71R 0.996 3.16 256 160 ≤ 837613 :=
  mass_block_step (off:=144) (len:=16) (v:=759513) (w:=78100) l71P144 (by decide +kernel)

private theorem l71P166 : massPrefix l71R 0.996 3.16 256 166 ≤ 866185 :=
  mass_block_step (off:=160) (len:=6) (v:=837613) (w:=28572) l71P160 (by decide +kernel)

private theorem l71 : MassCovered ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨0.239583,0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.1337 0.987 1 256 166 866185 (by decide +kernel) (by decide +kernel) l71P166
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.15 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s46 : MassCovered ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.239583 s45 l71

theorem FifthMassRootC052 : MassCovered ⟨⟨0.16,0.18⟩,⟨563,650.5⟩,⟨(1/6),0.3125⟩,⟨0.515,1⟩⟩ := s46




private abbrev l72R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨475.5,519.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l72P16 : massPrefix l72R 0.995 3.07 64 16 ≤ 342531 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=342531) (by decide +kernel) (by decide +kernel)

private theorem l72P32 : massPrefix l72R 0.995 3.07 64 32 ≤ 759787 :=
  mass_block_step (off:=16) (len:=16) (v:=342531) (w:=417256) l72P16 (by decide +kernel)

private theorem l72P39 : massPrefix l72R 0.995 3.07 64 39 ≤ 886639 :=
  mass_block_step (off:=32) (len:=7) (v:=759787) (w:=126852) l72P32 (by decide +kernel)

private theorem l72 : MassCovered ⟨⟨0.18,0.19⟩,⟨475.5,519.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.1133 0.989 1 64 39 886639 (by decide +kernel) (by decide +kernel) l72P39
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l73R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.19⟩,⟨519.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l73P16 : massPrefix l73R 0.996 3.12 64 16 ≤ 355727 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=355727) (by decide +kernel) (by decide +kernel)

private theorem l73P32 : massPrefix l73R 0.996 3.12 64 32 ≤ 762447 :=
  mass_block_step (off:=16) (len:=16) (v:=355727) (w:=406720) l73P16 (by decide +kernel)

private theorem l73P40 : massPrefix l73R 0.996 3.12 64 40 ≤ 891430 :=
  mass_block_step (off:=32) (len:=8) (v:=762447) (w:=128983) l73P32 (by decide +kernel)

private theorem l73 : MassCovered ⟨⟨0.18,0.19⟩,⟨519.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.12 0.1085 0.989 1 64 40 891430 (by decide +kernel) (by decide +kernel) l73P40
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s47 : MassCovered ⟨⟨0.18,0.19⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 519.5 l72 l73

private abbrev l74R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.19,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l74P16 : massPrefix l74R 0.995 3.07 128 16 ≤ 129099 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=129099) (by decide +kernel) (by decide +kernel)

private theorem l74P32 : massPrefix l74R 0.995 3.07 128 32 ≤ 365369 :=
  mass_block_step (off:=16) (len:=16) (v:=129099) (w:=236270) l74P16 (by decide +kernel)

private theorem l74P48 : massPrefix l74R 0.995 3.07 128 48 ≤ 588593 :=
  mass_block_step (off:=32) (len:=16) (v:=365369) (w:=223224) l74P32 (by decide +kernel)

private theorem l74P64 : massPrefix l74R 0.995 3.07 128 64 ≤ 764045 :=
  mass_block_step (off:=48) (len:=16) (v:=588593) (w:=175452) l74P48 (by decide +kernel)

private theorem l74P80 : massPrefix l74R 0.995 3.07 128 80 ≤ 889147 :=
  mass_block_step (off:=64) (len:=16) (v:=764045) (w:=125102) l74P64 (by decide +kernel)

private theorem l74P85 : massPrefix l74R 0.995 3.07 128 85 ≤ 920417 :=
  mass_block_step (off:=80) (len:=5) (v:=889147) (w:=31270) l74P80 (by decide +kernel)

private theorem l74 : MassCovered ⟨⟨0.19,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.0795 0.988 1 128 85 920417 (by decide +kernel) (by decide +kernel) l74P85
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s48 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,563⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.19 s47 l74

private abbrev l75R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ 0.996).row

private theorem l75P16 : massPrefix l75R 0.996 3.16 128 16 ≤ 142382 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=142382) (by decide +kernel) (by decide +kernel)

private theorem l75P32 : massPrefix l75R 0.996 3.16 128 32 ≤ 384703 :=
  mass_block_step (off:=16) (len:=16) (v:=142382) (w:=242321) l75P16 (by decide +kernel)

private theorem l75P48 : massPrefix l75R 0.996 3.16 128 48 ≤ 605917 :=
  mass_block_step (off:=32) (len:=16) (v:=384703) (w:=221214) l75P32 (by decide +kernel)

private theorem l75P64 : massPrefix l75R 0.996 3.16 128 64 ≤ 773687 :=
  mass_block_step (off:=48) (len:=16) (v:=605917) (w:=167770) l75P48 (by decide +kernel)

private theorem l75P80 : massPrefix l75R 0.996 3.16 128 80 ≤ 888781 :=
  mass_block_step (off:=64) (len:=16) (v:=773687) (w:=115094) l75P64 (by decide +kernel)

private theorem l75P89 : massPrefix l75R 0.996 3.16 128 89 ≤ 936884 :=
  mass_block_step (off:=80) (len:=9) (v:=888781) (w:=48103) l75P80 (by decide +kernel)

private theorem l75 : MassCovered ⟨⟨0.18,0.2⟩,⟨563,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.996 3.16 0.063 0.988 1 128 89 936884 (by decide +kernel) (by decide +kernel) l75P89
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s49 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 563 s48 l75

theorem FifthMassRootC054 : MassCovered ⟨⟨0.18,0.2⟩,⟨475.5,650.5⟩,⟨(1/6),0.239583⟩,⟨0.515,1⟩⟩ := s49


end Borcea.InnerRadial
