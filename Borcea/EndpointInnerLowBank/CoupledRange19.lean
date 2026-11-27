import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l216R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l216P16 : massPrefix l216R 0.993 2.84 32 16 ≤ 583520 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=583520) (by decide +kernel) (by decide +kernel)

private theorem l216P23 : massPrefix l216R 0.993 2.84 32 23 ≤ 838734 :=
  mass_block_step (off:=16) (len:=7) (v:=583520) (w:=255214) l216P16 (by decide +kernel)

private theorem l216 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.35,0.395833⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1612 0.957 1 32 23 838734 (by decide +kernel) (by decide +kernel) l216P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l217R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.395833,0.441666⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l217P16 : massPrefix l217R 0.993 2.84 64 16 ≤ 252930 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=252930) (by decide +kernel) (by decide +kernel)

private theorem l217P32 : massPrefix l217R 0.993 2.84 64 32 ≤ 509423 :=
  mass_block_step (off:=16) (len:=16) (v:=252930) (w:=256493) l217P16 (by decide +kernel)

private theorem l217P48 : massPrefix l217R 0.993 2.84 64 48 ≤ 820725 :=
  mass_block_step (off:=32) (len:=16) (v:=509423) (w:=311302) l217P32 (by decide +kernel)

private theorem l217 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.395833,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1792 0.953 1 64 48 820725 (by decide +kernel) (by decide +kernel) l217P48
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s145 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.395833 l216 l217

private abbrev l218R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l218P12 : massPrefix l218R 0.994 2.97 16 12 ≤ 854675 :=
  mass_block_step (off:=0) (len:=12) (v:=0) (w:=854675) (by decide +kernel) (by decide +kernel)

private theorem l218 : MassCovered ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.97 0.1452 0.953 1 16 12 854675 (by decide +kernel) (by decide +kernel) l218P12
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s146 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 388 s145 l218

theorem CoupledTwentyC147 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,475.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ := s146




private abbrev l219R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l219P16 : massPrefix l219R 0.993 2.84 128 16 ≤ 99864 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=99864) (by decide +kernel) (by decide +kernel)

private theorem l219P32 : massPrefix l219R 0.993 2.84 128 32 ≤ 228316 :=
  mass_block_step (off:=16) (len:=16) (v:=99864) (w:=128452) l219P16 (by decide +kernel)

private theorem l219P48 : massPrefix l219R 0.993 2.84 128 48 ≤ 354036 :=
  mass_block_step (off:=32) (len:=16) (v:=228316) (w:=125720) l219P32 (by decide +kernel)

private theorem l219P64 : massPrefix l219R 0.993 2.84 128 64 ≤ 474911 :=
  mass_block_step (off:=48) (len:=16) (v:=354036) (w:=120875) l219P48 (by decide +kernel)

private theorem l219P80 : massPrefix l219R 0.993 2.84 128 80 ≤ 596319 :=
  mass_block_step (off:=64) (len:=16) (v:=474911) (w:=121408) l219P64 (by decide +kernel)

private theorem l219P96 : massPrefix l219R 0.993 2.84 128 96 ≤ 723910 :=
  mass_block_step (off:=80) (len:=16) (v:=596319) (w:=127591) l219P80 (by decide +kernel)

private theorem l219P105 : massPrefix l219R 0.993 2.84 128 105 ≤ 800638 :=
  mass_block_step (off:=96) (len:=9) (v:=723910) (w:=76728) l219P96 (by decide +kernel)

private theorem l219 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1993 0.953 1 128 105 800638 (by decide +kernel) (by decide +kernel) l219P105
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l220R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l220P16 : massPrefix l220R 0.993 2.84 64 16 ≤ 235827 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=235827) (by decide +kernel) (by decide +kernel)

private theorem l220P32 : massPrefix l220R 0.993 2.84 64 32 ≤ 471316 :=
  mass_block_step (off:=16) (len:=16) (v:=235827) (w:=235489) l220P16 (by decide +kernel)

private theorem l220P48 : massPrefix l220R 0.993 2.84 64 48 ≤ 732475 :=
  mass_block_step (off:=32) (len:=16) (v:=471316) (w:=261159) l220P32 (by decide +kernel)

private theorem l220P53 : massPrefix l220R 0.993 2.84 64 53 ≤ 829820 :=
  mass_block_step (off:=48) (len:=5) (v:=732475) (w:=97345) l220P48 (by decide +kernel)

private theorem l220 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.1701 0.944 1 64 53 829820 (by decide +kernel) (by decide +kernel) l220P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s147 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.2675 l219 l220

theorem CoupledTwentyC148 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,475.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ := s147




private abbrev l221R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l221P16 : massPrefix l221R 0.995 3.07 32 16 ≤ 510451 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=510451) (by decide +kernel) (by decide +kernel)

private theorem l221P25 : massPrefix l221R 0.995 3.07 32 25 ≤ 799885 :=
  mass_block_step (off:=16) (len:=9) (v:=510451) (w:=289434) l221P16 (by decide +kernel)

private theorem l221 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.35,0.441666⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2 0.953 1 32 25 799885 (by decide +kernel) (by decide +kernel) l221P25
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.024 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.019 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.015 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l222R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ 0.995).row

private theorem l222P16 : massPrefix l222R 0.995 3.07 32 16 ≤ 409646 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=409646) (by decide +kernel) (by decide +kernel)

private theorem l222P27 : massPrefix l222R 0.995 3.07 32 27 ≤ 734241 :=
  mass_block_step (off:=16) (len:=11) (v:=409646) (w:=324595) l222P16 (by decide +kernel)

private theorem l222 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.441666,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.995 3.07 0.2657 0.944 1 32 27 734241 (by decide +kernel) (by decide +kernel) l222P27
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.019 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s148 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.441666 l221 l222

theorem CoupledTwentyC149 : MassCovered ⟨⟨0.245,0.29⟩,⟨475.5,650.5⟩,⟨0.35,0.533333⟩,⟨0.515,1⟩⟩ := s148




private abbrev l223R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.2225⟩,⟨650.5,826⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l223P16 : massPrefix l223R 0.987 3.23 64 16 ≤ 275380 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=275380) (by decide +kernel) (by decide +kernel)

private theorem l223P32 : massPrefix l223R 0.987 3.23 64 32 ≤ 485978 :=
  mass_block_step (off:=16) (len:=16) (v:=275380) (w:=210598) l223P16 (by decide +kernel)

private theorem l223P48 : massPrefix l223R 0.987 3.23 64 48 ≤ 723574 :=
  mass_block_step (off:=32) (len:=16) (v:=485978) (w:=237596) l223P32 (by decide +kernel)

private theorem l223P53 : massPrefix l223R 0.987 3.23 64 53 ≤ 807671 :=
  mass_block_step (off:=48) (len:=5) (v:=723574) (w:=84097) l223P48 (by decide +kernel)

private theorem l223 : MassCovered ⟨⟨0.2,0.2225⟩,⟨650.5,826⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.1922 0.968 4 64 53 807671 (by decide +kernel) (by decide +kernel) l223P53
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.05 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l224R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2225,0.245⟩,⟨650.5,826⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l224P16 : massPrefix l224R 0.987 3.23 32 16 ≤ 452219 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=452219) (by decide +kernel) (by decide +kernel)

private theorem l224P27 : massPrefix l224R 0.987 3.23 32 27 ≤ 794964 :=
  mass_block_step (off:=16) (len:=11) (v:=452219) (w:=342745) l224P16 (by decide +kernel)

private theorem l224 : MassCovered ⟨⟨0.2225,0.245⟩,⟨650.5,826⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.2049 0.961 4 32 27 794964 (by decide +kernel) (by decide +kernel) l224P27
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.05 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.012 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s149 : MassCovered ⟨⟨0.2,0.245⟩,⟨650.5,826⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .radius 0.2225 l223 l224

private abbrev l225R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2,0.245⟩,⟨826,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ 0.99).row

private theorem l225P16 : massPrefix l225R 0.99 3.35 32 16 ≤ 449548 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=449548) (by decide +kernel) (by decide +kernel)

private theorem l225P28 : massPrefix l225R 0.99 3.35 32 28 ≤ 809893 :=
  mass_block_step (off:=16) (len:=12) (v:=449548) (w:=360345) l225P16 (by decide +kernel)

private theorem l225 : MassCovered ⟨⟨0.2,0.245⟩,⟨826,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.99 3.35 0.19 0.961 4 32 28 809893 (by decide +kernel) (by decide +kernel) l225P28
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.035 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s150 : MassCovered ⟨⟨0.2,0.245⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .degree 826 s149 l225

private abbrev l226R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.29⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ 0.987).row

private theorem l226P16 : massPrefix l226R 0.987 3.23 128 16 ≤ 136178 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=136178) (by decide +kernel) (by decide +kernel)

private theorem l226P32 : massPrefix l226R 0.987 3.23 128 32 ≤ 246047 :=
  mass_block_step (off:=16) (len:=16) (v:=136178) (w:=109869) l226P16 (by decide +kernel)

private theorem l226P48 : massPrefix l226R 0.987 3.23 128 48 ≤ 309534 :=
  mass_block_step (off:=32) (len:=16) (v:=246047) (w:=63487) l226P32 (by decide +kernel)

private theorem l226P64 : massPrefix l226R 0.987 3.23 128 64 ≤ 348994 :=
  mass_block_step (off:=48) (len:=16) (v:=309534) (w:=39460) l226P48 (by decide +kernel)

private theorem l226P80 : massPrefix l226R 0.987 3.23 128 80 ≤ 402420 :=
  mass_block_step (off:=64) (len:=16) (v:=348994) (w:=53426) l226P64 (by decide +kernel)

private theorem l226P96 : massPrefix l226R 0.987 3.23 128 96 ≤ 532845 :=
  mass_block_step (off:=80) (len:=16) (v:=402420) (w:=130425) l226P80 (by decide +kernel)

private theorem l226P112 : massPrefix l226R 0.987 3.23 128 112 ≤ 708832 :=
  mass_block_step (off:=96) (len:=16) (v:=532845) (w:=175987) l226P96 (by decide +kernel)

private theorem l226P114 : massPrefix l226R 0.987 3.23 128 114 ≤ 735392 :=
  mass_block_step (off:=112) (len:=2) (v:=708832) (w:=26560) l226P112 (by decide +kernel)

private theorem l226 : MassCovered ⟨⟨0.245,0.29⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.row _ 0.987 3.23 0.2645 0.944 4 128 114 735392 (by decide +kernel) (by decide +kernel) l226P114
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.035 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.015 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.009 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.007 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s151 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ :=
  MassCovered.split _ .radius 0.245 s150 l226

theorem CoupledTwentyC150 : MassCovered ⟨⟨0.2,0.29⟩,⟨650.5,1001⟩,⟨0.35,0.533333⟩,⟨0.03,1⟩⟩ := s151


end Borcea.InnerRadial
