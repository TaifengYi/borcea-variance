import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l146R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l146P16 : massPrefix l146R 0.973 4.72 64 16 ≤ 329671 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=329671) (by decide +kernel) (by decide +kernel)

private theorem l146P32 : massPrefix l146R 0.973 4.72 64 32 ≤ 696179 :=
  mass_block_step (off:=16) (len:=16) (v:=329671) (w:=366508) l146P16 (by decide +kernel)

private theorem l146P42 : massPrefix l146R 0.973 4.72 64 42 ≤ 884795 :=
  mass_block_step (off:=32) (len:=10) (v:=696179) (w:=188616) l146P32 (by decide +kernel)

private theorem l146 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.1151 0.968 4 64 42 884795 (by decide +kernel) (by decide +kernel) l146P42
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l147R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l147P16 : massPrefix l147R 0.986 4.14 64 16 ≤ 329346 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=329346) (by decide +kernel) (by decide +kernel)

private theorem l147P32 : massPrefix l147R 0.986 4.14 64 32 ≤ 692189 :=
  mass_block_step (off:=16) (len:=16) (v:=329346) (w:=362843) l147P16 (by decide +kernel)

private theorem l147P43 : massPrefix l147R 0.986 4.14 64 43 ≤ 901622 :=
  mass_block_step (off:=32) (len:=11) (v:=692189) (w:=209433) l147P32 (by decide +kernel)

private theorem l147 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.0983 0.968 2 64 43 901622 (by decide +kernel) (by decide +kernel) l147P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s99 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l146 l147

private abbrev l148R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l148P16 : massPrefix l148R 0.973 4.72 64 16 ≤ 341652 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=341652) (by decide +kernel) (by decide +kernel)

private theorem l148P32 : massPrefix l148R 0.973 4.72 64 32 ≤ 676853 :=
  mass_block_step (off:=16) (len:=16) (v:=341652) (w:=335201) l148P16 (by decide +kernel)

private theorem l148P43 : massPrefix l148R 0.973 4.72 64 43 ≤ 853809 :=
  mass_block_step (off:=32) (len:=11) (v:=676853) (w:=176956) l148P32 (by decide +kernel)

private theorem l148 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.1461 0.962 4 64 43 853809 (by decide +kernel) (by decide +kernel) l148P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.split _ _ _ (.ordinary ⟨0.125,0.1875⟩ 0.075 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l149R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l149P16 : massPrefix l149R 0.986 4.14 32 16 ≤ 704286 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=704286) (by decide +kernel) (by decide +kernel)

private theorem l149P22 : massPrefix l149R 0.986 4.14 32 22 ≤ 895650 :=
  mass_block_step (off:=16) (len:=6) (v:=704286) (w:=191364) l149P16 (by decide +kernel)

private theorem l149 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.1043 0.962 2 32 22 895650 (by decide +kernel) (by decide +kernel) l149P22
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s100 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 l148 l149

private theorem s101 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .radius 0.2675 s99 s100

theorem CoupledTwentyC102 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.03,0.2725⟩⟩ := s101




private abbrev l150R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l150P16 : massPrefix l150R 0.986 3.5 256 16 ≤ 41188 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=41188) (by decide +kernel) (by decide +kernel)

private theorem l150P32 : massPrefix l150R 0.986 3.5 256 32 ≤ 125988 :=
  mass_block_step (off:=16) (len:=16) (v:=41188) (w:=84800) l150P16 (by decide +kernel)

private theorem l150P48 : massPrefix l150R 0.986 3.5 256 48 ≤ 221063 :=
  mass_block_step (off:=32) (len:=16) (v:=125988) (w:=95075) l150P32 (by decide +kernel)

private theorem l150P64 : massPrefix l150R 0.986 3.5 256 64 ≤ 317763 :=
  mass_block_step (off:=48) (len:=16) (v:=221063) (w:=96700) l150P48 (by decide +kernel)

private theorem l150P80 : massPrefix l150R 0.986 3.5 256 80 ≤ 414421 :=
  mass_block_step (off:=64) (len:=16) (v:=317763) (w:=96658) l150P64 (by decide +kernel)

private theorem l150P96 : massPrefix l150R 0.986 3.5 256 96 ≤ 507155 :=
  mass_block_step (off:=80) (len:=16) (v:=414421) (w:=92734) l150P80 (by decide +kernel)

private theorem l150P112 : massPrefix l150R 0.986 3.5 256 112 ≤ 593435 :=
  mass_block_step (off:=96) (len:=16) (v:=507155) (w:=86280) l150P96 (by decide +kernel)

private theorem l150P128 : massPrefix l150R 0.986 3.5 256 128 ≤ 671969 :=
  mass_block_step (off:=112) (len:=16) (v:=593435) (w:=78534) l150P112 (by decide +kernel)

private theorem l150P144 : massPrefix l150R 0.986 3.5 256 144 ≤ 746762 :=
  mass_block_step (off:=128) (len:=16) (v:=671969) (w:=74793) l150P128 (by decide +kernel)

private theorem l150P160 : massPrefix l150R 0.986 3.5 256 160 ≤ 821747 :=
  mass_block_step (off:=144) (len:=16) (v:=746762) (w:=74985) l150P144 (by decide +kernel)

private theorem l150P176 : massPrefix l150R 0.986 3.5 256 176 ≤ 897935 :=
  mass_block_step (off:=160) (len:=16) (v:=821747) (w:=76188) l150P160 (by decide +kernel)

private theorem l150 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.102 0.968 2 256 176 897935 (by decide +kernel) (by decide +kernel) l150P176
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l151R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l151P16 : massPrefix l151R 0.986 3.5 32 16 ≤ 704286 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=704286) (by decide +kernel) (by decide +kernel)

private theorem l151P23 : massPrefix l151R 0.986 3.5 32 23 ≤ 927968 :=
  mass_block_step (off:=16) (len:=7) (v:=704286) (w:=223682) l151P16 (by decide +kernel)

private theorem l151 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.0719 0.962 2 32 23 927968 (by decide +kernel) (by decide +kernel) l151P23
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s102 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.2675 l150 l151

theorem CoupledTwentyC103 : MassCovered ⟨⟨0.245,0.29⟩,⟨300,388⟩,⟨0.258333,0.35⟩,⟨0.2725,0.515⟩⟩ := s102




private abbrev l152R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ 0.979).row

private theorem l152P16 : massPrefix l152R 0.979 3.63 64 16 ≤ 341655 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=341655) (by decide +kernel) (by decide +kernel)

private theorem l152P32 : massPrefix l152R 0.979 3.63 64 32 ≤ 647020 :=
  mass_block_step (off:=16) (len:=16) (v:=341655) (w:=305365) l152P16 (by decide +kernel)

private theorem l152P48 : massPrefix l152R 0.979 3.63 64 48 ≤ 857499 :=
  mass_block_step (off:=32) (len:=16) (v:=647020) (w:=210479) l152P32 (by decide +kernel)

private theorem l152P49 : massPrefix l152R 0.979 3.63 64 49 ≤ 871030 :=
  mass_block_step (off:=48) (len:=1) (v:=857499) (w:=13531) l152P48 (by decide +kernel)

private theorem l152 : MassCovered ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.979 3.63 0.1289 0.968 4 64 49 871030 (by decide +kernel) (by decide +kernel) l152P49
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.split _ _ _ (.radial ⟨0.125,0.1875⟩ 0.019 (by decide +kernel)) (.radial ⟨0.1875,0.25⟩ 0.019 (by decide +kernel)))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l153R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ 0.979).row

private theorem l153P16 : massPrefix l153R 0.979 3.63 32 16 ≤ 643745 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=643745) (by decide +kernel) (by decide +kernel)

private theorem l153P26 : massPrefix l153R 0.979 3.63 32 26 ≤ 846625 :=
  mass_block_step (off:=16) (len:=10) (v:=643745) (w:=202880) l153P16 (by decide +kernel)

private theorem l153 : MassCovered ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.979 3.63 0.1533 0.962 4 32 26 846625 (by decide +kernel) (by decide +kernel) l153P26
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.075 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s103 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.2675 l152 l153

theorem CoupledTwentyC104 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨0.258333,0.35⟩,⟨0.03,0.515⟩⟩ := s103




private abbrev l154R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.25625⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l154P16 : massPrefix l154R 0.993 2.84 128 16 ≤ 129634 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=129634) (by decide +kernel) (by decide +kernel)

private theorem l154P32 : massPrefix l154R 0.993 2.84 128 32 ≤ 368875 :=
  mass_block_step (off:=16) (len:=16) (v:=129634) (w:=239241) l154P16 (by decide +kernel)

private theorem l154P48 : massPrefix l154R 0.993 2.84 128 48 ≤ 596085 :=
  mass_block_step (off:=32) (len:=16) (v:=368875) (w:=227210) l154P32 (by decide +kernel)

private theorem l154P64 : massPrefix l154R 0.993 2.84 128 64 ≤ 773127 :=
  mass_block_step (off:=48) (len:=16) (v:=596085) (w:=177042) l154P48 (by decide +kernel)

private theorem l154P80 : massPrefix l154R 0.993 2.84 128 80 ≤ 894737 :=
  mass_block_step (off:=64) (len:=16) (v:=773127) (w:=121610) l154P64 (by decide +kernel)

private theorem l154P87 : massPrefix l154R 0.993 2.84 128 87 ≤ 933780 :=
  mass_block_step (off:=80) (len:=7) (v:=894737) (w:=39043) l154P80 (by decide +kernel)

private theorem l154 : MassCovered ⟨⟨0.245,0.25625⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.0661 0.982 1 128 87 933780 (by decide +kernel) (by decide +kernel) l154P87
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l155R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.25625,0.2675⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l155P16 : massPrefix l155R 0.993 2.84 64 16 ≤ 389139 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=389139) (by decide +kernel) (by decide +kernel)

private theorem l155P32 : massPrefix l155R 0.993 2.84 64 32 ≤ 788725 :=
  mass_block_step (off:=16) (len:=16) (v:=389139) (w:=399586) l155P16 (by decide +kernel)

private theorem l155P44 : massPrefix l155R 0.993 2.84 64 44 ≤ 938161 :=
  mass_block_step (off:=32) (len:=12) (v:=788725) (w:=149436) l155P32 (by decide +kernel)

private theorem l155 : MassCovered ⟨⟨0.25625,0.2675⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.0617 0.98 1 64 44 938161 (by decide +kernel) (by decide +kernel) l155P44
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s104 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .radius 0.25625 l154 l155

private abbrev l156R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ 0.993).row

private theorem l156P16 : massPrefix l156R 0.993 2.84 128 16 ≤ 128417 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=128417) (by decide +kernel) (by decide +kernel)

private theorem l156P32 : massPrefix l156R 0.993 2.84 128 32 ≤ 344627 :=
  mass_block_step (off:=16) (len:=16) (v:=128417) (w:=216210) l156P16 (by decide +kernel)

private theorem l156P48 : massPrefix l156R 0.993 2.84 128 48 ≤ 552844 :=
  mass_block_step (off:=32) (len:=16) (v:=344627) (w:=208217) l156P32 (by decide +kernel)

private theorem l156P64 : massPrefix l156R 0.993 2.84 128 64 ≤ 724258 :=
  mass_block_step (off:=48) (len:=16) (v:=552844) (w:=171414) l156P48 (by decide +kernel)

private theorem l156P80 : massPrefix l156R 0.993 2.84 128 80 ≤ 855354 :=
  mass_block_step (off:=64) (len:=16) (v:=724258) (w:=131096) l156P64 (by decide +kernel)

private theorem l156P89 : massPrefix l156R 0.993 2.84 128 89 ≤ 914756 :=
  mass_block_step (off:=80) (len:=9) (v:=855354) (w:=59402) l156P80 (by decide +kernel)

private theorem l156 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.993 2.84 0.0851 0.976 1 128 89 914756 (by decide +kernel) (by decide +kernel) l156P89
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s105 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 s104 l156

private abbrev l157R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ 0.994).row

private theorem l157P16 : massPrefix l157R 0.994 2.91 128 16 ≤ 148980 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=148980) (by decide +kernel) (by decide +kernel)

private theorem l157P32 : massPrefix l157R 0.994 2.91 128 32 ≤ 397340 :=
  mass_block_step (off:=16) (len:=16) (v:=148980) (w:=248360) l157P16 (by decide +kernel)

private theorem l157P48 : massPrefix l157R 0.994 2.91 128 48 ≤ 619582 :=
  mass_block_step (off:=32) (len:=16) (v:=397340) (w:=222242) l157P32 (by decide +kernel)

private theorem l157P64 : massPrefix l157R 0.994 2.91 128 64 ≤ 779174 :=
  mass_block_step (off:=48) (len:=16) (v:=619582) (w:=159592) l157P48 (by decide +kernel)

private theorem l157P80 : massPrefix l157R 0.994 2.91 128 80 ≤ 886444 :=
  mass_block_step (off:=64) (len:=16) (v:=779174) (w:=107270) l157P64 (by decide +kernel)

private theorem l157P92 : massPrefix l157R 0.994 2.91 128 92 ≤ 945517 :=
  mass_block_step (off:=80) (len:=12) (v:=886444) (w:=59073) l157P80 (by decide +kernel)

private theorem l157 : MassCovered ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.row _ 0.994 2.91 0.0544 0.976 1 128 92 945517 (by decide +kernel) (by decide +kernel) l157P92
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s106 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ :=
  MassCovered.split _ .degree 344 s105 l157

theorem CoupledTwentyC108 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.515,1⟩⟩ := s106


end Borcea.InnerRadial
