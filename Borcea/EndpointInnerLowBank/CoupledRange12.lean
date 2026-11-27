import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
set_option maxHeartbeats 0
set_option maxRecDepth 400000
set_option linter.style.longLine false


private abbrev l135R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l135P16 : massPrefix l135R 0.986 3.5 128 16 ≤ 137640 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=137640) (by decide +kernel) (by decide +kernel)

private theorem l135P32 : massPrefix l135R 0.986 3.5 128 32 ≤ 381809 :=
  mass_block_step (off:=16) (len:=16) (v:=137640) (w:=244169) l135P16 (by decide +kernel)

private theorem l135P48 : massPrefix l135R 0.986 3.5 128 48 ≤ 610726 :=
  mass_block_step (off:=32) (len:=16) (v:=381809) (w:=228917) l135P32 (by decide +kernel)

private theorem l135P64 : massPrefix l135R 0.986 3.5 128 64 ≤ 790655 :=
  mass_block_step (off:=48) (len:=16) (v:=610726) (w:=179929) l135P48 (by decide +kernel)

private theorem l135P80 : massPrefix l135R 0.986 3.5 128 80 ≤ 915636 :=
  mass_block_step (off:=64) (len:=16) (v:=790655) (w:=124981) l135P64 (by decide +kernel)

private theorem l135P85 : massPrefix l135R 0.986 3.5 128 85 ≤ 945363 :=
  mass_block_step (off:=80) (len:=5) (v:=915636) (w:=29727) l135P80 (by decide +kernel)

private theorem l135 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.0545 0.98 2 128 85 945363 (by decide +kernel) (by decide +kernel) l135P85
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l136R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l136P16 : massPrefix l136R 0.986 3.5 64 16 ≤ 352122 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=352122) (by decide +kernel) (by decide +kernel)

private theorem l136P32 : massPrefix l136R 0.986 3.5 64 32 ≤ 740447 :=
  mass_block_step (off:=16) (len:=16) (v:=352122) (w:=388325) l136P16 (by decide +kernel)

private theorem l136P43 : massPrefix l136R 0.986 3.5 64 43 ≤ 917578 :=
  mass_block_step (off:=32) (len:=11) (v:=740447) (w:=177131) l136P32 (by decide +kernel)

private theorem l136 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.0823 0.976 2 64 43 917578 (by decide +kernel) (by decide +kernel) l136P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.03 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s91 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l135 l136

private abbrev l137R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.988).row

private theorem l137P16 : massPrefix l137R 0.988 3.57 64 16 ≤ 406181 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=406181) (by decide +kernel) (by decide +kernel)

private theorem l137P32 : massPrefix l137R 0.988 3.57 64 32 ≤ 798359 :=
  mass_block_step (off:=16) (len:=16) (v:=406181) (w:=392178) l137P16 (by decide +kernel)

private theorem l137P43 : massPrefix l137R 0.988 3.57 64 43 ≤ 941967 :=
  mass_block_step (off:=32) (len:=11) (v:=798359) (w:=143608) l137P32 (by decide +kernel)

private theorem l137 : MassCovered ⟨⟨0.245,0.2675⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.988 3.57 0.0579 0.976 2 64 43 941967 (by decide +kernel) (by decide +kernel) l137P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.03 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s92 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.split _ .degree 344 s91 l137

theorem CoupledTwentyC097 : MassCovered ⟨⟨0.245,0.2675⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ := s92




private abbrev l138R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l138P16 : massPrefix l138R 0.973 4.72 128 16 ≤ 153160 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=153160) (by decide +kernel) (by decide +kernel)

private theorem l138P32 : massPrefix l138R 0.973 4.72 128 32 ≤ 404571 :=
  mass_block_step (off:=16) (len:=16) (v:=153160) (w:=251411) l138P16 (by decide +kernel)

private theorem l138P48 : massPrefix l138R 0.973 4.72 128 48 ≤ 629253 :=
  mass_block_step (off:=32) (len:=16) (v:=404571) (w:=224682) l138P32 (by decide +kernel)

private theorem l138P64 : massPrefix l138R 0.973 4.72 128 64 ≤ 790741 :=
  mass_block_step (off:=48) (len:=16) (v:=629253) (w:=161488) l138P48 (by decide +kernel)

private theorem l138P80 : massPrefix l138R 0.973 4.72 128 80 ≤ 892802 :=
  mass_block_step (off:=64) (len:=16) (v:=790741) (w:=102061) l138P64 (by decide +kernel)

private theorem l138P92 : massPrefix l138R 0.973 4.72 128 92 ≤ 941454 :=
  mass_block_step (off:=80) (len:=12) (v:=892802) (w:=48652) l138P80 (by decide +kernel)

private theorem l138 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.2125⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.0585 0.976 4 128 92 941454 (by decide +kernel) (by decide +kernel) l138P92
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.125⟩ 0.1 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.024 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l139R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.03,0.15125⟩⟩ 0.973).row

private theorem l139P16 : massPrefix l139R 0.973 4.72 64 16 ≤ 370195 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=370195) (by decide +kernel) (by decide +kernel)

private theorem l139P32 : massPrefix l139R 0.973 4.72 64 32 ≤ 733503 :=
  mass_block_step (off:=16) (len:=16) (v:=370195) (w:=363308) l139P16 (by decide +kernel)

private theorem l139P46 : massPrefix l139R 0.973 4.72 64 46 ≤ 907696 :=
  mass_block_step (off:=32) (len:=14) (v:=733503) (w:=174193) l139P32 (by decide +kernel)

private theorem l139 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨0.2125,0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.row _ 0.973 4.72 0.0922 0.971 4 64 46 907696 (by decide +kernel) (by decide +kernel) l139P46
    (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.25⟩ 0.075 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s93 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.03,0.15125⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l138 l139

private abbrev l140R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ 0.986).row

private theorem l140P16 : massPrefix l140R 0.986 4.14 64 16 ≤ 413331 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=413331) (by decide +kernel) (by decide +kernel)

private theorem l140P32 : massPrefix l140R 0.986 4.14 64 32 ≤ 804136 :=
  mass_block_step (off:=16) (len:=16) (v:=413331) (w:=390805) l140P16 (by decide +kernel)

private theorem l140P43 : massPrefix l140R 0.986 4.14 64 43 ≤ 944702 :=
  mass_block_step (off:=32) (len:=11) (v:=804136) (w:=140566) l140P32 (by decide +kernel)

private theorem l140 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.15125,0.2725⟩⟩ :=
  MassCovered.row _ 0.986 4.14 0.0552 0.971 2 64 43 944702 (by decide +kernel) (by decide +kernel) l140P43
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s94 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,344⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .det 0.15125 s93 l140

private abbrev l141R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ 0.976).row

private theorem l141P16 : massPrefix l141R 0.976 4.21 64 16 ≤ 428603 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=428603) (by decide +kernel) (by decide +kernel)

private theorem l141P32 : massPrefix l141R 0.976 4.21 64 32 ≤ 789125 :=
  mass_block_step (off:=16) (len:=16) (v:=428603) (w:=360522) l141P16 (by decide +kernel)

private theorem l141P48 : massPrefix l141R 0.976 4.21 64 48 ≤ 932617 :=
  mass_block_step (off:=32) (len:=16) (v:=789125) (w:=143492) l141P32 (by decide +kernel)

private theorem l141P51 : massPrefix l141R 0.976 4.21 64 51 ≤ 949045 :=
  mass_block_step (off:=48) (len:=3) (v:=932617) (w:=16428) l141P48 (by decide +kernel)

private theorem l141 : MassCovered ⟨⟨0.2675,0.29⟩,⟨344,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.row _ 0.976 4.21 0.0509 0.971 4 64 51 949045 (by decide +kernel) (by decide +kernel) l141P51
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.ordinary ⟨0,0.0625⟩ 0.125 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s95 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.2725⟩⟩ :=
  MassCovered.split _ .degree 344 s94 l141

private abbrev l142R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ 0.986).row

private theorem l142P16 : massPrefix l142R 0.986 3.5 256 16 ≤ 51240 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=51240) (by decide +kernel) (by decide +kernel)

private theorem l142P32 : massPrefix l142R 0.986 3.5 256 32 ≤ 162701 :=
  mass_block_step (off:=16) (len:=16) (v:=51240) (w:=111461) l142P16 (by decide +kernel)

private theorem l142P48 : massPrefix l142R 0.986 3.5 256 48 ≤ 289814 :=
  mass_block_step (off:=32) (len:=16) (v:=162701) (w:=127113) l142P32 (by decide +kernel)

private theorem l142P64 : massPrefix l142R 0.986 3.5 256 64 ≤ 413282 :=
  mass_block_step (off:=48) (len:=16) (v:=289814) (w:=123468) l142P48 (by decide +kernel)

private theorem l142P80 : massPrefix l142R 0.986 3.5 256 80 ≤ 530212 :=
  mass_block_step (off:=64) (len:=16) (v:=413282) (w:=116930) l142P64 (by decide +kernel)

private theorem l142P96 : massPrefix l142R 0.986 3.5 256 96 ≤ 634336 :=
  mass_block_step (off:=80) (len:=16) (v:=530212) (w:=104124) l142P80 (by decide +kernel)

private theorem l142P112 : massPrefix l142R 0.986 3.5 256 112 ≤ 721657 :=
  mass_block_step (off:=96) (len:=16) (v:=634336) (w:=87321) l142P96 (by decide +kernel)

private theorem l142P128 : massPrefix l142R 0.986 3.5 256 128 ≤ 791223 :=
  mass_block_step (off:=112) (len:=16) (v:=721657) (w:=69566) l142P112 (by decide +kernel)

private theorem l142P144 : massPrefix l142R 0.986 3.5 256 144 ≤ 848243 :=
  mass_block_step (off:=128) (len:=16) (v:=791223) (w:=57020) l142P128 (by decide +kernel)

private theorem l142P160 : massPrefix l142R 0.986 3.5 256 160 ≤ 896554 :=
  mass_block_step (off:=144) (len:=16) (v:=848243) (w:=48311) l142P144 (by decide +kernel)

private theorem l142P176 : massPrefix l142R 0.986 3.5 256 176 ≤ 937007 :=
  mass_block_step (off:=160) (len:=16) (v:=896554) (w:=40453) l142P160 (by decide +kernel)

private theorem l142P182 : massPrefix l142R 0.986 3.5 256 182 ≤ 950343 :=
  mass_block_step (off:=176) (len:=6) (v:=937007) (w:=13336) l142P176 (by decide +kernel)

private theorem l142 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.2725,0.515⟩⟩ :=
  MassCovered.row _ 0.986 3.5 0.0496 0.971 2 256 182 950343 (by decide +kernel) (by decide +kernel) l142P182
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.03 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.012 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s96 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .det 0.2725 s95 l142

theorem CoupledTwentyC098 : MassCovered ⟨⟨0.2675,0.29⟩,⟨300,388⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ := s96




private abbrev l143R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.03,0.515⟩⟩ 0.979).row

private theorem l143P16 : massPrefix l143R 0.979 3.63 64 16 ≤ 431375 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=431375) (by decide +kernel) (by decide +kernel)

private theorem l143P32 : massPrefix l143R 0.979 3.63 64 32 ≤ 798430 :=
  mass_block_step (off:=16) (len:=16) (v:=431375) (w:=367055) l143P16 (by decide +kernel)

private theorem l143P48 : massPrefix l143R 0.979 3.63 64 48 ≤ 930995 :=
  mass_block_step (off:=32) (len:=16) (v:=798430) (w:=132565) l143P32 (by decide +kernel)

private theorem l143P57 : massPrefix l143R 0.979 3.63 64 57 ≤ 960546 :=
  mass_block_step (off:=48) (len:=9) (v:=930995) (w:=29551) l143P48 (by decide +kernel)

private theorem l143 : MassCovered ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨(1/6),0.2125⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.979 3.63 0.0394 0.98 4 64 57 960546 (by decide +kernel) (by decide +kernel) l143P57
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.0625⟩ 0.036 (by decide +kernel)) (.radial ⟨0.0625,0.125⟩ 0.024 (by decide +kernel))) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private abbrev l144R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.03,0.515⟩⟩ 0.979).row

private theorem l144P16 : massPrefix l144R 0.979 3.63 64 16 ≤ 382418 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=382418) (by decide +kernel) (by decide +kernel)

private theorem l144P32 : massPrefix l144R 0.979 3.63 64 32 ≤ 716796 :=
  mass_block_step (off:=16) (len:=16) (v:=382418) (w:=334378) l144P16 (by decide +kernel)

private theorem l144P48 : massPrefix l144R 0.979 3.63 64 48 ≤ 869594 :=
  mass_block_step (off:=32) (len:=16) (v:=716796) (w:=152798) l144P32 (by decide +kernel)

private theorem l144P54 : massPrefix l144R 0.979 3.63 64 54 ≤ 904038 :=
  mass_block_step (off:=48) (len:=6) (v:=869594) (w:=34444) l144P48 (by decide +kernel)

private theorem l144 : MassCovered ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨0.2125,0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.979 3.63 0.0959 0.976 4 64 54 904038 (by decide +kernel) (by decide +kernel) l144P54
    (.split _ _ _ (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.125⟩ 0.024 (by decide +kernel)) (.radial ⟨0.125,0.25⟩ 0.019 (by decide +kernel))) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s97 : MassCovered ⟨⟨0.245,0.2675⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .ratio 0.2125 l143 l144

private abbrev l145R : Borcea.InnerRatioGrid.Row := (Region.window ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ 0.979).row

private theorem l145P16 : massPrefix l145R 0.979 3.63 64 16 ≤ 450183 :=
  mass_block_step (off:=0) (len:=16) (v:=0) (w:=450183) (by decide +kernel) (by decide +kernel)

private theorem l145P32 : massPrefix l145R 0.979 3.63 64 32 ≤ 774137 :=
  mass_block_step (off:=16) (len:=16) (v:=450183) (w:=323954) l145P16 (by decide +kernel)

private theorem l145P48 : massPrefix l145R 0.979 3.63 64 48 ≤ 879845 :=
  mass_block_step (off:=32) (len:=16) (v:=774137) (w:=105708) l145P32 (by decide +kernel)

private theorem l145P56 : massPrefix l145R 0.979 3.63 64 56 ≤ 908018 :=
  mass_block_step (off:=48) (len:=8) (v:=879845) (w:=28173) l145P48 (by decide +kernel)

private theorem l145 : MassCovered ⟨⟨0.2675,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.row _ 0.979 3.63 0.0919 0.971 4 64 56 908018 (by decide +kernel) (by decide +kernel) l145P56
    (.split _ _ _ (.split _ _ _ (.radial ⟨0,0.25⟩ 0.019 (by decide +kernel)) (.radial ⟨0.25,0.5⟩ 0.009 (by decide +kernel))) (.radial ⟨0.5,1⟩ 0.007 (by decide +kernel)))

private theorem s98 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ :=
  MassCovered.split _ .radius 0.2675 s97 l145

theorem CoupledTwentyC099 : MassCovered ⟨⟨0.245,0.29⟩,⟨388,475.5⟩,⟨(1/6),0.258333⟩,⟨0.03,0.515⟩⟩ := s98


end Borcea.InnerRadial
