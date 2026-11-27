import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(22601/250),(140003/1000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (9/2) 256 12 = 101389 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=101389) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (9/2) 256 24 = 265092 :=
  section_step (off:=12) (len:=12) (v:=101389) (w:=163703) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (9/2) 256 36 = 399948 :=
  section_step (off:=24) (len:=12) (v:=265092) (w:=134856) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (9/2) 256 48 = 490161 :=
  section_step (off:=36) (len:=12) (v:=399948) (w:=90213) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (9/2) 256 60 = 543779 :=
  section_step (off:=48) (len:=12) (v:=490161) (w:=53618) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (9/2) 256 72 = 573007 :=
  section_step (off:=60) (len:=12) (v:=543779) (w:=29228) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (9/2) 256 84 = 587820 :=
  section_step (off:=72) (len:=12) (v:=573007) (w:=14813) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (9/2) 256 96 = 594848 :=
  section_step (off:=84) (len:=12) (v:=587820) (w:=7028) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (9/2) 256 108 = 597982 :=
  section_step (off:=96) (len:=12) (v:=594848) (w:=3134) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (9/2) 256 120 = 599300 :=
  section_step (off:=108) (len:=12) (v:=597982) (w:=1318) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (9/2) 256 132 = 599885 :=
  section_step (off:=120) (len:=12) (v:=599300) (w:=585) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1Part11 : prefixAmount stageRow1 (369/500) (9/2) 256 144 = 600336 :=
  section_step (off:=132) (len:=12) (v:=599885) (w:=451) stageReceipt1Part10 (by decide +kernel)

private theorem stageReceipt1Part12 : prefixAmount stageRow1 (369/500) (9/2) 256 156 = 600731 :=
  section_step (off:=144) (len:=12) (v:=600336) (w:=395) stageReceipt1Part11 (by decide +kernel)

private theorem stageReceipt1Part13 : prefixAmount stageRow1 (369/500) (9/2) 256 168 = 601105 :=
  section_step (off:=156) (len:=12) (v:=600731) (w:=374) stageReceipt1Part12 (by decide +kernel)

private theorem stageReceipt1Part14 : prefixAmount stageRow1 (369/500) (9/2) 256 180 = 601494 :=
  section_step (off:=168) (len:=12) (v:=601105) (w:=389) stageReceipt1Part13 (by decide +kernel)

private theorem stageReceipt1Part15 : prefixAmount stageRow1 (369/500) (9/2) 256 192 = 601932 :=
  section_step (off:=180) (len:=12) (v:=601494) (w:=438) stageReceipt1Part14 (by decide +kernel)

private theorem stageReceipt1Part16 : prefixAmount stageRow1 (369/500) (9/2) 256 204 = 602695 :=
  section_step (off:=192) (len:=12) (v:=601932) (w:=763) stageReceipt1Part15 (by decide +kernel)

private theorem stageReceipt1Part17 : prefixAmount stageRow1 (369/500) (9/2) 256 216 = 604922 :=
  section_step (off:=204) (len:=12) (v:=602695) (w:=2227) stageReceipt1Part16 (by decide +kernel)

private theorem stageReceipt1Part18 : prefixAmount stageRow1 (369/500) (9/2) 256 228 = 613469 :=
  section_step (off:=216) (len:=12) (v:=604922) (w:=8547) stageReceipt1Part17 (by decide +kernel)

private theorem stageReceipt1Part19 : prefixAmount stageRow1 (369/500) (9/2) 256 240 = 657482 :=
  section_step (off:=228) (len:=12) (v:=613469) (w:=44013) stageReceipt1Part18 (by decide +kernel)

private theorem stageReceipt1Part20 : prefixAmount stageRow1 (369/500) (9/2) 256 252 = 872426 :=
  section_step (off:=240) (len:=12) (v:=657482) (w:=214944) stageReceipt1Part19 (by decide +kernel)

private theorem stageReceipt1Part21 : prefixAmount stageRow1 (369/500) (9/2) 256 256 = 926073 :=
  section_step (off:=252) (len:=4) (v:=872426) (w:=53647) stageReceipt1Part20 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (9/2) (933/1000) 256 :=
  of_section stageReceipt1Part21 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(22601/250),(140003/1000)⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (369/500) (9/2) 64 12 = 228457 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=228457) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (369/500) (9/2) 64 24 = 248740 :=
  section_step (off:=12) (len:=12) (v:=228457) (w:=20283) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (369/500) (9/2) 64 36 = 251825 :=
  section_step (off:=24) (len:=12) (v:=248740) (w:=3085) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (369/500) (9/2) 64 48 = 256476 :=
  section_step (off:=36) (len:=12) (v:=251825) (w:=4651) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (369/500) (9/2) 64 60 = 622197 :=
  section_step (off:=48) (len:=12) (v:=256476) (w:=365721) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (369/500) (9/2) 64 64 = 832501 :=
  section_step (off:=60) (len:=4) (v:=622197) (w:=210304) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt4Part5 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(22601/250),(140003/1000)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (369/500) (9/2) 64 12 = 190504 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=190504) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (369/500) (9/2) 64 24 = 203625 :=
  section_step (off:=12) (len:=12) (v:=190504) (w:=13121) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (369/500) (9/2) 64 36 = 206502 :=
  section_step (off:=24) (len:=12) (v:=203625) (w:=2877) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (369/500) (9/2) 64 48 = 221194 :=
  section_step (off:=36) (len:=12) (v:=206502) (w:=14692) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (369/500) (9/2) 64 60 = 668257 :=
  section_step (off:=48) (len:=12) (v:=221194) (w:=447063) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (369/500) (9/2) 64 64 = 860879 :=
  section_step (off:=60) (len:=4) (v:=668257) (w:=192622) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt5Part5 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(140003/1000),(94801/500)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (369/500) (9/2) 128 12 = 107276 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=107276) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (369/500) (9/2) 128 24 = 120415 :=
  section_step (off:=12) (len:=12) (v:=107276) (w:=13139) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (369/500) (9/2) 128 36 = 121514 :=
  section_step (off:=24) (len:=12) (v:=120415) (w:=1099) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (369/500) (9/2) 128 48 = 121661 :=
  section_step (off:=36) (len:=12) (v:=121514) (w:=147) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (369/500) (9/2) 128 60 = 121696 :=
  section_step (off:=48) (len:=12) (v:=121661) (w:=35) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (369/500) (9/2) 128 72 = 121720 :=
  section_step (off:=60) (len:=12) (v:=121696) (w:=24) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6Part6 : prefixAmount stageRow6 (369/500) (9/2) 128 84 = 121767 :=
  section_step (off:=72) (len:=12) (v:=121720) (w:=47) stageReceipt6Part5 (by decide +kernel)

private theorem stageReceipt6Part7 : prefixAmount stageRow6 (369/500) (9/2) 128 96 = 122092 :=
  section_step (off:=84) (len:=12) (v:=121767) (w:=325) stageReceipt6Part6 (by decide +kernel)

private theorem stageReceipt6Part8 : prefixAmount stageRow6 (369/500) (9/2) 128 108 = 163889 :=
  section_step (off:=96) (len:=12) (v:=122092) (w:=41797) stageReceipt6Part7 (by decide +kernel)

private theorem stageReceipt6Part9 : prefixAmount stageRow6 (369/500) (9/2) 128 120 = 601562 :=
  section_step (off:=108) (len:=12) (v:=163889) (w:=437673) stageReceipt6Part8 (by decide +kernel)

private theorem stageReceipt6Part10 : prefixAmount stageRow6 (369/500) (9/2) 128 128 = 868616 :=
  section_step (off:=120) (len:=8) (v:=601562) (w:=267054) stageReceipt6Part9 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (369/500) (9/2) (933/1000) 128 :=
  of_section stageReceipt6Part10 (by decide +kernel)

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(22601/250),(94801/500)⟩⟩

private theorem stageReceipt7Part0 : prefixAmount stageRow7 (369/500) (9/2) 256 12 = 79313 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=79313) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount stageRow7 (369/500) (9/2) 256 24 = 140268 :=
  section_step (off:=12) (len:=12) (v:=79313) (w:=60955) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount stageRow7 (369/500) (9/2) 256 36 = 166419 :=
  section_step (off:=24) (len:=12) (v:=140268) (w:=26151) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount stageRow7 (369/500) (9/2) 256 48 = 177482 :=
  section_step (off:=36) (len:=12) (v:=166419) (w:=11063) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount stageRow7 (369/500) (9/2) 256 60 = 182577 :=
  section_step (off:=48) (len:=12) (v:=177482) (w:=5095) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount stageRow7 (369/500) (9/2) 256 72 = 185216 :=
  section_step (off:=60) (len:=12) (v:=182577) (w:=2639) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7Part6 : prefixAmount stageRow7 (369/500) (9/2) 256 84 = 186776 :=
  section_step (off:=72) (len:=12) (v:=185216) (w:=1560) stageReceipt7Part5 (by decide +kernel)

private theorem stageReceipt7Part7 : prefixAmount stageRow7 (369/500) (9/2) 256 96 = 187837 :=
  section_step (off:=84) (len:=12) (v:=186776) (w:=1061) stageReceipt7Part6 (by decide +kernel)

private theorem stageReceipt7Part8 : prefixAmount stageRow7 (369/500) (9/2) 256 108 = 188665 :=
  section_step (off:=96) (len:=12) (v:=187837) (w:=828) stageReceipt7Part7 (by decide +kernel)

private theorem stageReceipt7Part9 : prefixAmount stageRow7 (369/500) (9/2) 256 120 = 189414 :=
  section_step (off:=108) (len:=12) (v:=188665) (w:=749) stageReceipt7Part8 (by decide +kernel)

private theorem stageReceipt7Part10 : prefixAmount stageRow7 (369/500) (9/2) 256 132 = 190278 :=
  section_step (off:=120) (len:=12) (v:=189414) (w:=864) stageReceipt7Part9 (by decide +kernel)

private theorem stageReceipt7Part11 : prefixAmount stageRow7 (369/500) (9/2) 256 144 = 191840 :=
  section_step (off:=132) (len:=12) (v:=190278) (w:=1562) stageReceipt7Part10 (by decide +kernel)

private theorem stageReceipt7Part12 : prefixAmount stageRow7 (369/500) (9/2) 256 156 = 195384 :=
  section_step (off:=144) (len:=12) (v:=191840) (w:=3544) stageReceipt7Part11 (by decide +kernel)

private theorem stageReceipt7Part13 : prefixAmount stageRow7 (369/500) (9/2) 256 168 = 205414 :=
  section_step (off:=156) (len:=12) (v:=195384) (w:=10030) stageReceipt7Part12 (by decide +kernel)

private theorem stageReceipt7Part14 : prefixAmount stageRow7 (369/500) (9/2) 256 180 = 233489 :=
  section_step (off:=168) (len:=12) (v:=205414) (w:=28075) stageReceipt7Part13 (by decide +kernel)

private theorem stageReceipt7Part15 : prefixAmount stageRow7 (369/500) (9/2) 256 192 = 276757 :=
  section_step (off:=180) (len:=12) (v:=233489) (w:=43268) stageReceipt7Part14 (by decide +kernel)

private theorem stageReceipt7Part16 : prefixAmount stageRow7 (369/500) (9/2) 256 204 = 338783 :=
  section_step (off:=192) (len:=12) (v:=276757) (w:=62026) stageReceipt7Part15 (by decide +kernel)

private theorem stageReceipt7Part17 : prefixAmount stageRow7 (369/500) (9/2) 256 216 = 424964 :=
  section_step (off:=204) (len:=12) (v:=338783) (w:=86181) stageReceipt7Part16 (by decide +kernel)

private theorem stageReceipt7Part18 : prefixAmount stageRow7 (369/500) (9/2) 256 228 = 538982 :=
  section_step (off:=216) (len:=12) (v:=424964) (w:=114018) stageReceipt7Part17 (by decide +kernel)

private theorem stageReceipt7Part19 : prefixAmount stageRow7 (369/500) (9/2) 256 240 = 680087 :=
  section_step (off:=228) (len:=12) (v:=538982) (w:=141105) stageReceipt7Part18 (by decide +kernel)

private theorem stageReceipt7Part20 : prefixAmount stageRow7 (369/500) (9/2) 256 252 = 840571 :=
  section_step (off:=240) (len:=12) (v:=680087) (w:=160484) stageReceipt7Part19 (by decide +kernel)

private theorem stageReceipt7Part21 : prefixAmount stageRow7 (369/500) (9/2) 256 256 = 895937 :=
  section_step (off:=252) (len:=4) (v:=840571) (w:=55366) stageReceipt7Part20 (by decide +kernel)

private theorem stageReceipt7 : Good stageRow7 (369/500) (9/2) (933/1000) 256 :=
  of_section stageReceipt7Part21 (by decide +kernel)

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(94801/500),(1444/5)⟩⟩

private theorem stageReceipt8Part0 : prefixAmount stageRow8 (369/500) (9/2) 64 12 = 133873 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=133873) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount stageRow8 (369/500) (9/2) 64 24 = 134000 :=
  section_step (off:=12) (len:=12) (v:=133873) (w:=127) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount stageRow8 (369/500) (9/2) 64 36 = 134012 :=
  section_step (off:=24) (len:=12) (v:=134000) (w:=12) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount stageRow8 (369/500) (9/2) 64 48 = 134024 :=
  section_step (off:=36) (len:=12) (v:=134012) (w:=12) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount stageRow8 (369/500) (9/2) 64 60 = 339075 :=
  section_step (off:=48) (len:=12) (v:=134024) (w:=205051) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount stageRow8 (369/500) (9/2) 64 64 = 757000 :=
  section_step (off:=60) (len:=4) (v:=339075) (w:=417925) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8 : Good stageRow8 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt8Part5 (by decide +kernel)

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨(7/20),(19/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(94801/500),(1444/5)⟩⟩

private theorem stageReceipt9Part0 : prefixAmount stageRow9 (369/500) (9/2) 64 12 = 113061 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=113061) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount stageRow9 (369/500) (9/2) 64 24 = 113116 :=
  section_step (off:=12) (len:=12) (v:=113061) (w:=55) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount stageRow9 (369/500) (9/2) 64 36 = 113128 :=
  section_step (off:=24) (len:=12) (v:=113116) (w:=12) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount stageRow9 (369/500) (9/2) 64 48 = 113152 :=
  section_step (off:=36) (len:=12) (v:=113128) (w:=24) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount stageRow9 (369/500) (9/2) 64 60 = 437561 :=
  section_step (off:=48) (len:=12) (v:=113152) (w:=324409) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount stageRow9 (369/500) (9/2) 64 64 = 788085 :=
  section_step (off:=60) (len:=4) (v:=437561) (w:=350524) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9 : Good stageRow9 (369/500) (9/2) (933/1000) 64 :=
  of_section stageReceipt9Part5 (by decide +kernel)

theorem stage1000Band16 : Covered ⟨⟨(7/20),(19/50)⟩,⟨(1/6),(1/2)⟩,⟨(22601/250),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (94801/500) _ _ _ _
    (cutMass _ _ _ (140003/1000) _ _ _ _
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(22601/250),(140003/1000)⟩⟩ (369/500) (9/2) (933/1000) 256 stageReceipt1)
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(140003/1000),(94801/500)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(94801/500),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel)))
    (cutMass _ _ _ (94801/500) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutMass _ _ _ (140003/1000) _ _ _ _
    (cutRatio _ _ _ (3/8) _ _ _ _
    (single ⟨⟨(7/20),(19/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(22601/250),(140003/1000)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt4)
    (single ⟨⟨(7/20),(19/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(22601/250),(140003/1000)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt5))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(140003/1000),(94801/500)⟩⟩ (369/500) (9/2) (933/1000) 128 stageReceipt6))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(22601/250),(94801/500)⟩⟩ (369/500) (9/2) (933/1000) 256 stageReceipt7))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutRatio _ _ _ (3/8) _ _ _ _
    (single ⟨⟨(7/20),(19/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(94801/500),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt8)
    (single ⟨⟨(7/20),(19/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(94801/500),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 64 stageReceipt9))
    (single ⟨⟨(7/20),(19/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(94801/500),(1444/5)⟩⟩ (369/500) (9/2) (933/1000) 32 (by decide +kernel))))

end Borcea.InnerSignedAnnulus.High

