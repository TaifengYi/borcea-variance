import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(1/4)⟩,⟨(3888/125),(4652/125)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (24/25) (17/5) 128 12 = 121549 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=121549) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (24/25) (17/5) 128 24 = 348524 :=
  section_step (off:=12) (len:=12) (v:=121549) (w:=226975) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (24/25) (17/5) 128 36 = 557926 :=
  section_step (off:=24) (len:=12) (v:=348524) (w:=209402) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (24/25) (17/5) 128 48 = 706495 :=
  section_step (off:=36) (len:=12) (v:=557926) (w:=148569) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (24/25) (17/5) 128 60 = 794790 :=
  section_step (off:=48) (len:=12) (v:=706495) (w:=88295) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (24/25) (17/5) 128 72 = 842211 :=
  section_step (off:=60) (len:=12) (v:=794790) (w:=47421) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (24/25) (17/5) 128 84 = 870202 :=
  section_step (off:=72) (len:=12) (v:=842211) (w:=27991) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (24/25) (17/5) 128 96 = 886281 :=
  section_step (off:=84) (len:=12) (v:=870202) (w:=16079) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (24/25) (17/5) 128 108 = 896218 :=
  section_step (off:=96) (len:=12) (v:=886281) (w:=9937) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (24/25) (17/5) 128 120 = 903513 :=
  section_step (off:=108) (len:=12) (v:=896218) (w:=7295) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (24/25) (17/5) 128 128 = 907538 :=
  section_step (off:=120) (len:=8) (v:=903513) (w:=4025) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (24/25) (17/5) (933/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(1/4),(333333/1000000)⟩,⟨(3888/125),(4652/125)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (24/25) (17/5) 64 12 = 292469 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=292469) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (24/25) (17/5) 64 24 = 564281 :=
  section_step (off:=12) (len:=12) (v:=292469) (w:=271812) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (24/25) (17/5) 64 36 = 690966 :=
  section_step (off:=24) (len:=12) (v:=564281) (w:=126685) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (24/25) (17/5) 64 48 = 764603 :=
  section_step (off:=36) (len:=12) (v:=690966) (w:=73637) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (24/25) (17/5) 64 60 = 843585 :=
  section_step (off:=48) (len:=12) (v:=764603) (w:=78982) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (24/25) (17/5) 64 64 = 887198 :=
  section_step (off:=60) (len:=4) (v:=843585) (w:=43613) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (24/25) (17/5) (933/1000) 64 :=
  of_section stageReceipt2Part5 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(3888/125),(854/25)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (24/25) (17/5) 128 12 = 87176 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=87176) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (24/25) (17/5) 128 24 = 212823 :=
  section_step (off:=12) (len:=12) (v:=87176) (w:=125647) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (24/25) (17/5) 128 36 = 315109 :=
  section_step (off:=24) (len:=12) (v:=212823) (w:=102286) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (24/25) (17/5) 128 48 = 391553 :=
  section_step (off:=36) (len:=12) (v:=315109) (w:=76444) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (24/25) (17/5) 128 60 = 448886 :=
  section_step (off:=48) (len:=12) (v:=391553) (w:=57333) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (24/25) (17/5) 128 72 = 495847 :=
  section_step (off:=60) (len:=12) (v:=448886) (w:=46961) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5Part6 : prefixAmount stageRow5 (24/25) (17/5) 128 84 = 546929 :=
  section_step (off:=72) (len:=12) (v:=495847) (w:=51082) stageReceipt5Part5 (by decide +kernel)

private theorem stageReceipt5Part7 : prefixAmount stageRow5 (24/25) (17/5) 128 96 = 612378 :=
  section_step (off:=84) (len:=12) (v:=546929) (w:=65449) stageReceipt5Part6 (by decide +kernel)

private theorem stageReceipt5Part8 : prefixAmount stageRow5 (24/25) (17/5) 128 108 = 714706 :=
  section_step (off:=96) (len:=12) (v:=612378) (w:=102328) stageReceipt5Part7 (by decide +kernel)

private theorem stageReceipt5Part9 : prefixAmount stageRow5 (24/25) (17/5) 128 120 = 837918 :=
  section_step (off:=108) (len:=12) (v:=714706) (w:=123212) stageReceipt5Part8 (by decide +kernel)

private theorem stageReceipt5Part10 : prefixAmount stageRow5 (24/25) (17/5) 128 128 = 928658 :=
  section_step (off:=120) (len:=8) (v:=837918) (w:=90740) stageReceipt5Part9 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (24/25) (17/5) (933/1000) 128 :=
  of_section stageReceipt5Part10 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(854/25),(4652/125)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (24/25) (17/5) 64 12 = 219775 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=219775) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (24/25) (17/5) 64 24 = 380178 :=
  section_step (off:=12) (len:=12) (v:=219775) (w:=160403) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (24/25) (17/5) 64 36 = 462996 :=
  section_step (off:=24) (len:=12) (v:=380178) (w:=82818) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (24/25) (17/5) 64 48 = 552274 :=
  section_step (off:=36) (len:=12) (v:=462996) (w:=89278) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (24/25) (17/5) 64 60 = 774715 :=
  section_step (off:=48) (len:=12) (v:=552274) (w:=222441) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (24/25) (17/5) 64 64 = 877408 :=
  section_step (off:=60) (len:=4) (v:=774715) (w:=102693) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (24/25) (17/5) (933/1000) 64 :=
  of_section stageReceipt6Part5 (by decide +kernel)

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(416667/1000000),(1/2)⟩,⟨(3888/125),(4652/125)⟩⟩

private theorem stageReceipt7Part0 : prefixAmount stageRow7 (24/25) (17/5) 64 12 = 199327 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=199327) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount stageRow7 (24/25) (17/5) 64 24 = 347069 :=
  section_step (off:=12) (len:=12) (v:=199327) (w:=147742) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount stageRow7 (24/25) (17/5) 64 36 = 455272 :=
  section_step (off:=24) (len:=12) (v:=347069) (w:=108203) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount stageRow7 (24/25) (17/5) 64 48 = 588589 :=
  section_step (off:=36) (len:=12) (v:=455272) (w:=133317) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount stageRow7 (24/25) (17/5) 64 60 = 787357 :=
  section_step (off:=48) (len:=12) (v:=588589) (w:=198768) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount stageRow7 (24/25) (17/5) 64 64 = 886013 :=
  section_step (off:=60) (len:=4) (v:=787357) (w:=98656) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7 : Good stageRow7 (24/25) (17/5) (933/1000) 64 :=
  of_section stageReceipt7Part5 (by decide +kernel)

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(4652/125),(5416/125)⟩⟩

private theorem stageReceipt8Part0 : prefixAmount stageRow8 (24/25) (17/5) 256 12 = 33909 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=33909) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount stageRow8 (24/25) (17/5) 256 24 = 97350 :=
  section_step (off:=12) (len:=12) (v:=33909) (w:=63441) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount stageRow8 (24/25) (17/5) 256 36 = 162035 :=
  section_step (off:=24) (len:=12) (v:=97350) (w:=64685) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount stageRow8 (24/25) (17/5) 256 48 = 218895 :=
  section_step (off:=36) (len:=12) (v:=162035) (w:=56860) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount stageRow8 (24/25) (17/5) 256 60 = 266167 :=
  section_step (off:=48) (len:=12) (v:=218895) (w:=47272) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount stageRow8 (24/25) (17/5) 256 72 = 304650 :=
  section_step (off:=60) (len:=12) (v:=266167) (w:=38483) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8Part6 : prefixAmount stageRow8 (24/25) (17/5) 256 84 = 335823 :=
  section_step (off:=72) (len:=12) (v:=304650) (w:=31173) stageReceipt8Part5 (by decide +kernel)

private theorem stageReceipt8Part7 : prefixAmount stageRow8 (24/25) (17/5) 256 96 = 361168 :=
  section_step (off:=84) (len:=12) (v:=335823) (w:=25345) stageReceipt8Part6 (by decide +kernel)

private theorem stageReceipt8Part8 : prefixAmount stageRow8 (24/25) (17/5) 256 108 = 381957 :=
  section_step (off:=96) (len:=12) (v:=361168) (w:=20789) stageReceipt8Part7 (by decide +kernel)

private theorem stageReceipt8Part9 : prefixAmount stageRow8 (24/25) (17/5) 256 120 = 399204 :=
  section_step (off:=108) (len:=12) (v:=381957) (w:=17247) stageReceipt8Part8 (by decide +kernel)

private theorem stageReceipt8Part10 : prefixAmount stageRow8 (24/25) (17/5) 256 132 = 414014 :=
  section_step (off:=120) (len:=12) (v:=399204) (w:=14810) stageReceipt8Part9 (by decide +kernel)

private theorem stageReceipt8Part11 : prefixAmount stageRow8 (24/25) (17/5) 256 144 = 430452 :=
  section_step (off:=132) (len:=12) (v:=414014) (w:=16438) stageReceipt8Part10 (by decide +kernel)

private theorem stageReceipt8Part12 : prefixAmount stageRow8 (24/25) (17/5) 256 156 = 451106 :=
  section_step (off:=144) (len:=12) (v:=430452) (w:=20654) stageReceipt8Part11 (by decide +kernel)

private theorem stageReceipt8Part13 : prefixAmount stageRow8 (24/25) (17/5) 256 168 = 478953 :=
  section_step (off:=156) (len:=12) (v:=451106) (w:=27847) stageReceipt8Part12 (by decide +kernel)

private theorem stageReceipt8Part14 : prefixAmount stageRow8 (24/25) (17/5) 256 180 = 518901 :=
  section_step (off:=168) (len:=12) (v:=478953) (w:=39948) stageReceipt8Part13 (by decide +kernel)

private theorem stageReceipt8Part15 : prefixAmount stageRow8 (24/25) (17/5) 256 192 = 566250 :=
  section_step (off:=180) (len:=12) (v:=518901) (w:=47349) stageReceipt8Part14 (by decide +kernel)

private theorem stageReceipt8Part16 : prefixAmount stageRow8 (24/25) (17/5) 256 204 = 617546 :=
  section_step (off:=192) (len:=12) (v:=566250) (w:=51296) stageReceipt8Part15 (by decide +kernel)

private theorem stageReceipt8Part17 : prefixAmount stageRow8 (24/25) (17/5) 256 216 = 673862 :=
  section_step (off:=204) (len:=12) (v:=617546) (w:=56316) stageReceipt8Part16 (by decide +kernel)

private theorem stageReceipt8Part18 : prefixAmount stageRow8 (24/25) (17/5) 256 228 = 736396 :=
  section_step (off:=216) (len:=12) (v:=673862) (w:=62534) stageReceipt8Part17 (by decide +kernel)

private theorem stageReceipt8Part19 : prefixAmount stageRow8 (24/25) (17/5) 256 240 = 806478 :=
  section_step (off:=228) (len:=12) (v:=736396) (w:=70082) stageReceipt8Part18 (by decide +kernel)

private theorem stageReceipt8Part20 : prefixAmount stageRow8 (24/25) (17/5) 256 252 = 885587 :=
  section_step (off:=240) (len:=12) (v:=806478) (w:=79109) stageReceipt8Part19 (by decide +kernel)

private theorem stageReceipt8Part21 : prefixAmount stageRow8 (24/25) (17/5) 256 256 = 914238 :=
  section_step (off:=252) (len:=4) (v:=885587) (w:=28651) stageReceipt8Part20 (by decide +kernel)

private theorem stageReceipt8 : Good stageRow8 (24/25) (17/5) (933/1000) 256 :=
  of_section stageReceipt8Part21 (by decide +kernel)

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(5416/125),(6944/125)⟩⟩

private theorem stageReceipt9Part0 : prefixAmount stageRow9 (24/25) (17/5) 128 12 = 115465 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=115465) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount stageRow9 (24/25) (17/5) 128 24 = 239545 :=
  section_step (off:=12) (len:=12) (v:=115465) (w:=124080) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount stageRow9 (24/25) (17/5) 128 36 = 314993 :=
  section_step (off:=24) (len:=12) (v:=239545) (w:=75448) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount stageRow9 (24/25) (17/5) 128 48 = 358626 :=
  section_step (off:=36) (len:=12) (v:=314993) (w:=43633) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount stageRow9 (24/25) (17/5) 128 60 = 384862 :=
  section_step (off:=48) (len:=12) (v:=358626) (w:=26236) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount stageRow9 (24/25) (17/5) 128 72 = 404814 :=
  section_step (off:=60) (len:=12) (v:=384862) (w:=19952) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9Part6 : prefixAmount stageRow9 (24/25) (17/5) 128 84 = 437300 :=
  section_step (off:=72) (len:=12) (v:=404814) (w:=32486) stageReceipt9Part5 (by decide +kernel)

private theorem stageReceipt9Part7 : prefixAmount stageRow9 (24/25) (17/5) 128 96 = 510558 :=
  section_step (off:=84) (len:=12) (v:=437300) (w:=73258) stageReceipt9Part6 (by decide +kernel)

private theorem stageReceipt9Part8 : prefixAmount stageRow9 (24/25) (17/5) 128 108 = 622605 :=
  section_step (off:=96) (len:=12) (v:=510558) (w:=112047) stageReceipt9Part7 (by decide +kernel)

private theorem stageReceipt9Part9 : prefixAmount stageRow9 (24/25) (17/5) 128 120 = 775877 :=
  section_step (off:=108) (len:=12) (v:=622605) (w:=153272) stageReceipt9Part8 (by decide +kernel)

private theorem stageReceipt9Part10 : prefixAmount stageRow9 (24/25) (17/5) 128 128 = 913218 :=
  section_step (off:=120) (len:=8) (v:=775877) (w:=137341) stageReceipt9Part9 (by decide +kernel)

private theorem stageReceipt9 : Good stageRow9 (24/25) (17/5) (933/1000) 128 :=
  of_section stageReceipt9Part10 (by decide +kernel)

private abbrev stageRow11 : Borcea.InnerRatioGrid.Row := ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(6944/125),80⟩⟩

private theorem stageReceipt11Part0 : prefixAmount stageRow11 (24/25) (17/5) 64 12 = 263300 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=263300) (by rfl) (by decide +kernel)

private theorem stageReceipt11Part1 : prefixAmount stageRow11 (24/25) (17/5) 64 24 = 338836 :=
  section_step (off:=12) (len:=12) (v:=263300) (w:=75536) stageReceipt11Part0 (by decide +kernel)

private theorem stageReceipt11Part2 : prefixAmount stageRow11 (24/25) (17/5) 64 36 = 357153 :=
  section_step (off:=24) (len:=12) (v:=338836) (w:=18317) stageReceipt11Part1 (by decide +kernel)

private theorem stageReceipt11Part3 : prefixAmount stageRow11 (24/25) (17/5) 64 48 = 408419 :=
  section_step (off:=36) (len:=12) (v:=357153) (w:=51266) stageReceipt11Part2 (by decide +kernel)

private theorem stageReceipt11Part4 : prefixAmount stageRow11 (24/25) (17/5) 64 60 = 698851 :=
  section_step (off:=48) (len:=12) (v:=408419) (w:=290432) stageReceipt11Part3 (by decide +kernel)

private theorem stageReceipt11Part5 : prefixAmount stageRow11 (24/25) (17/5) 64 64 = 897760 :=
  section_step (off:=60) (len:=4) (v:=698851) (w:=198909) stageReceipt11Part4 (by decide +kernel)

private theorem stageReceipt11 : Good stageRow11 (24/25) (17/5) (933/1000) 64 :=
  of_section stageReceipt11Part5 (by decide +kernel)

theorem stage1000Band6 : Covered ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(1/2)⟩,⟨(3888/125),80⟩⟩ (24/25) (17/5) (933/1000) :=
  cutMass _ _ _ (6944/125) _ _ _ _
    (cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (5416/125) _ _ _ _
    (cutMass _ _ _ (4652/125) _ _ _ _
    (cutRatio _ _ _ (1/4) _ _ _ _
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(1/4)⟩,⟨(3888/125),(4652/125)⟩⟩ (24/25) (17/5) (933/1000) 128 stageReceipt1)
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/4),(333333/1000000)⟩,⟨(3888/125),(4652/125)⟩⟩ (24/25) (17/5) (933/1000) 64 stageReceipt2))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(333333/1000000)⟩,⟨(4652/125),(5416/125)⟩⟩ (24/25) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(333333/1000000)⟩,⟨(5416/125),(6944/125)⟩⟩ (24/25) (17/5) (933/1000) 32 (by decide +kernel)))
    (cutMass _ _ _ (5416/125) _ _ _ _
    (cutMass _ _ _ (4652/125) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutMass _ _ _ (854/25) _ _ _ _
    (single ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(3888/125),(854/25)⟩⟩ (24/25) (17/5) (933/1000) 128 stageReceipt5)
    (single ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(854/25),(4652/125)⟩⟩ (24/25) (17/5) (933/1000) 64 stageReceipt6))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(416667/1000000),(1/2)⟩,⟨(3888/125),(4652/125)⟩⟩ (24/25) (17/5) (933/1000) 64 stageReceipt7))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(4652/125),(5416/125)⟩⟩ (24/25) (17/5) (933/1000) 256 stageReceipt8))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(5416/125),(6944/125)⟩⟩ (24/25) (17/5) (933/1000) 128 stageReceipt9)))
    (cutRatio _ _ _ (333333/1000000) _ _ _ _
    (single ⟨⟨(9/50),(1/5)⟩,⟨(1/6),(333333/1000000)⟩,⟨(6944/125),80⟩⟩ (24/25) (17/5) (933/1000) 32 (by decide +kernel))
    (single ⟨⟨(9/50),(1/5)⟩,⟨(333333/1000000),(1/2)⟩,⟨(6944/125),80⟩⟩ (24/25) (17/5) (933/1000) 64 stageReceipt11))

end Borcea.InnerSignedAnnulus.High

