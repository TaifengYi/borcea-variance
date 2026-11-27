import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(1/4)⟩,⟨(10627/250),(113589/2000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (369/500) (17/5) 128 12 = 168157 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=168157) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (369/500) (17/5) 128 24 = 440521 :=
  section_step (off:=12) (len:=12) (v:=168157) (w:=272364) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (369/500) (17/5) 128 36 = 654932 :=
  section_step (off:=24) (len:=12) (v:=440521) (w:=214411) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (369/500) (17/5) 128 48 = 783726 :=
  section_step (off:=36) (len:=12) (v:=654932) (w:=128794) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (369/500) (17/5) 128 60 = 847806 :=
  section_step (off:=48) (len:=12) (v:=783726) (w:=64080) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (369/500) (17/5) 128 72 = 876879 :=
  section_step (off:=60) (len:=12) (v:=847806) (w:=29073) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (369/500) (17/5) 128 84 = 892445 :=
  section_step (off:=72) (len:=12) (v:=876879) (w:=15566) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (369/500) (17/5) 128 96 = 900704 :=
  section_step (off:=84) (len:=12) (v:=892445) (w:=8259) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (369/500) (17/5) 128 108 = 906047 :=
  section_step (off:=96) (len:=12) (v:=900704) (w:=5343) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (369/500) (17/5) 128 120 = 911155 :=
  section_step (off:=108) (len:=12) (v:=906047) (w:=5108) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (369/500) (17/5) 128 128 = 915079 :=
  section_step (off:=120) (len:=8) (v:=911155) (w:=3924) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (369/500) (17/5) (933/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(1/4),(333333/1000000)⟩,⟨(10627/250),(113589/2000)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (369/500) (17/5) 128 12 = 142332 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=142332) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (369/500) (17/5) 128 24 = 335646 :=
  section_step (off:=12) (len:=12) (v:=142332) (w:=193314) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (369/500) (17/5) 128 36 = 475469 :=
  section_step (off:=24) (len:=12) (v:=335646) (w:=139823) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (369/500) (17/5) 128 48 = 562590 :=
  section_step (off:=36) (len:=12) (v:=475469) (w:=87121) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (369/500) (17/5) 128 60 = 613469 :=
  section_step (off:=48) (len:=12) (v:=562590) (w:=50879) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (369/500) (17/5) 128 72 = 644383 :=
  section_step (off:=60) (len:=12) (v:=613469) (w:=30914) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2Part6 : prefixAmount stageRow2 (369/500) (17/5) 128 84 = 669530 :=
  section_step (off:=72) (len:=12) (v:=644383) (w:=25147) stageReceipt2Part5 (by decide +kernel)

private theorem stageReceipt2Part7 : prefixAmount stageRow2 (369/500) (17/5) 128 96 = 692466 :=
  section_step (off:=84) (len:=12) (v:=669530) (w:=22936) stageReceipt2Part6 (by decide +kernel)

private theorem stageReceipt2Part8 : prefixAmount stageRow2 (369/500) (17/5) 128 108 = 722612 :=
  section_step (off:=96) (len:=12) (v:=692466) (w:=30146) stageReceipt2Part7 (by decide +kernel)

private theorem stageReceipt2Part9 : prefixAmount stageRow2 (369/500) (17/5) 128 120 = 789432 :=
  section_step (off:=108) (len:=12) (v:=722612) (w:=66820) stageReceipt2Part8 (by decide +kernel)

private theorem stageReceipt2Part10 : prefixAmount stageRow2 (369/500) (17/5) 128 128 = 900077 :=
  section_step (off:=120) (len:=8) (v:=789432) (w:=110645) stageReceipt2Part9 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (369/500) (17/5) (933/1000) 128 :=
  of_section stageReceipt2Part10 (by decide +kernel)

private abbrev stageRow6 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(3/8)⟩,⟨(10627/250),(39721/800)⟩⟩

private theorem stageReceipt6Part0 : prefixAmount stageRow6 (369/500) (17/5) 64 12 = 237650 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=237650) (by rfl) (by decide +kernel)

private theorem stageReceipt6Part1 : prefixAmount stageRow6 (369/500) (17/5) 64 24 = 373757 :=
  section_step (off:=12) (len:=12) (v:=237650) (w:=136107) stageReceipt6Part0 (by decide +kernel)

private theorem stageReceipt6Part2 : prefixAmount stageRow6 (369/500) (17/5) 64 36 = 438458 :=
  section_step (off:=24) (len:=12) (v:=373757) (w:=64701) stageReceipt6Part1 (by decide +kernel)

private theorem stageReceipt6Part3 : prefixAmount stageRow6 (369/500) (17/5) 64 48 = 502197 :=
  section_step (off:=36) (len:=12) (v:=438458) (w:=63739) stageReceipt6Part2 (by decide +kernel)

private theorem stageReceipt6Part4 : prefixAmount stageRow6 (369/500) (17/5) 64 60 = 757176 :=
  section_step (off:=48) (len:=12) (v:=502197) (w:=254979) stageReceipt6Part3 (by decide +kernel)

private theorem stageReceipt6Part5 : prefixAmount stageRow6 (369/500) (17/5) 64 64 = 913305 :=
  section_step (off:=60) (len:=4) (v:=757176) (w:=156129) stageReceipt6Part4 (by decide +kernel)

private theorem stageReceipt6 : Good stageRow6 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt6Part5 (by decide +kernel)

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(3/8),(416667/1000000)⟩,⟨(10627/250),(39721/800)⟩⟩

private theorem stageReceipt7Part0 : prefixAmount stageRow7 (369/500) (17/5) 128 12 = 97704 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=97704) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount stageRow7 (369/500) (17/5) 128 24 = 199123 :=
  section_step (off:=12) (len:=12) (v:=97704) (w:=101419) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount stageRow7 (369/500) (17/5) 128 36 = 263526 :=
  section_step (off:=24) (len:=12) (v:=199123) (w:=64403) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount stageRow7 (369/500) (17/5) 128 48 = 305985 :=
  section_step (off:=36) (len:=12) (v:=263526) (w:=42459) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount stageRow7 (369/500) (17/5) 128 60 = 337712 :=
  section_step (off:=48) (len:=12) (v:=305985) (w:=31727) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount stageRow7 (369/500) (17/5) 128 72 = 366628 :=
  section_step (off:=60) (len:=12) (v:=337712) (w:=28916) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7Part6 : prefixAmount stageRow7 (369/500) (17/5) 128 84 = 403639 :=
  section_step (off:=72) (len:=12) (v:=366628) (w:=37011) stageReceipt7Part5 (by decide +kernel)

private theorem stageReceipt7Part7 : prefixAmount stageRow7 (369/500) (17/5) 128 96 = 463727 :=
  section_step (off:=84) (len:=12) (v:=403639) (w:=60088) stageReceipt7Part6 (by decide +kernel)

private theorem stageReceipt7Part8 : prefixAmount stageRow7 (369/500) (17/5) 128 108 = 587428 :=
  section_step (off:=96) (len:=12) (v:=463727) (w:=123701) stageReceipt7Part7 (by decide +kernel)

private theorem stageReceipt7Part9 : prefixAmount stageRow7 (369/500) (17/5) 128 120 = 758653 :=
  section_step (off:=108) (len:=12) (v:=587428) (w:=171225) stageReceipt7Part8 (by decide +kernel)

private theorem stageReceipt7Part10 : prefixAmount stageRow7 (369/500) (17/5) 128 128 = 900330 :=
  section_step (off:=120) (len:=8) (v:=758653) (w:=141677) stageReceipt7Part9 (by decide +kernel)

private theorem stageReceipt7 : Good stageRow7 (369/500) (17/5) (933/1000) 128 :=
  of_section stageReceipt7Part10 (by decide +kernel)

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(39721/800),(113589/2000)⟩⟩

private theorem stageReceipt8Part0 : prefixAmount stageRow8 (369/500) (17/5) 64 12 = 224274 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=224274) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount stageRow8 (369/500) (17/5) 64 24 = 319687 :=
  section_step (off:=12) (len:=12) (v:=224274) (w:=95413) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount stageRow8 (369/500) (17/5) 64 36 = 356396 :=
  section_step (off:=24) (len:=12) (v:=319687) (w:=36709) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount stageRow8 (369/500) (17/5) 64 48 = 412048 :=
  section_step (off:=36) (len:=12) (v:=356396) (w:=55652) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount stageRow8 (369/500) (17/5) 64 60 = 742502 :=
  section_step (off:=48) (len:=12) (v:=412048) (w:=330454) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount stageRow8 (369/500) (17/5) 64 64 = 916719 :=
  section_step (off:=60) (len:=4) (v:=742502) (w:=174217) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8 : Good stageRow8 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt8Part5 (by decide +kernel)

private abbrev stageRow9 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(10627/250),(113589/2000)⟩⟩

private theorem stageReceipt9Part0 : prefixAmount stageRow9 (369/500) (17/5) 256 12 = 38877 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=38877) (by rfl) (by decide +kernel)

private theorem stageReceipt9Part1 : prefixAmount stageRow9 (369/500) (17/5) 256 24 = 100022 :=
  section_step (off:=12) (len:=12) (v:=38877) (w:=61145) stageReceipt9Part0 (by decide +kernel)

private theorem stageReceipt9Part2 : prefixAmount stageRow9 (369/500) (17/5) 256 36 = 153488 :=
  section_step (off:=24) (len:=12) (v:=100022) (w:=53466) stageReceipt9Part1 (by decide +kernel)

private theorem stageReceipt9Part3 : prefixAmount stageRow9 (369/500) (17/5) 256 48 = 195488 :=
  section_step (off:=36) (len:=12) (v:=153488) (w:=42000) stageReceipt9Part2 (by decide +kernel)

private theorem stageReceipt9Part4 : prefixAmount stageRow9 (369/500) (17/5) 256 60 = 228054 :=
  section_step (off:=48) (len:=12) (v:=195488) (w:=32566) stageReceipt9Part3 (by decide +kernel)

private theorem stageReceipt9Part5 : prefixAmount stageRow9 (369/500) (17/5) 256 72 = 253847 :=
  section_step (off:=60) (len:=12) (v:=228054) (w:=25793) stageReceipt9Part4 (by decide +kernel)

private theorem stageReceipt9Part6 : prefixAmount stageRow9 (369/500) (17/5) 256 84 = 275053 :=
  section_step (off:=72) (len:=12) (v:=253847) (w:=21206) stageReceipt9Part5 (by decide +kernel)

private theorem stageReceipt9Part7 : prefixAmount stageRow9 (369/500) (17/5) 256 96 = 293295 :=
  section_step (off:=84) (len:=12) (v:=275053) (w:=18242) stageReceipt9Part6 (by decide +kernel)

private theorem stageReceipt9Part8 : prefixAmount stageRow9 (369/500) (17/5) 256 108 = 309792 :=
  section_step (off:=96) (len:=12) (v:=293295) (w:=16497) stageReceipt9Part7 (by decide +kernel)

private theorem stageReceipt9Part9 : prefixAmount stageRow9 (369/500) (17/5) 256 120 = 325523 :=
  section_step (off:=108) (len:=12) (v:=309792) (w:=15731) stageReceipt9Part8 (by decide +kernel)

private theorem stageReceipt9Part10 : prefixAmount stageRow9 (369/500) (17/5) 256 132 = 341739 :=
  section_step (off:=120) (len:=12) (v:=325523) (w:=16216) stageReceipt9Part9 (by decide +kernel)

private theorem stageReceipt9Part11 : prefixAmount stageRow9 (369/500) (17/5) 256 144 = 362194 :=
  section_step (off:=132) (len:=12) (v:=341739) (w:=20455) stageReceipt9Part10 (by decide +kernel)

private theorem stageReceipt9Part12 : prefixAmount stageRow9 (369/500) (17/5) 256 156 = 389780 :=
  section_step (off:=144) (len:=12) (v:=362194) (w:=27586) stageReceipt9Part11 (by decide +kernel)

private theorem stageReceipt9Part13 : prefixAmount stageRow9 (369/500) (17/5) 256 168 = 421408 :=
  section_step (off:=156) (len:=12) (v:=389780) (w:=31628) stageReceipt9Part12 (by decide +kernel)

private theorem stageReceipt9Part14 : prefixAmount stageRow9 (369/500) (17/5) 256 180 = 457370 :=
  section_step (off:=168) (len:=12) (v:=421408) (w:=35962) stageReceipt9Part13 (by decide +kernel)

private theorem stageReceipt9Part15 : prefixAmount stageRow9 (369/500) (17/5) 256 192 = 499211 :=
  section_step (off:=180) (len:=12) (v:=457370) (w:=41841) stageReceipt9Part14 (by decide +kernel)

private theorem stageReceipt9Part16 : prefixAmount stageRow9 (369/500) (17/5) 256 204 = 548820 :=
  section_step (off:=192) (len:=12) (v:=499211) (w:=49609) stageReceipt9Part15 (by decide +kernel)

private theorem stageReceipt9Part17 : prefixAmount stageRow9 (369/500) (17/5) 256 216 = 608506 :=
  section_step (off:=204) (len:=12) (v:=548820) (w:=59686) stageReceipt9Part16 (by decide +kernel)

private theorem stageReceipt9Part18 : prefixAmount stageRow9 (369/500) (17/5) 256 228 = 681059 :=
  section_step (off:=216) (len:=12) (v:=608506) (w:=72553) stageReceipt9Part17 (by decide +kernel)

private theorem stageReceipt9Part19 : prefixAmount stageRow9 (369/500) (17/5) 256 240 = 769785 :=
  section_step (off:=228) (len:=12) (v:=681059) (w:=88726) stageReceipt9Part18 (by decide +kernel)

private theorem stageReceipt9Part20 : prefixAmount stageRow9 (369/500) (17/5) 256 252 = 878453 :=
  section_step (off:=240) (len:=12) (v:=769785) (w:=108668) stageReceipt9Part19 (by decide +kernel)

private theorem stageReceipt9Part21 : prefixAmount stageRow9 (369/500) (17/5) 256 256 = 919810 :=
  section_step (off:=252) (len:=4) (v:=878453) (w:=41357) stageReceipt9Part20 (by decide +kernel)

private theorem stageReceipt9 : Good stageRow9 (369/500) (17/5) (933/1000) 256 :=
  of_section stageReceipt9Part21 (by decide +kernel)

private abbrev stageRow10 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(113589/2000),(71081/1000)⟩⟩

private theorem stageReceipt10Part0 : prefixAmount stageRow10 (369/500) (17/5) 64 12 = 233859 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=233859) (by rfl) (by decide +kernel)

private theorem stageReceipt10Part1 : prefixAmount stageRow10 (369/500) (17/5) 64 24 = 307489 :=
  section_step (off:=12) (len:=12) (v:=233859) (w:=73630) stageReceipt10Part0 (by decide +kernel)

private theorem stageReceipt10Part2 : prefixAmount stageRow10 (369/500) (17/5) 64 36 = 329892 :=
  section_step (off:=24) (len:=12) (v:=307489) (w:=22403) stageReceipt10Part1 (by decide +kernel)

private theorem stageReceipt10Part3 : prefixAmount stageRow10 (369/500) (17/5) 64 48 = 363828 :=
  section_step (off:=36) (len:=12) (v:=329892) (w:=33936) stageReceipt10Part2 (by decide +kernel)

private theorem stageReceipt10Part4 : prefixAmount stageRow10 (369/500) (17/5) 64 60 = 693034 :=
  section_step (off:=48) (len:=12) (v:=363828) (w:=329206) stageReceipt10Part3 (by decide +kernel)

private theorem stageReceipt10Part5 : prefixAmount stageRow10 (369/500) (17/5) 64 64 = 905809 :=
  section_step (off:=60) (len:=4) (v:=693034) (w:=212775) stageReceipt10Part4 (by decide +kernel)

private theorem stageReceipt10 : Good stageRow10 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt10Part5 (by decide +kernel)

private abbrev stageRow12 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(71081/1000),(49827/500)⟩⟩

private theorem stageReceipt12Part0 : prefixAmount stageRow12 (369/500) (17/5) 64 12 = 234337 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=234337) (by rfl) (by decide +kernel)

private theorem stageReceipt12Part1 : prefixAmount stageRow12 (369/500) (17/5) 64 24 = 274287 :=
  section_step (off:=12) (len:=12) (v:=234337) (w:=39950) stageReceipt12Part0 (by decide +kernel)

private theorem stageReceipt12Part2 : prefixAmount stageRow12 (369/500) (17/5) 64 36 = 281814 :=
  section_step (off:=24) (len:=12) (v:=274287) (w:=7527) stageReceipt12Part1 (by decide +kernel)

private theorem stageReceipt12Part3 : prefixAmount stageRow12 (369/500) (17/5) 64 48 = 293162 :=
  section_step (off:=36) (len:=12) (v:=281814) (w:=11348) stageReceipt12Part2 (by decide +kernel)

private theorem stageReceipt12Part4 : prefixAmount stageRow12 (369/500) (17/5) 64 60 = 591358 :=
  section_step (off:=48) (len:=12) (v:=293162) (w:=298196) stageReceipt12Part3 (by decide +kernel)

private theorem stageReceipt12Part5 : prefixAmount stageRow12 (369/500) (17/5) 64 64 = 875737 :=
  section_step (off:=60) (len:=4) (v:=591358) (w:=284379) stageReceipt12Part4 (by decide +kernel)

private theorem stageReceipt12 : Good stageRow12 (369/500) (17/5) (933/1000) 64 :=
  of_section stageReceipt12Part5 (by decide +kernel)

private abbrev stageRow14 : Borcea.InnerRatioGrid.Row := ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(49827/500),(784/5)⟩⟩

private theorem stageReceipt14Part0 : prefixAmount stageRow14 (369/500) (17/5) 256 12 = 72098 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=72098) (by rfl) (by decide +kernel)

private theorem stageReceipt14Part1 : prefixAmount stageRow14 (369/500) (17/5) 256 24 = 134183 :=
  section_step (off:=12) (len:=12) (v:=72098) (w:=62085) stageReceipt14Part0 (by decide +kernel)

private theorem stageReceipt14Part2 : prefixAmount stageRow14 (369/500) (17/5) 256 36 = 162533 :=
  section_step (off:=24) (len:=12) (v:=134183) (w:=28350) stageReceipt14Part1 (by decide +kernel)

private theorem stageReceipt14Part3 : prefixAmount stageRow14 (369/500) (17/5) 256 48 = 174413 :=
  section_step (off:=36) (len:=12) (v:=162533) (w:=11880) stageReceipt14Part2 (by decide +kernel)

private theorem stageReceipt14Part4 : prefixAmount stageRow14 (369/500) (17/5) 256 60 = 179453 :=
  section_step (off:=48) (len:=12) (v:=174413) (w:=5040) stageReceipt14Part3 (by decide +kernel)

private theorem stageReceipt14Part5 : prefixAmount stageRow14 (369/500) (17/5) 256 72 = 181691 :=
  section_step (off:=60) (len:=12) (v:=179453) (w:=2238) stageReceipt14Part4 (by decide +kernel)

private theorem stageReceipt14Part6 : prefixAmount stageRow14 (369/500) (17/5) 256 84 = 182746 :=
  section_step (off:=72) (len:=12) (v:=181691) (w:=1055) stageReceipt14Part5 (by decide +kernel)

private theorem stageReceipt14Part7 : prefixAmount stageRow14 (369/500) (17/5) 256 96 = 183279 :=
  section_step (off:=84) (len:=12) (v:=182746) (w:=533) stageReceipt14Part6 (by decide +kernel)

private theorem stageReceipt14Part8 : prefixAmount stageRow14 (369/500) (17/5) 256 108 = 183566 :=
  section_step (off:=96) (len:=12) (v:=183279) (w:=287) stageReceipt14Part7 (by decide +kernel)

private theorem stageReceipt14Part9 : prefixAmount stageRow14 (369/500) (17/5) 256 120 = 183735 :=
  section_step (off:=108) (len:=12) (v:=183566) (w:=169) stageReceipt14Part8 (by decide +kernel)

private theorem stageReceipt14Part10 : prefixAmount stageRow14 (369/500) (17/5) 256 132 = 183851 :=
  section_step (off:=120) (len:=12) (v:=183735) (w:=116) stageReceipt14Part9 (by decide +kernel)

private theorem stageReceipt14Part11 : prefixAmount stageRow14 (369/500) (17/5) 256 144 = 184011 :=
  section_step (off:=132) (len:=12) (v:=183851) (w:=160) stageReceipt14Part10 (by decide +kernel)

private theorem stageReceipt14Part12 : prefixAmount stageRow14 (369/500) (17/5) 256 156 = 184317 :=
  section_step (off:=144) (len:=12) (v:=184011) (w:=306) stageReceipt14Part11 (by decide +kernel)

private theorem stageReceipt14Part13 : prefixAmount stageRow14 (369/500) (17/5) 256 168 = 185044 :=
  section_step (off:=156) (len:=12) (v:=184317) (w:=727) stageReceipt14Part12 (by decide +kernel)

private theorem stageReceipt14Part14 : prefixAmount stageRow14 (369/500) (17/5) 256 180 = 187209 :=
  section_step (off:=168) (len:=12) (v:=185044) (w:=2165) stageReceipt14Part13 (by decide +kernel)

private theorem stageReceipt14Part15 : prefixAmount stageRow14 (369/500) (17/5) 256 192 = 195221 :=
  section_step (off:=180) (len:=12) (v:=187209) (w:=8012) stageReceipt14Part14 (by decide +kernel)

private theorem stageReceipt14Part16 : prefixAmount stageRow14 (369/500) (17/5) 256 204 = 229139 :=
  section_step (off:=192) (len:=12) (v:=195221) (w:=33918) stageReceipt14Part15 (by decide +kernel)

private theorem stageReceipt14Part17 : prefixAmount stageRow14 (369/500) (17/5) 256 216 = 288992 :=
  section_step (off:=204) (len:=12) (v:=229139) (w:=59853) stageReceipt14Part16 (by decide +kernel)

private theorem stageReceipt14Part18 : prefixAmount stageRow14 (369/500) (17/5) 256 228 = 385272 :=
  section_step (off:=216) (len:=12) (v:=288992) (w:=96280) stageReceipt14Part17 (by decide +kernel)

private theorem stageReceipt14Part19 : prefixAmount stageRow14 (369/500) (17/5) 256 240 = 540377 :=
  section_step (off:=228) (len:=12) (v:=385272) (w:=155105) stageReceipt14Part18 (by decide +kernel)

private theorem stageReceipt14Part20 : prefixAmount stageRow14 (369/500) (17/5) 256 252 = 787920 :=
  section_step (off:=240) (len:=12) (v:=540377) (w:=247543) stageReceipt14Part19 (by decide +kernel)

private theorem stageReceipt14Part21 : prefixAmount stageRow14 (369/500) (17/5) 256 256 = 898730 :=
  section_step (off:=252) (len:=4) (v:=787920) (w:=110810) stageReceipt14Part20 (by decide +kernel)

private theorem stageReceipt14 : Good stageRow14 (369/500) (17/5) (933/1000) 256 :=
  of_section stageReceipt14Part21 (by decide +kernel)

theorem stage1000Band10 : Covered ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(1/2)⟩,⟨(10627/250),(784/5)⟩⟩ (369/500) (17/5) (933/1000) :=
  cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (49827/500) _ _ _ _
    (cutMass _ _ _ (71081/1000) _ _ _ _
    (cutMass _ _ _ (113589/2000) _ _ _ _
    (cutRatio _ _ _ (1/4) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(1/4)⟩,⟨(10627/250),(113589/2000)⟩⟩ (369/500) (17/5) (933/1000) 128 stageReceipt1)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/4),(333333/1000000)⟩,⟨(10627/250),(113589/2000)⟩⟩ (369/500) (17/5) (933/1000) 128 stageReceipt2))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(113589/2000),(71081/1000)⟩⟩ (369/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(71081/1000),(49827/500)⟩⟩ (369/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(1/6),(333333/1000000)⟩,⟨(49827/500),(784/5)⟩⟩ (369/500) (17/5) (933/1000) 32 (by decide +kernel)))
    (cutMass _ _ _ (49827/500) _ _ _ _
    (cutMass _ _ _ (71081/1000) _ _ _ _
    (cutMass _ _ _ (113589/2000) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutMass _ _ _ (39721/800) _ _ _ _
    (cutRatio _ _ _ (3/8) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(3/8)⟩,⟨(10627/250),(39721/800)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt6)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(3/8),(416667/1000000)⟩,⟨(10627/250),(39721/800)⟩⟩ (369/500) (17/5) (933/1000) 128 stageReceipt7))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(39721/800),(113589/2000)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt8))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(10627/250),(113589/2000)⟩⟩ (369/500) (17/5) (933/1000) 256 stageReceipt9))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(113589/2000),(71081/1000)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt10)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(113589/2000),(71081/1000)⟩⟩ (369/500) (17/5) (933/1000) 32 (by decide +kernel))))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(71081/1000),(49827/500)⟩⟩ (369/500) (17/5) (933/1000) 64 stageReceipt12)
    (single ⟨⟨(6/25),(7/25)⟩,⟨(416667/1000000),(1/2)⟩,⟨(71081/1000),(49827/500)⟩⟩ (369/500) (17/5) (933/1000) 32 (by decide +kernel))))
    (single ⟨⟨(6/25),(7/25)⟩,⟨(333333/1000000),(1/2)⟩,⟨(49827/500),(784/5)⟩⟩ (369/500) (17/5) (933/1000) 256 stageReceipt14))

end Borcea.InnerSignedAnnulus.High

