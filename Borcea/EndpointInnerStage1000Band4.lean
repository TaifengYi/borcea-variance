import Borcea.EndpointInnerSignedHighGrid
import Borcea.EndpointInnerStageSection

namespace Borcea.InnerSignedAnnulus.High

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option linter.style.longLine false

open Borcea.InnerSignedAnnulus.High

private abbrev stageRow1 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(4951/200),(13003203/500000)⟩⟩

private theorem stageReceipt1Part0 : prefixAmount stageRow1 (967/1000) (17/5) 128 12 = 90213 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=90213) (by rfl) (by decide +kernel)

private theorem stageReceipt1Part1 : prefixAmount stageRow1 (967/1000) (17/5) 128 24 = 275549 :=
  section_step (off:=12) (len:=12) (v:=90213) (w:=185336) stageReceipt1Part0 (by decide +kernel)

private theorem stageReceipt1Part2 : prefixAmount stageRow1 (967/1000) (17/5) 128 36 = 468000 :=
  section_step (off:=24) (len:=12) (v:=275549) (w:=192451) stageReceipt1Part1 (by decide +kernel)

private theorem stageReceipt1Part3 : prefixAmount stageRow1 (967/1000) (17/5) 128 48 = 624287 :=
  section_step (off:=36) (len:=12) (v:=468000) (w:=156287) stageReceipt1Part2 (by decide +kernel)

private theorem stageReceipt1Part4 : prefixAmount stageRow1 (967/1000) (17/5) 128 60 = 732522 :=
  section_step (off:=48) (len:=12) (v:=624287) (w:=108235) stageReceipt1Part3 (by decide +kernel)

private theorem stageReceipt1Part5 : prefixAmount stageRow1 (967/1000) (17/5) 128 72 = 800994 :=
  section_step (off:=60) (len:=12) (v:=732522) (w:=68472) stageReceipt1Part4 (by decide +kernel)

private theorem stageReceipt1Part6 : prefixAmount stageRow1 (967/1000) (17/5) 128 84 = 847345 :=
  section_step (off:=72) (len:=12) (v:=800994) (w:=46351) stageReceipt1Part5 (by decide +kernel)

private theorem stageReceipt1Part7 : prefixAmount stageRow1 (967/1000) (17/5) 128 96 = 877891 :=
  section_step (off:=84) (len:=12) (v:=847345) (w:=30546) stageReceipt1Part6 (by decide +kernel)

private theorem stageReceipt1Part8 : prefixAmount stageRow1 (967/1000) (17/5) 128 108 = 898988 :=
  section_step (off:=96) (len:=12) (v:=877891) (w:=21097) stageReceipt1Part7 (by decide +kernel)

private theorem stageReceipt1Part9 : prefixAmount stageRow1 (967/1000) (17/5) 128 120 = 915346 :=
  section_step (off:=108) (len:=12) (v:=898988) (w:=16358) stageReceipt1Part8 (by decide +kernel)

private theorem stageReceipt1Part10 : prefixAmount stageRow1 (967/1000) (17/5) 128 128 = 924566 :=
  section_step (off:=120) (len:=8) (v:=915346) (w:=9220) stageReceipt1Part9 (by decide +kernel)

private theorem stageReceipt1 : Good stageRow1 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt1Part10 (by decide +kernel)

private abbrev stageRow2 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩

private theorem stageReceipt2Part0 : prefixAmount stageRow2 (967/1000) (17/5) 64 12 = 287582 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=287582) (by rfl) (by decide +kernel)

private theorem stageReceipt2Part1 : prefixAmount stageRow2 (967/1000) (17/5) 64 24 = 637508 :=
  section_step (off:=12) (len:=12) (v:=287582) (w:=349926) stageReceipt2Part0 (by decide +kernel)

private theorem stageReceipt2Part2 : prefixAmount stageRow2 (967/1000) (17/5) 64 36 = 805077 :=
  section_step (off:=24) (len:=12) (v:=637508) (w:=167569) stageReceipt2Part1 (by decide +kernel)

private theorem stageReceipt2Part3 : prefixAmount stageRow2 (967/1000) (17/5) 64 48 = 873438 :=
  section_step (off:=36) (len:=12) (v:=805077) (w:=68361) stageReceipt2Part2 (by decide +kernel)

private theorem stageReceipt2Part4 : prefixAmount stageRow2 (967/1000) (17/5) 64 60 = 905078 :=
  section_step (off:=48) (len:=12) (v:=873438) (w:=31640) stageReceipt2Part3 (by decide +kernel)

private theorem stageReceipt2Part5 : prefixAmount stageRow2 (967/1000) (17/5) 64 64 = 912673 :=
  section_step (off:=60) (len:=4) (v:=905078) (w:=7595) stageReceipt2Part4 (by decide +kernel)

private theorem stageReceipt2 : Good stageRow2 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt2Part5 (by decide +kernel)

private abbrev stageRow3 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩

private theorem stageReceipt3Part0 : prefixAmount stageRow3 (967/1000) (17/5) 64 12 = 306416 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=306416) (by rfl) (by decide +kernel)

private theorem stageReceipt3Part1 : prefixAmount stageRow3 (967/1000) (17/5) 64 24 = 663449 :=
  section_step (off:=12) (len:=12) (v:=306416) (w:=357033) stageReceipt3Part0 (by decide +kernel)

private theorem stageReceipt3Part2 : prefixAmount stageRow3 (967/1000) (17/5) 64 36 = 824405 :=
  section_step (off:=24) (len:=12) (v:=663449) (w:=160956) stageReceipt3Part1 (by decide +kernel)

private theorem stageReceipt3Part3 : prefixAmount stageRow3 (967/1000) (17/5) 64 48 = 886122 :=
  section_step (off:=36) (len:=12) (v:=824405) (w:=61717) stageReceipt3Part2 (by decide +kernel)

private theorem stageReceipt3Part4 : prefixAmount stageRow3 (967/1000) (17/5) 64 60 = 913230 :=
  section_step (off:=48) (len:=12) (v:=886122) (w:=27108) stageReceipt3Part3 (by decide +kernel)

private theorem stageReceipt3Part5 : prefixAmount stageRow3 (967/1000) (17/5) 64 64 = 919577 :=
  section_step (off:=60) (len:=4) (v:=913230) (w:=6347) stageReceipt3Part4 (by decide +kernel)

private theorem stageReceipt3 : Good stageRow3 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt3Part5 (by decide +kernel)

private abbrev stageRow4 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/4),(291667/1000000)⟩,⟨(4951/200),(27257813/1000000)⟩⟩

private theorem stageReceipt4Part0 : prefixAmount stageRow4 (967/1000) (17/5) 64 12 = 250323 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=250323) (by rfl) (by decide +kernel)

private theorem stageReceipt4Part1 : prefixAmount stageRow4 (967/1000) (17/5) 64 24 = 544104 :=
  section_step (off:=12) (len:=12) (v:=250323) (w:=293781) stageReceipt4Part0 (by decide +kernel)

private theorem stageReceipt4Part2 : prefixAmount stageRow4 (967/1000) (17/5) 64 36 = 719180 :=
  section_step (off:=24) (len:=12) (v:=544104) (w:=175076) stageReceipt4Part1 (by decide +kernel)

private theorem stageReceipt4Part3 : prefixAmount stageRow4 (967/1000) (17/5) 64 48 = 819324 :=
  section_step (off:=36) (len:=12) (v:=719180) (w:=100144) stageReceipt4Part2 (by decide +kernel)

private theorem stageReceipt4Part4 : prefixAmount stageRow4 (967/1000) (17/5) 64 60 = 891363 :=
  section_step (off:=48) (len:=12) (v:=819324) (w:=72039) stageReceipt4Part3 (by decide +kernel)

private theorem stageReceipt4Part5 : prefixAmount stageRow4 (967/1000) (17/5) 64 64 = 916268 :=
  section_step (off:=60) (len:=4) (v:=891363) (w:=24905) stageReceipt4Part4 (by decide +kernel)

private theorem stageReceipt4 : Good stageRow4 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt4Part5 (by decide +kernel)

private abbrev stageRow5 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(291667/1000000),(333333/1000000)⟩,⟨(4951/200),(13003203/500000)⟩⟩

private theorem stageReceipt5Part0 : prefixAmount stageRow5 (967/1000) (17/5) 64 12 = 220395 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=220395) (by rfl) (by decide +kernel)

private theorem stageReceipt5Part1 : prefixAmount stageRow5 (967/1000) (17/5) 64 24 = 468659 :=
  section_step (off:=12) (len:=12) (v:=220395) (w:=248264) stageReceipt5Part0 (by decide +kernel)

private theorem stageReceipt5Part2 : prefixAmount stageRow5 (967/1000) (17/5) 64 36 = 629812 :=
  section_step (off:=24) (len:=12) (v:=468659) (w:=161153) stageReceipt5Part1 (by decide +kernel)

private theorem stageReceipt5Part3 : prefixAmount stageRow5 (967/1000) (17/5) 64 48 = 746417 :=
  section_step (off:=36) (len:=12) (v:=629812) (w:=116605) stageReceipt5Part2 (by decide +kernel)

private theorem stageReceipt5Part4 : prefixAmount stageRow5 (967/1000) (17/5) 64 60 = 871590 :=
  section_step (off:=48) (len:=12) (v:=746417) (w:=125173) stageReceipt5Part3 (by decide +kernel)

private theorem stageReceipt5Part5 : prefixAmount stageRow5 (967/1000) (17/5) 64 64 = 932476 :=
  section_step (off:=60) (len:=4) (v:=871590) (w:=60886) stageReceipt5Part4 (by decide +kernel)

private theorem stageReceipt5 : Good stageRow5 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt5Part5 (by decide +kernel)

private abbrev stageRow7 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/4),(333333/1000000)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩

private theorem stageReceipt7Part0 : prefixAmount stageRow7 (967/1000) (17/5) 64 12 = 256409 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=256409) (by rfl) (by decide +kernel)

private theorem stageReceipt7Part1 : prefixAmount stageRow7 (967/1000) (17/5) 64 24 = 529573 :=
  section_step (off:=12) (len:=12) (v:=256409) (w:=273164) stageReceipt7Part0 (by decide +kernel)

private theorem stageReceipt7Part2 : prefixAmount stageRow7 (967/1000) (17/5) 64 36 = 676939 :=
  section_step (off:=24) (len:=12) (v:=529573) (w:=147366) stageReceipt7Part1 (by decide +kernel)

private theorem stageReceipt7Part3 : prefixAmount stageRow7 (967/1000) (17/5) 64 48 = 771362 :=
  section_step (off:=36) (len:=12) (v:=676939) (w:=94423) stageReceipt7Part2 (by decide +kernel)

private theorem stageReceipt7Part4 : prefixAmount stageRow7 (967/1000) (17/5) 64 60 = 870390 :=
  section_step (off:=48) (len:=12) (v:=771362) (w:=99028) stageReceipt7Part3 (by decide +kernel)

private theorem stageReceipt7Part5 : prefixAmount stageRow7 (967/1000) (17/5) 64 64 = 919605 :=
  section_step (off:=60) (len:=4) (v:=870390) (w:=49215) stageReceipt7Part4 (by decide +kernel)

private theorem stageReceipt7 : Good stageRow7 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt7Part5 (by decide +kernel)

private abbrev stageRow8 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(47617/1600),(27813/800)⟩⟩

private theorem stageReceipt8Part0 : prefixAmount stageRow8 (967/1000) (17/5) 64 12 = 341026 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=341026) (by rfl) (by decide +kernel)

private theorem stageReceipt8Part1 : prefixAmount stageRow8 (967/1000) (17/5) 64 24 = 705557 :=
  section_step (off:=12) (len:=12) (v:=341026) (w:=364531) stageReceipt8Part0 (by decide +kernel)

private theorem stageReceipt8Part2 : prefixAmount stageRow8 (967/1000) (17/5) 64 36 = 851254 :=
  section_step (off:=24) (len:=12) (v:=705557) (w:=145697) stageReceipt8Part1 (by decide +kernel)

private theorem stageReceipt8Part3 : prefixAmount stageRow8 (967/1000) (17/5) 64 48 = 900593 :=
  section_step (off:=36) (len:=12) (v:=851254) (w:=49339) stageReceipt8Part2 (by decide +kernel)

private theorem stageReceipt8Part4 : prefixAmount stageRow8 (967/1000) (17/5) 64 60 = 920100 :=
  section_step (off:=48) (len:=12) (v:=900593) (w:=19507) stageReceipt8Part3 (by decide +kernel)

private theorem stageReceipt8Part5 : prefixAmount stageRow8 (967/1000) (17/5) 64 64 = 924446 :=
  section_step (off:=60) (len:=4) (v:=920100) (w:=4346) stageReceipt8Part4 (by decide +kernel)

private theorem stageReceipt8 : Good stageRow8 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt8Part5 (by decide +kernel)

private abbrev stageRow10 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(27813/800),(12727/320)⟩⟩

private theorem stageReceipt10Part0 : prefixAmount stageRow10 (967/1000) (17/5) 64 12 = 354634 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=354634) (by rfl) (by decide +kernel)

private theorem stageReceipt10Part1 : prefixAmount stageRow10 (967/1000) (17/5) 64 24 = 674168 :=
  section_step (off:=12) (len:=12) (v:=354634) (w:=319534) stageReceipt10Part0 (by decide +kernel)

private theorem stageReceipt10Part2 : prefixAmount stageRow10 (967/1000) (17/5) 64 36 = 776214 :=
  section_step (off:=24) (len:=12) (v:=674168) (w:=102046) stageReceipt10Part1 (by decide +kernel)

private theorem stageReceipt10Part3 : prefixAmount stageRow10 (967/1000) (17/5) 64 48 = 821024 :=
  section_step (off:=36) (len:=12) (v:=776214) (w:=44810) stageReceipt10Part2 (by decide +kernel)

private theorem stageReceipt10Part4 : prefixAmount stageRow10 (967/1000) (17/5) 64 60 = 864794 :=
  section_step (off:=48) (len:=12) (v:=821024) (w:=43770) stageReceipt10Part3 (by decide +kernel)

private theorem stageReceipt10Part5 : prefixAmount stageRow10 (967/1000) (17/5) 64 64 = 887997 :=
  section_step (off:=60) (len:=4) (v:=864794) (w:=23203) stageReceipt10Part4 (by decide +kernel)

private theorem stageReceipt10 : Good stageRow10 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt10Part5 (by decide +kernel)

private abbrev stageRow12 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(354167/1000000)⟩,⟨(4951/200),(13003203/500000)⟩⟩

private theorem stageReceipt12Part0 : prefixAmount stageRow12 (967/1000) (17/5) 128 12 = 73930 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=73930) (by rfl) (by decide +kernel)

private theorem stageReceipt12Part1 : prefixAmount stageRow12 (967/1000) (17/5) 128 24 = 197581 :=
  section_step (off:=12) (len:=12) (v:=73930) (w:=123651) stageReceipt12Part0 (by decide +kernel)

private theorem stageReceipt12Part2 : prefixAmount stageRow12 (967/1000) (17/5) 128 36 = 313941 :=
  section_step (off:=24) (len:=12) (v:=197581) (w:=116360) stageReceipt12Part1 (by decide +kernel)

private theorem stageReceipt12Part3 : prefixAmount stageRow12 (967/1000) (17/5) 128 48 = 412512 :=
  section_step (off:=36) (len:=12) (v:=313941) (w:=98571) stageReceipt12Part2 (by decide +kernel)

private theorem stageReceipt12Part4 : prefixAmount stageRow12 (967/1000) (17/5) 128 60 = 494726 :=
  section_step (off:=48) (len:=12) (v:=412512) (w:=82214) stageReceipt12Part3 (by decide +kernel)

private theorem stageReceipt12Part5 : prefixAmount stageRow12 (967/1000) (17/5) 128 72 = 565090 :=
  section_step (off:=60) (len:=12) (v:=494726) (w:=70364) stageReceipt12Part4 (by decide +kernel)

private theorem stageReceipt12Part6 : prefixAmount stageRow12 (967/1000) (17/5) 128 84 = 629943 :=
  section_step (off:=72) (len:=12) (v:=565090) (w:=64853) stageReceipt12Part5 (by decide +kernel)

private theorem stageReceipt12Part7 : prefixAmount stageRow12 (967/1000) (17/5) 128 96 = 693031 :=
  section_step (off:=84) (len:=12) (v:=629943) (w:=63088) stageReceipt12Part6 (by decide +kernel)

private theorem stageReceipt12Part8 : prefixAmount stageRow12 (967/1000) (17/5) 128 108 = 764174 :=
  section_step (off:=96) (len:=12) (v:=693031) (w:=71143) stageReceipt12Part7 (by decide +kernel)

private theorem stageReceipt12Part9 : prefixAmount stageRow12 (967/1000) (17/5) 128 120 = 859906 :=
  section_step (off:=108) (len:=12) (v:=764174) (w:=95732) stageReceipt12Part8 (by decide +kernel)

private theorem stageReceipt12Part10 : prefixAmount stageRow12 (967/1000) (17/5) 128 128 = 929282 :=
  section_step (off:=120) (len:=8) (v:=859906) (w:=69376) stageReceipt12Part9 (by decide +kernel)

private theorem stageReceipt12 : Good stageRow12 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt12Part10 (by decide +kernel)

private abbrev stageRow13 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(354167/1000000),(3/8)⟩,⟨(4951/200),(13003203/500000)⟩⟩

private theorem stageReceipt13Part0 : prefixAmount stageRow13 (967/1000) (17/5) 256 12 = 22484 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=22484) (by rfl) (by decide +kernel)

private theorem stageReceipt13Part1 : prefixAmount stageRow13 (967/1000) (17/5) 256 24 = 70952 :=
  section_step (off:=12) (len:=12) (v:=22484) (w:=48468) stageReceipt13Part0 (by decide +kernel)

private theorem stageReceipt13Part2 : prefixAmount stageRow13 (967/1000) (17/5) 256 36 = 128418 :=
  section_step (off:=24) (len:=12) (v:=70952) (w:=57466) stageReceipt13Part1 (by decide +kernel)

private theorem stageReceipt13Part3 : prefixAmount stageRow13 (967/1000) (17/5) 256 48 = 186867 :=
  section_step (off:=36) (len:=12) (v:=128418) (w:=58449) stageReceipt13Part2 (by decide +kernel)

private theorem stageReceipt13Part4 : prefixAmount stageRow13 (967/1000) (17/5) 256 60 = 242768 :=
  section_step (off:=48) (len:=12) (v:=186867) (w:=55901) stageReceipt13Part3 (by decide +kernel)

private theorem stageReceipt13Part5 : prefixAmount stageRow13 (967/1000) (17/5) 256 72 = 294817 :=
  section_step (off:=60) (len:=12) (v:=242768) (w:=52049) stageReceipt13Part4 (by decide +kernel)

private theorem stageReceipt13Part6 : prefixAmount stageRow13 (967/1000) (17/5) 256 84 = 342783 :=
  section_step (off:=72) (len:=12) (v:=294817) (w:=47966) stageReceipt13Part5 (by decide +kernel)

private theorem stageReceipt13Part7 : prefixAmount stageRow13 (967/1000) (17/5) 256 96 = 386932 :=
  section_step (off:=84) (len:=12) (v:=342783) (w:=44149) stageReceipt13Part6 (by decide +kernel)

private theorem stageReceipt13Part8 : prefixAmount stageRow13 (967/1000) (17/5) 256 108 = 427736 :=
  section_step (off:=96) (len:=12) (v:=386932) (w:=40804) stageReceipt13Part7 (by decide +kernel)

private theorem stageReceipt13Part9 : prefixAmount stageRow13 (967/1000) (17/5) 256 120 = 465730 :=
  section_step (off:=108) (len:=12) (v:=427736) (w:=37994) stageReceipt13Part8 (by decide +kernel)

private theorem stageReceipt13Part10 : prefixAmount stageRow13 (967/1000) (17/5) 256 132 = 501504 :=
  section_step (off:=120) (len:=12) (v:=465730) (w:=35774) stageReceipt13Part9 (by decide +kernel)

private theorem stageReceipt13Part11 : prefixAmount stageRow13 (967/1000) (17/5) 256 144 = 536229 :=
  section_step (off:=132) (len:=12) (v:=501504) (w:=34725) stageReceipt13Part10 (by decide +kernel)

private theorem stageReceipt13Part12 : prefixAmount stageRow13 (967/1000) (17/5) 256 156 = 570661 :=
  section_step (off:=144) (len:=12) (v:=536229) (w:=34432) stageReceipt13Part11 (by decide +kernel)

private theorem stageReceipt13Part13 : prefixAmount stageRow13 (967/1000) (17/5) 256 168 = 605395 :=
  section_step (off:=156) (len:=12) (v:=570661) (w:=34734) stageReceipt13Part12 (by decide +kernel)

private theorem stageReceipt13Part14 : prefixAmount stageRow13 (967/1000) (17/5) 256 180 = 641050 :=
  section_step (off:=168) (len:=12) (v:=605395) (w:=35655) stageReceipt13Part13 (by decide +kernel)

private theorem stageReceipt13Part15 : prefixAmount stageRow13 (967/1000) (17/5) 256 192 = 678329 :=
  section_step (off:=180) (len:=12) (v:=641050) (w:=37279) stageReceipt13Part14 (by decide +kernel)

private theorem stageReceipt13Part16 : prefixAmount stageRow13 (967/1000) (17/5) 256 204 = 719823 :=
  section_step (off:=192) (len:=12) (v:=678329) (w:=41494) stageReceipt13Part15 (by decide +kernel)

private theorem stageReceipt13Part17 : prefixAmount stageRow13 (967/1000) (17/5) 256 216 = 765602 :=
  section_step (off:=204) (len:=12) (v:=719823) (w:=45779) stageReceipt13Part16 (by decide +kernel)

private theorem stageReceipt13Part18 : prefixAmount stageRow13 (967/1000) (17/5) 256 228 = 812448 :=
  section_step (off:=216) (len:=12) (v:=765602) (w:=46846) stageReceipt13Part17 (by decide +kernel)

private theorem stageReceipt13Part19 : prefixAmount stageRow13 (967/1000) (17/5) 256 240 = 860629 :=
  section_step (off:=228) (len:=12) (v:=812448) (w:=48181) stageReceipt13Part18 (by decide +kernel)

private theorem stageReceipt13Part20 : prefixAmount stageRow13 (967/1000) (17/5) 256 252 = 910382 :=
  section_step (off:=240) (len:=12) (v:=860629) (w:=49753) stageReceipt13Part19 (by decide +kernel)

private theorem stageReceipt13Part21 : prefixAmount stageRow13 (967/1000) (17/5) 256 256 = 927352 :=
  section_step (off:=252) (len:=4) (v:=910382) (w:=16970) stageReceipt13Part20 (by decide +kernel)

private theorem stageReceipt13 : Good stageRow13 (967/1000) (17/5) (933/1000) 256 :=
  of_section stageReceipt13Part21 (by decide +kernel)

private abbrev stageRow14 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩

private theorem stageReceipt14Part0 : prefixAmount stageRow14 (967/1000) (17/5) 128 12 = 75817 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=75817) (by rfl) (by decide +kernel)

private theorem stageReceipt14Part1 : prefixAmount stageRow14 (967/1000) (17/5) 128 24 = 198849 :=
  section_step (off:=12) (len:=12) (v:=75817) (w:=123032) stageReceipt14Part0 (by decide +kernel)

private theorem stageReceipt14Part2 : prefixAmount stageRow14 (967/1000) (17/5) 128 36 = 311211 :=
  section_step (off:=24) (len:=12) (v:=198849) (w:=112362) stageReceipt14Part1 (by decide +kernel)

private theorem stageReceipt14Part3 : prefixAmount stageRow14 (967/1000) (17/5) 128 48 = 403915 :=
  section_step (off:=36) (len:=12) (v:=311211) (w:=92704) stageReceipt14Part2 (by decide +kernel)

private theorem stageReceipt14Part4 : prefixAmount stageRow14 (967/1000) (17/5) 128 60 = 479489 :=
  section_step (off:=48) (len:=12) (v:=403915) (w:=75574) stageReceipt14Part3 (by decide +kernel)

private theorem stageReceipt14Part5 : prefixAmount stageRow14 (967/1000) (17/5) 128 72 = 543677 :=
  section_step (off:=60) (len:=12) (v:=479489) (w:=64188) stageReceipt14Part4 (by decide +kernel)

private theorem stageReceipt14Part6 : prefixAmount stageRow14 (967/1000) (17/5) 128 84 = 605669 :=
  section_step (off:=72) (len:=12) (v:=543677) (w:=61992) stageReceipt14Part5 (by decide +kernel)

private theorem stageReceipt14Part7 : prefixAmount stageRow14 (967/1000) (17/5) 128 96 = 670589 :=
  section_step (off:=84) (len:=12) (v:=605669) (w:=64920) stageReceipt14Part6 (by decide +kernel)

private theorem stageReceipt14Part8 : prefixAmount stageRow14 (967/1000) (17/5) 128 108 = 752330 :=
  section_step (off:=96) (len:=12) (v:=670589) (w:=81741) stageReceipt14Part7 (by decide +kernel)

private theorem stageReceipt14Part9 : prefixAmount stageRow14 (967/1000) (17/5) 128 120 = 856303 :=
  section_step (off:=108) (len:=12) (v:=752330) (w:=103973) stageReceipt14Part8 (by decide +kernel)

private theorem stageReceipt14Part10 : prefixAmount stageRow14 (967/1000) (17/5) 128 128 = 928439 :=
  section_step (off:=120) (len:=8) (v:=856303) (w:=72136) stageReceipt14Part9 (by decide +kernel)

private theorem stageReceipt14 : Good stageRow14 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt14Part10 (by decide +kernel)

private abbrev stageRow15 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(4951/200),(13003203/500000)⟩⟩

private theorem stageReceipt15Part0 : prefixAmount stageRow15 (967/1000) (17/5) 128 12 = 70405 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=70405) (by rfl) (by decide +kernel)

private theorem stageReceipt15Part1 : prefixAmount stageRow15 (967/1000) (17/5) 128 24 = 182203 :=
  section_step (off:=12) (len:=12) (v:=70405) (w:=111798) stageReceipt15Part0 (by decide +kernel)

private theorem stageReceipt15Part2 : prefixAmount stageRow15 (967/1000) (17/5) 128 36 = 284814 :=
  section_step (off:=24) (len:=12) (v:=182203) (w:=102611) stageReceipt15Part1 (by decide +kernel)

private theorem stageReceipt15Part3 : prefixAmount stageRow15 (967/1000) (17/5) 128 48 = 372674 :=
  section_step (off:=36) (len:=12) (v:=284814) (w:=87860) stageReceipt15Part2 (by decide +kernel)

private theorem stageReceipt15Part4 : prefixAmount stageRow15 (967/1000) (17/5) 128 60 = 449496 :=
  section_step (off:=48) (len:=12) (v:=372674) (w:=76822) stageReceipt15Part3 (by decide +kernel)

private theorem stageReceipt15Part5 : prefixAmount stageRow15 (967/1000) (17/5) 128 72 = 521823 :=
  section_step (off:=60) (len:=12) (v:=449496) (w:=72327) stageReceipt15Part4 (by decide +kernel)

private theorem stageReceipt15Part6 : prefixAmount stageRow15 (967/1000) (17/5) 128 84 = 600749 :=
  section_step (off:=72) (len:=12) (v:=521823) (w:=78926) stageReceipt15Part5 (by decide +kernel)

private theorem stageReceipt15Part7 : prefixAmount stageRow15 (967/1000) (17/5) 128 96 = 682870 :=
  section_step (off:=84) (len:=12) (v:=600749) (w:=82121) stageReceipt15Part6 (by decide +kernel)

private theorem stageReceipt15Part8 : prefixAmount stageRow15 (967/1000) (17/5) 128 108 = 768710 :=
  section_step (off:=96) (len:=12) (v:=682870) (w:=85840) stageReceipt15Part7 (by decide +kernel)

private theorem stageReceipt15Part9 : prefixAmount stageRow15 (967/1000) (17/5) 128 120 = 861650 :=
  section_step (off:=108) (len:=12) (v:=768710) (w:=92940) stageReceipt15Part8 (by decide +kernel)

private theorem stageReceipt15Part10 : prefixAmount stageRow15 (967/1000) (17/5) 128 128 = 929207 :=
  section_step (off:=120) (len:=8) (v:=861650) (w:=67557) stageReceipt15Part9 (by decide +kernel)

private theorem stageReceipt15 : Good stageRow15 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt15Part10 (by decide +kernel)

private abbrev stageRow16 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩

private theorem stageReceipt16Part0 : prefixAmount stageRow16 (967/1000) (17/5) 64 12 = 189044 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=189044) (by rfl) (by decide +kernel)

private theorem stageReceipt16Part1 : prefixAmount stageRow16 (967/1000) (17/5) 64 24 = 373976 :=
  section_step (off:=12) (len:=12) (v:=189044) (w:=184932) stageReceipt16Part0 (by decide +kernel)

private theorem stageReceipt16Part2 : prefixAmount stageRow16 (967/1000) (17/5) 64 36 = 511427 :=
  section_step (off:=24) (len:=12) (v:=373976) (w:=137451) stageReceipt16Part1 (by decide +kernel)

private theorem stageReceipt16Part3 : prefixAmount stageRow16 (967/1000) (17/5) 64 48 = 667164 :=
  section_step (off:=36) (len:=12) (v:=511427) (w:=155737) stageReceipt16Part2 (by decide +kernel)

private theorem stageReceipt16Part4 : prefixAmount stageRow16 (967/1000) (17/5) 64 60 = 855878 :=
  section_step (off:=48) (len:=12) (v:=667164) (w:=188714) stageReceipt16Part3 (by decide +kernel)

private theorem stageReceipt16Part5 : prefixAmount stageRow16 (967/1000) (17/5) 64 64 = 929963 :=
  section_step (off:=60) (len:=4) (v:=855878) (w:=74085) stageReceipt16Part4 (by decide +kernel)

private theorem stageReceipt16 : Good stageRow16 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt16Part5 (by decide +kernel)

private abbrev stageRow17 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(4951/200),(27257813/1000000)⟩⟩

private theorem stageReceipt17Part0 : prefixAmount stageRow17 (967/1000) (17/5) 64 12 = 182526 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=182526) (by rfl) (by decide +kernel)

private theorem stageReceipt17Part1 : prefixAmount stageRow17 (967/1000) (17/5) 64 24 = 363412 :=
  section_step (off:=12) (len:=12) (v:=182526) (w:=180886) stageReceipt17Part0 (by decide +kernel)

private theorem stageReceipt17Part2 : prefixAmount stageRow17 (967/1000) (17/5) 64 36 = 512976 :=
  section_step (off:=24) (len:=12) (v:=363412) (w:=149564) stageReceipt17Part1 (by decide +kernel)

private theorem stageReceipt17Part3 : prefixAmount stageRow17 (967/1000) (17/5) 64 48 = 657812 :=
  section_step (off:=36) (len:=12) (v:=512976) (w:=144836) stageReceipt17Part2 (by decide +kernel)

private theorem stageReceipt17Part4 : prefixAmount stageRow17 (967/1000) (17/5) 64 60 = 832465 :=
  section_step (off:=48) (len:=12) (v:=657812) (w:=174653) stageReceipt17Part3 (by decide +kernel)

private theorem stageReceipt17Part5 : prefixAmount stageRow17 (967/1000) (17/5) 64 64 = 905486 :=
  section_step (off:=60) (len:=4) (v:=832465) (w:=73021) stageReceipt17Part4 (by decide +kernel)

private theorem stageReceipt17 : Good stageRow17 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt17Part5 (by decide +kernel)

private abbrev stageRow18 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩

private theorem stageReceipt18Part0 : prefixAmount stageRow18 (967/1000) (17/5) 128 12 = 80998 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=80998) (by rfl) (by decide +kernel)

private theorem stageReceipt18Part1 : prefixAmount stageRow18 (967/1000) (17/5) 128 24 = 208527 :=
  section_step (off:=12) (len:=12) (v:=80998) (w:=127529) stageReceipt18Part0 (by decide +kernel)

private theorem stageReceipt18Part2 : prefixAmount stageRow18 (967/1000) (17/5) 128 36 = 321565 :=
  section_step (off:=24) (len:=12) (v:=208527) (w:=113038) stageReceipt18Part1 (by decide +kernel)

private theorem stageReceipt18Part3 : prefixAmount stageRow18 (967/1000) (17/5) 128 48 = 412393 :=
  section_step (off:=36) (len:=12) (v:=321565) (w:=90828) stageReceipt18Part2 (by decide +kernel)

private theorem stageReceipt18Part4 : prefixAmount stageRow18 (967/1000) (17/5) 128 60 = 484761 :=
  section_step (off:=48) (len:=12) (v:=412393) (w:=72368) stageReceipt18Part3 (by decide +kernel)

private theorem stageReceipt18Part5 : prefixAmount stageRow18 (967/1000) (17/5) 128 72 = 545097 :=
  section_step (off:=60) (len:=12) (v:=484761) (w:=60336) stageReceipt18Part4 (by decide +kernel)

private theorem stageReceipt18Part6 : prefixAmount stageRow18 (967/1000) (17/5) 128 84 = 602751 :=
  section_step (off:=72) (len:=12) (v:=545097) (w:=57654) stageReceipt18Part5 (by decide +kernel)

private theorem stageReceipt18Part7 : prefixAmount stageRow18 (967/1000) (17/5) 128 96 = 662787 :=
  section_step (off:=84) (len:=12) (v:=602751) (w:=60036) stageReceipt18Part6 (by decide +kernel)

private theorem stageReceipt18Part8 : prefixAmount stageRow18 (967/1000) (17/5) 128 108 = 738701 :=
  section_step (off:=96) (len:=12) (v:=662787) (w:=75914) stageReceipt18Part7 (by decide +kernel)

private theorem stageReceipt18Part9 : prefixAmount stageRow18 (967/1000) (17/5) 128 120 = 846728 :=
  section_step (off:=108) (len:=12) (v:=738701) (w:=108027) stageReceipt18Part8 (by decide +kernel)

private theorem stageReceipt18Part10 : prefixAmount stageRow18 (967/1000) (17/5) 128 128 = 924860 :=
  section_step (off:=120) (len:=8) (v:=846728) (w:=78132) stageReceipt18Part9 (by decide +kernel)

private theorem stageReceipt18 : Good stageRow18 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt18Part10 (by decide +kernel)

private abbrev stageRow19 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩

private theorem stageReceipt19Part0 : prefixAmount stageRow19 (967/1000) (17/5) 128 12 = 76786 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=76786) (by rfl) (by decide +kernel)

private theorem stageReceipt19Part1 : prefixAmount stageRow19 (967/1000) (17/5) 128 24 = 190954 :=
  section_step (off:=12) (len:=12) (v:=76786) (w:=114168) stageReceipt19Part0 (by decide +kernel)

private theorem stageReceipt19Part2 : prefixAmount stageRow19 (967/1000) (17/5) 128 36 = 289381 :=
  section_step (off:=24) (len:=12) (v:=190954) (w:=98427) stageReceipt19Part1 (by decide +kernel)

private theorem stageReceipt19Part3 : prefixAmount stageRow19 (967/1000) (17/5) 128 48 = 369397 :=
  section_step (off:=36) (len:=12) (v:=289381) (w:=80016) stageReceipt19Part2 (by decide +kernel)

private theorem stageReceipt19Part4 : prefixAmount stageRow19 (967/1000) (17/5) 128 60 = 436544 :=
  section_step (off:=48) (len:=12) (v:=369397) (w:=67147) stageReceipt19Part3 (by decide +kernel)

private theorem stageReceipt19Part5 : prefixAmount stageRow19 (967/1000) (17/5) 128 72 = 497979 :=
  section_step (off:=60) (len:=12) (v:=436544) (w:=61435) stageReceipt19Part4 (by decide +kernel)

private theorem stageReceipt19Part6 : prefixAmount stageRow19 (967/1000) (17/5) 128 84 = 565303 :=
  section_step (off:=72) (len:=12) (v:=497979) (w:=67324) stageReceipt19Part5 (by decide +kernel)

private theorem stageReceipt19Part7 : prefixAmount stageRow19 (967/1000) (17/5) 128 96 = 644815 :=
  section_step (off:=84) (len:=12) (v:=565303) (w:=79512) stageReceipt19Part6 (by decide +kernel)

private theorem stageReceipt19Part8 : prefixAmount stageRow19 (967/1000) (17/5) 128 108 = 732040 :=
  section_step (off:=96) (len:=12) (v:=644815) (w:=87225) stageReceipt19Part7 (by decide +kernel)

private theorem stageReceipt19Part9 : prefixAmount stageRow19 (967/1000) (17/5) 128 120 = 831417 :=
  section_step (off:=108) (len:=12) (v:=732040) (w:=99377) stageReceipt19Part8 (by decide +kernel)

private theorem stageReceipt19Part10 : prefixAmount stageRow19 (967/1000) (17/5) 128 128 = 907313 :=
  section_step (off:=120) (len:=8) (v:=831417) (w:=75896) stageReceipt19Part9 (by decide +kernel)

private theorem stageReceipt19 : Good stageRow19 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt19Part10 (by decide +kernel)

private abbrev stageRow21 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(47617/1600),(16131719/500000)⟩⟩

private theorem stageReceipt21Part0 : prefixAmount stageRow21 (967/1000) (17/5) 128 12 = 84095 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=84095) (by rfl) (by decide +kernel)

private theorem stageReceipt21Part1 : prefixAmount stageRow21 (967/1000) (17/5) 128 24 = 208745 :=
  section_step (off:=12) (len:=12) (v:=84095) (w:=124650) stageReceipt21Part0 (by decide +kernel)

private theorem stageReceipt21Part2 : prefixAmount stageRow21 (967/1000) (17/5) 128 36 = 312803 :=
  section_step (off:=24) (len:=12) (v:=208745) (w:=104058) stageReceipt21Part1 (by decide +kernel)

private theorem stageReceipt21Part3 : prefixAmount stageRow21 (967/1000) (17/5) 128 48 = 392112 :=
  section_step (off:=36) (len:=12) (v:=312803) (w:=79309) stageReceipt21Part2 (by decide +kernel)

private theorem stageReceipt21Part4 : prefixAmount stageRow21 (967/1000) (17/5) 128 60 = 452477 :=
  section_step (off:=48) (len:=12) (v:=392112) (w:=60365) stageReceipt21Part3 (by decide +kernel)

private theorem stageReceipt21Part5 : prefixAmount stageRow21 (967/1000) (17/5) 128 72 = 502257 :=
  section_step (off:=60) (len:=12) (v:=452477) (w:=49780) stageReceipt21Part4 (by decide +kernel)

private theorem stageReceipt21Part6 : prefixAmount stageRow21 (967/1000) (17/5) 128 84 = 555965 :=
  section_step (off:=72) (len:=12) (v:=502257) (w:=53708) stageReceipt21Part5 (by decide +kernel)

private theorem stageReceipt21Part7 : prefixAmount stageRow21 (967/1000) (17/5) 128 96 = 623699 :=
  section_step (off:=84) (len:=12) (v:=555965) (w:=67734) stageReceipt21Part6 (by decide +kernel)

private theorem stageReceipt21Part8 : prefixAmount stageRow21 (967/1000) (17/5) 128 108 = 721522 :=
  section_step (off:=96) (len:=12) (v:=623699) (w:=97823) stageReceipt21Part7 (by decide +kernel)

private theorem stageReceipt21Part9 : prefixAmount stageRow21 (967/1000) (17/5) 128 120 = 834309 :=
  section_step (off:=108) (len:=12) (v:=721522) (w:=112787) stageReceipt21Part8 (by decide +kernel)

private theorem stageReceipt21Part10 : prefixAmount stageRow21 (967/1000) (17/5) 128 128 = 917677 :=
  section_step (off:=120) (len:=8) (v:=834309) (w:=83368) stageReceipt21Part9 (by decide +kernel)

private theorem stageReceipt21 : Good stageRow21 (967/1000) (17/5) (933/1000) 128 :=
  of_section stageReceipt21Part10 (by decide +kernel)

private abbrev stageRow22 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(16131719/500000),(27813/800)⟩⟩

private theorem stageReceipt22Part0 : prefixAmount stageRow22 (967/1000) (17/5) 64 12 = 216223 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=216223) (by rfl) (by decide +kernel)

private theorem stageReceipt22Part1 : prefixAmount stageRow22 (967/1000) (17/5) 64 24 = 385269 :=
  section_step (off:=12) (len:=12) (v:=216223) (w:=169046) stageReceipt22Part0 (by decide +kernel)

private theorem stageReceipt22Part2 : prefixAmount stageRow22 (967/1000) (17/5) 64 36 = 476904 :=
  section_step (off:=24) (len:=12) (v:=385269) (w:=91635) stageReceipt22Part1 (by decide +kernel)

private theorem stageReceipt22Part3 : prefixAmount stageRow22 (967/1000) (17/5) 64 48 = 574637 :=
  section_step (off:=36) (len:=12) (v:=476904) (w:=97733) stageReceipt22Part2 (by decide +kernel)

private theorem stageReceipt22Part4 : prefixAmount stageRow22 (967/1000) (17/5) 64 60 = 786419 :=
  section_step (off:=48) (len:=12) (v:=574637) (w:=211782) stageReceipt22Part3 (by decide +kernel)

private theorem stageReceipt22Part5 : prefixAmount stageRow22 (967/1000) (17/5) 64 64 = 879967 :=
  section_step (off:=60) (len:=4) (v:=786419) (w:=93548) stageReceipt22Part4 (by decide +kernel)

private theorem stageReceipt22 : Good stageRow22 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt22Part5 (by decide +kernel)

private abbrev stageRow23 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(47617/1600),(27813/800)⟩⟩

private theorem stageReceipt23Part0 : prefixAmount stageRow23 (967/1000) (17/5) 64 12 = 194367 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=194367) (by rfl) (by decide +kernel)

private theorem stageReceipt23Part1 : prefixAmount stageRow23 (967/1000) (17/5) 64 24 = 346042 :=
  section_step (off:=12) (len:=12) (v:=194367) (w:=151675) stageReceipt23Part0 (by decide +kernel)

private theorem stageReceipt23Part2 : prefixAmount stageRow23 (967/1000) (17/5) 64 36 = 458160 :=
  section_step (off:=24) (len:=12) (v:=346042) (w:=112118) stageReceipt23Part1 (by decide +kernel)

private theorem stageReceipt23Part3 : prefixAmount stageRow23 (967/1000) (17/5) 64 48 = 584210 :=
  section_step (off:=36) (len:=12) (v:=458160) (w:=126050) stageReceipt23Part2 (by decide +kernel)

private theorem stageReceipt23Part4 : prefixAmount stageRow23 (967/1000) (17/5) 64 60 = 766774 :=
  section_step (off:=48) (len:=12) (v:=584210) (w:=182564) stageReceipt23Part3 (by decide +kernel)

private theorem stageReceipt23Part5 : prefixAmount stageRow23 (967/1000) (17/5) 64 64 = 856682 :=
  section_step (off:=60) (len:=4) (v:=766774) (w:=89908) stageReceipt23Part4 (by decide +kernel)

private theorem stageReceipt23 : Good stageRow23 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt23Part5 (by decide +kernel)

private abbrev stageRow24 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(27813/800),(17911/400)⟩⟩

private theorem stageReceipt24Part0 : prefixAmount stageRow24 (967/1000) (17/5) 256 12 = 35801 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=35801) (by rfl) (by decide +kernel)

private theorem stageReceipt24Part1 : prefixAmount stageRow24 (967/1000) (17/5) 256 24 = 104807 :=
  section_step (off:=12) (len:=12) (v:=35801) (w:=69006) stageReceipt24Part0 (by decide +kernel)

private theorem stageReceipt24Part2 : prefixAmount stageRow24 (967/1000) (17/5) 256 36 = 177337 :=
  section_step (off:=24) (len:=12) (v:=104807) (w:=72530) stageReceipt24Part1 (by decide +kernel)

private theorem stageReceipt24Part3 : prefixAmount stageRow24 (967/1000) (17/5) 256 48 = 242898 :=
  section_step (off:=36) (len:=12) (v:=177337) (w:=65561) stageReceipt24Part2 (by decide +kernel)

private theorem stageReceipt24Part4 : prefixAmount stageRow24 (967/1000) (17/5) 256 60 = 298813 :=
  section_step (off:=48) (len:=12) (v:=242898) (w:=55915) stageReceipt24Part3 (by decide +kernel)

private theorem stageReceipt24Part5 : prefixAmount stageRow24 (967/1000) (17/5) 256 72 = 345386 :=
  section_step (off:=60) (len:=12) (v:=298813) (w:=46573) stageReceipt24Part4 (by decide +kernel)

private theorem stageReceipt24Part6 : prefixAmount stageRow24 (967/1000) (17/5) 256 84 = 383901 :=
  section_step (off:=72) (len:=12) (v:=345386) (w:=38515) stageReceipt24Part5 (by decide +kernel)

private theorem stageReceipt24Part7 : prefixAmount stageRow24 (967/1000) (17/5) 256 96 = 415803 :=
  section_step (off:=84) (len:=12) (v:=383901) (w:=31902) stageReceipt24Part6 (by decide +kernel)

private theorem stageReceipt24Part8 : prefixAmount stageRow24 (967/1000) (17/5) 256 108 = 442405 :=
  section_step (off:=96) (len:=12) (v:=415803) (w:=26602) stageReceipt24Part7 (by decide +kernel)

private theorem stageReceipt24Part9 : prefixAmount stageRow24 (967/1000) (17/5) 256 120 = 464804 :=
  section_step (off:=108) (len:=12) (v:=442405) (w:=22399) stageReceipt24Part8 (by decide +kernel)

private theorem stageReceipt24Part10 : prefixAmount stageRow24 (967/1000) (17/5) 256 132 = 484041 :=
  section_step (off:=120) (len:=12) (v:=464804) (w:=19237) stageReceipt24Part9 (by decide +kernel)

private theorem stageReceipt24Part11 : prefixAmount stageRow24 (967/1000) (17/5) 256 144 = 502685 :=
  section_step (off:=132) (len:=12) (v:=484041) (w:=18644) stageReceipt24Part10 (by decide +kernel)

private theorem stageReceipt24Part12 : prefixAmount stageRow24 (967/1000) (17/5) 256 156 = 522014 :=
  section_step (off:=144) (len:=12) (v:=502685) (w:=19329) stageReceipt24Part11 (by decide +kernel)

private theorem stageReceipt24Part13 : prefixAmount stageRow24 (967/1000) (17/5) 256 168 = 542922 :=
  section_step (off:=156) (len:=12) (v:=522014) (w:=20908) stageReceipt24Part12 (by decide +kernel)

private theorem stageReceipt24Part14 : prefixAmount stageRow24 (967/1000) (17/5) 256 180 = 566466 :=
  section_step (off:=168) (len:=12) (v:=542922) (w:=23544) stageReceipt24Part13 (by decide +kernel)

private theorem stageReceipt24Part15 : prefixAmount stageRow24 (967/1000) (17/5) 256 192 = 594046 :=
  section_step (off:=180) (len:=12) (v:=566466) (w:=27580) stageReceipt24Part14 (by decide +kernel)

private theorem stageReceipt24Part16 : prefixAmount stageRow24 (967/1000) (17/5) 256 204 = 629827 :=
  section_step (off:=192) (len:=12) (v:=594046) (w:=35781) stageReceipt24Part15 (by decide +kernel)

private theorem stageReceipt24Part17 : prefixAmount stageRow24 (967/1000) (17/5) 256 216 = 681815 :=
  section_step (off:=204) (len:=12) (v:=629827) (w:=51988) stageReceipt24Part16 (by decide +kernel)

private theorem stageReceipt24Part18 : prefixAmount stageRow24 (967/1000) (17/5) 256 228 = 745894 :=
  section_step (off:=216) (len:=12) (v:=681815) (w:=64079) stageReceipt24Part17 (by decide +kernel)

private theorem stageReceipt24Part19 : prefixAmount stageRow24 (967/1000) (17/5) 256 240 = 817137 :=
  section_step (off:=228) (len:=12) (v:=745894) (w:=71243) stageReceipt24Part18 (by decide +kernel)

private theorem stageReceipt24Part20 : prefixAmount stageRow24 (967/1000) (17/5) 256 252 = 897105 :=
  section_step (off:=240) (len:=12) (v:=817137) (w:=79968) stageReceipt24Part19 (by decide +kernel)

private theorem stageReceipt24Part21 : prefixAmount stageRow24 (967/1000) (17/5) 256 256 = 926001 :=
  section_step (off:=252) (len:=4) (v:=897105) (w:=28896) stageReceipt24Part20 (by decide +kernel)

private theorem stageReceipt24 : Good stageRow24 (967/1000) (17/5) (933/1000) 256 :=
  of_section stageReceipt24Part21 (by decide +kernel)

private abbrev stageRow26 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(17911/400),(324/5)⟩⟩

private theorem stageReceipt26Part0 : prefixAmount stageRow26 (967/1000) (17/5) 64 12 = 480353 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=480353) (by rfl) (by decide +kernel)

private theorem stageReceipt26Part1 : prefixAmount stageRow26 (967/1000) (17/5) 64 24 = 789738 :=
  section_step (off:=12) (len:=12) (v:=480353) (w:=309385) stageReceipt26Part0 (by decide +kernel)

private theorem stageReceipt26Part2 : prefixAmount stageRow26 (967/1000) (17/5) 64 36 = 851252 :=
  section_step (off:=24) (len:=12) (v:=789738) (w:=61514) stageReceipt26Part1 (by decide +kernel)

private theorem stageReceipt26Part3 : prefixAmount stageRow26 (967/1000) (17/5) 64 48 = 869708 :=
  section_step (off:=36) (len:=12) (v:=851252) (w:=18456) stageReceipt26Part2 (by decide +kernel)

private theorem stageReceipt26Part4 : prefixAmount stageRow26 (967/1000) (17/5) 64 60 = 886057 :=
  section_step (off:=48) (len:=12) (v:=869708) (w:=16349) stageReceipt26Part3 (by decide +kernel)

private theorem stageReceipt26Part5 : prefixAmount stageRow26 (967/1000) (17/5) 64 64 = 895499 :=
  section_step (off:=60) (len:=4) (v:=886057) (w:=9442) stageReceipt26Part4 (by decide +kernel)

private theorem stageReceipt26 : Good stageRow26 (967/1000) (17/5) (933/1000) 64 :=
  of_section stageReceipt26Part5 (by decide +kernel)

private abbrev stageRow27 : Borcea.InnerRatioGrid.Row := ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(1/2)⟩,⟨(17911/400),(324/5)⟩⟩

private theorem stageReceipt27Part0 : prefixAmount stageRow27 (967/1000) (17/5) 256 12 = 47332 :=
  section_step (off:=0) (len:=12) (v:=0) (w:=47332) (by rfl) (by decide +kernel)

private theorem stageReceipt27Part1 : prefixAmount stageRow27 (967/1000) (17/5) 256 24 = 127549 :=
  section_step (off:=12) (len:=12) (v:=47332) (w:=80217) stageReceipt27Part0 (by decide +kernel)

private theorem stageReceipt27Part2 : prefixAmount stageRow27 (967/1000) (17/5) 256 36 = 201187 :=
  section_step (off:=24) (len:=12) (v:=127549) (w:=73638) stageReceipt27Part1 (by decide +kernel)

private theorem stageReceipt27Part3 : prefixAmount stageRow27 (967/1000) (17/5) 256 48 = 259720 :=
  section_step (off:=36) (len:=12) (v:=201187) (w:=58533) stageReceipt27Part2 (by decide +kernel)

private theorem stageReceipt27Part4 : prefixAmount stageRow27 (967/1000) (17/5) 256 60 = 303958 :=
  section_step (off:=48) (len:=12) (v:=259720) (w:=44238) stageReceipt27Part3 (by decide +kernel)

private theorem stageReceipt27Part5 : prefixAmount stageRow27 (967/1000) (17/5) 256 72 = 336873 :=
  section_step (off:=60) (len:=12) (v:=303958) (w:=32915) stageReceipt27Part4 (by decide +kernel)

private theorem stageReceipt27Part6 : prefixAmount stageRow27 (967/1000) (17/5) 256 84 = 361373 :=
  section_step (off:=72) (len:=12) (v:=336873) (w:=24500) stageReceipt27Part5 (by decide +kernel)

private theorem stageReceipt27Part7 : prefixAmount stageRow27 (967/1000) (17/5) 256 96 = 379773 :=
  section_step (off:=84) (len:=12) (v:=361373) (w:=18400) stageReceipt27Part6 (by decide +kernel)

private theorem stageReceipt27Part8 : prefixAmount stageRow27 (967/1000) (17/5) 256 108 = 393787 :=
  section_step (off:=96) (len:=12) (v:=379773) (w:=14014) stageReceipt27Part7 (by decide +kernel)

private theorem stageReceipt27Part9 : prefixAmount stageRow27 (967/1000) (17/5) 256 120 = 404635 :=
  section_step (off:=108) (len:=12) (v:=393787) (w:=10848) stageReceipt27Part8 (by decide +kernel)

private theorem stageReceipt27Part10 : prefixAmount stageRow27 (967/1000) (17/5) 256 132 = 413382 :=
  section_step (off:=120) (len:=12) (v:=404635) (w:=8747) stageReceipt27Part9 (by decide +kernel)

private theorem stageReceipt27Part11 : prefixAmount stageRow27 (967/1000) (17/5) 256 144 = 422973 :=
  section_step (off:=132) (len:=12) (v:=413382) (w:=9591) stageReceipt27Part10 (by decide +kernel)

private theorem stageReceipt27Part12 : prefixAmount stageRow27 (967/1000) (17/5) 256 156 = 435254 :=
  section_step (off:=144) (len:=12) (v:=422973) (w:=12281) stageReceipt27Part11 (by decide +kernel)

private theorem stageReceipt27Part13 : prefixAmount stageRow27 (967/1000) (17/5) 256 168 = 452388 :=
  section_step (off:=156) (len:=12) (v:=435254) (w:=17134) stageReceipt27Part12 (by decide +kernel)

private theorem stageReceipt27Part14 : prefixAmount stageRow27 (967/1000) (17/5) 256 180 = 478429 :=
  section_step (off:=168) (len:=12) (v:=452388) (w:=26041) stageReceipt27Part13 (by decide +kernel)

private theorem stageReceipt27Part15 : prefixAmount stageRow27 (967/1000) (17/5) 256 192 = 519207 :=
  section_step (off:=180) (len:=12) (v:=478429) (w:=40778) stageReceipt27Part14 (by decide +kernel)

private theorem stageReceipt27Part16 : prefixAmount stageRow27 (967/1000) (17/5) 256 204 = 568474 :=
  section_step (off:=192) (len:=12) (v:=519207) (w:=49267) stageReceipt27Part15 (by decide +kernel)

private theorem stageReceipt27Part17 : prefixAmount stageRow27 (967/1000) (17/5) 256 216 = 626390 :=
  section_step (off:=204) (len:=12) (v:=568474) (w:=57916) stageReceipt27Part16 (by decide +kernel)

private theorem stageReceipt27Part18 : prefixAmount stageRow27 (967/1000) (17/5) 256 228 = 695957 :=
  section_step (off:=216) (len:=12) (v:=626390) (w:=69567) stageReceipt27Part17 (by decide +kernel)

private theorem stageReceipt27Part19 : prefixAmount stageRow27 (967/1000) (17/5) 256 240 = 781162 :=
  section_step (off:=228) (len:=12) (v:=695957) (w:=85205) stageReceipt27Part18 (by decide +kernel)

private theorem stageReceipt27Part20 : prefixAmount stageRow27 (967/1000) (17/5) 256 252 = 887350 :=
  section_step (off:=240) (len:=12) (v:=781162) (w:=106188) stageReceipt27Part19 (by decide +kernel)

private theorem stageReceipt27Part21 : prefixAmount stageRow27 (967/1000) (17/5) 256 256 = 928584 :=
  section_step (off:=252) (len:=4) (v:=887350) (w:=41234) stageReceipt27Part20 (by decide +kernel)

private theorem stageReceipt27 : Good stageRow27 (967/1000) (17/5) (933/1000) 256 :=
  of_section stageReceipt27Part21 (by decide +kernel)

theorem stage1000Band4 : Covered ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/2)⟩,⟨(4951/200),(324/5)⟩⟩ (967/1000) (17/5) (933/1000) :=
  cutMass _ _ _ (17911/400) _ _ _ _
    (cutRatio _ _ _ (333333/1000000) _ _ _ _
    (cutMass _ _ _ (27813/800) _ _ _ _
    (cutMass _ _ _ (47617/1600) _ _ _ _
    (cutRatio _ _ _ (1/4) _ _ _ _
    (cutMass _ _ _ (27257813/1000000) _ _ _ _
    (cutMass _ _ _ (13003203/500000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(4951/200),(13003203/500000)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt1)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt2))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt3))
    (cutMass _ _ _ (27257813/1000000) _ _ _ _
    (cutRatio _ _ _ (291667/1000000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/4),(291667/1000000)⟩,⟨(4951/200),(27257813/1000000)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt4)
    (cutMass _ _ _ (13003203/500000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(291667/1000000),(333333/1000000)⟩,⟨(4951/200),(13003203/500000)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt5)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(291667/1000000),(333333/1000000)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩ (967/1000) (17/5) (933/1000) 32 (by decide +kernel))))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/4),(333333/1000000)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt7)))
    (cutRatio _ _ _ (1/4) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(1/4)⟩,⟨(47617/1600),(27813/800)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt8)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/4),(333333/1000000)⟩,⟨(47617/1600),(27813/800)⟩⟩ (967/1000) (17/5) (933/1000) 32 (by decide +kernel))))
    (cutMass _ _ _ (12727/320) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(27813/800),(12727/320)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt10)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(12727/320),(17911/400)⟩⟩ (967/1000) (17/5) (933/1000) 32 (by decide +kernel))))
    (cutMass _ _ _ (27813/800) _ _ _ _
    (cutMass _ _ _ (47617/1600) _ _ _ _
    (cutMass _ _ _ (27257813/1000000) _ _ _ _
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutRatio _ _ _ (3/8) _ _ _ _
    (cutMass _ _ _ (13003203/500000) _ _ _ _
    (cutRatio _ _ _ (354167/1000000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(354167/1000000)⟩,⟨(4951/200),(13003203/500000)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt12)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(354167/1000000),(3/8)⟩,⟨(4951/200),(13003203/500000)⟩⟩ (967/1000) (17/5) (933/1000) 256 stageReceipt13))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt14))
    (cutMass _ _ _ (13003203/500000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(4951/200),(13003203/500000)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt15)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(13003203/500000),(27257813/1000000)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt16)))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(4951/200),(27257813/1000000)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt17))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutRatio _ _ _ (3/8) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(3/8)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt18)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(3/8),(416667/1000000)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt19))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(27257813/1000000),(47617/1600)⟩⟩ (967/1000) (17/5) (933/1000) 32 (by decide +kernel))))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (cutMass _ _ _ (16131719/500000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(47617/1600),(16131719/500000)⟩⟩ (967/1000) (17/5) (933/1000) 128 stageReceipt21)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(16131719/500000),(27813/800)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt22))
    (single ⟨⟨(4/25),(9/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(47617/1600),(27813/800)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt23)))
    (cutRatio _ _ _ (416667/1000000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(416667/1000000)⟩,⟨(27813/800),(17911/400)⟩⟩ (967/1000) (17/5) (933/1000) 256 stageReceipt24)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(416667/1000000),(1/2)⟩,⟨(27813/800),(17911/400)⟩⟩ (967/1000) (17/5) (933/1000) 32 (by decide +kernel)))))
    (cutRatio _ _ _ (333333/1000000) _ _ _ _
    (single ⟨⟨(4/25),(9/50)⟩,⟨(1/6),(333333/1000000)⟩,⟨(17911/400),(324/5)⟩⟩ (967/1000) (17/5) (933/1000) 64 stageReceipt26)
    (single ⟨⟨(4/25),(9/50)⟩,⟨(333333/1000000),(1/2)⟩,⟨(17911/400),(324/5)⟩⟩ (967/1000) (17/5) (933/1000) 256 stageReceipt27))

end Borcea.InnerSignedAnnulus.High

