import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1515 : Frame := ⟨(Rat.mk' (25059) 50000), (Rat.mk' (4958444524397) 80000000000), (Rat.mk' (24490185759) 320000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (711484261) 1250000000)⟩

private theorem f1515_eq : frame ⟨⟨(48673/100000),(25059/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4621/5000)=f1515 := by decide +kernel

private theorem p1515k8 : fixed f1515 128 8=401041161922 :=
  step (rfl : fixed f1515 128 0=0) (by decide +kernel : part f1515 128 0 8=401041161922)

private theorem p1515k16 : fixed f1515 128 16=5974050382477 :=
  step p1515k8 (by decide +kernel : part f1515 128 8 8=5573009220555)

private theorem p1515k24 : fixed f1515 128 24=26852116245590 :=
  step p1515k16 (by decide +kernel : part f1515 128 16 8=20878065863113)

private theorem p1515k32 : fixed f1515 128 32=72168860784634 :=
  step p1515k24 (by decide +kernel : part f1515 128 24 8=45316744539044)

private theorem p1515k40 : fixed f1515 128 40=144233897146274 :=
  step p1515k32 (by decide +kernel : part f1515 128 32 8=72065036361640)

private theorem p1515k48 : fixed f1515 128 48=237277709133361 :=
  step p1515k40 (by decide +kernel : part f1515 128 40 8=93043811987087)

private theorem p1515k56 : fixed f1515 128 56=340414031312923 :=
  step p1515k48 (by decide +kernel : part f1515 128 48 8=103136322179562)

private theorem p1515k64 : fixed f1515 128 64=441930620405118 :=
  step p1515k56 (by decide +kernel : part f1515 128 56 8=101516589092195)

private theorem p1515k72 : fixed f1515 128 72=532293071847878 :=
  step p1515k64 (by decide +kernel : part f1515 128 64 8=90362451442760)

private theorem p1515k80 : fixed f1515 128 80=599664147556467 :=
  step p1515k72 (by decide +kernel : part f1515 128 72 8=67371075708589)

private theorem p1515k88 : fixed f1515 128 88=626869530444771 :=
  step p1515k80 (by decide +kernel : part f1515 128 80 8=27205382888304)

private theorem p1515k96 : fixed f1515 128 96=651147088751655 :=
  step p1515k88 (by decide +kernel : part f1515 128 88 8=24277558306884)

private theorem p1515k103 : fixed f1515 128 103=666242670466759 :=
  step p1515k96 (by decide +kernel : part f1515 128 96 7=15095581715104)

theorem n1515 : fixed (frame ⟨⟨(48673/100000),(25059/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4621/5000)) 128 103=666242670466759 := f1515_eq ▸ p1515k103

private def f1516 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (1314306635733) 20000000000), (Rat.mk' (103690975791) 1280000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (1436665677) 2500000000)⟩

private theorem f1516_eq : frame ⟨⟨(25059/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (919/1000)=f1516 := by decide +kernel

private theorem p1516k8 : fixed f1516 128 8=400513917413 :=
  step (rfl : fixed f1516 128 0=0) (by decide +kernel : part f1516 128 0 8=400513917413)

private theorem p1516k16 : fixed f1516 128 16=5940258402725 :=
  step p1516k8 (by decide +kernel : part f1516 128 8 8=5539744485312)

private theorem p1516k24 : fixed f1516 128 24=26513012428067 :=
  step p1516k16 (by decide +kernel : part f1516 128 16 8=20572754025342)

private theorem p1516k32 : fixed f1516 128 32=70605557495885 :=
  step p1516k24 (by decide +kernel : part f1516 128 24 8=44092545067818)

private theorem p1516k40 : fixed f1516 128 40=139613594673190 :=
  step p1516k32 (by decide +kernel : part f1516 128 32 8=69008037177305)

private theorem p1516k48 : fixed f1516 128 48=227087202223900 :=
  step p1516k40 (by decide +kernel : part f1516 128 40 8=87473607550710)

private theorem p1516k56 : fixed f1516 128 56=322141406761062 :=
  step p1516k48 (by decide +kernel : part f1516 128 48 8=95054204537162)

private theorem p1516k64 : fixed f1516 128 64=413801958805754 :=
  step p1516k56 (by decide +kernel : part f1516 128 56 8=91660552044692)

private theorem p1516k72 : fixed f1516 128 72=493706011075996 :=
  step p1516k64 (by decide +kernel : part f1516 128 64 8=79904052270242)

private theorem p1516k80 : fixed f1516 128 80=551129312235646 :=
  step p1516k72 (by decide +kernel : part f1516 128 72 8=57423301159650)

private theorem p1516k88 : fixed f1516 128 88=572780325977885 :=
  step p1516k80 (by decide +kernel : part f1516 128 80 8=21651013742239)

private theorem p1516k96 : fixed f1516 128 96=592065842102948 :=
  step p1516k88 (by decide +kernel : part f1516 128 88 8=19285516125063)

private theorem p1516k104 : fixed f1516 128 104=605025277310100 :=
  step p1516k96 (by decide +kernel : part f1516 128 96 8=12959435207152)

private theorem p1516k105 : fixed f1516 128 105=605945781238026 :=
  step p1516k104 (by decide +kernel : part f1516 128 104 1=920503927926)

theorem n1516 : fixed (frame ⟨⟨(25059/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (919/1000)) 128 105=605945781238026 := f1516_eq ▸ p1516k105

private def f1517 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (4958444524397) 80000000000), (Rat.mk' (103690975791) 1280000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1517_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4557/5000)=f1517 := by decide +kernel

private theorem p1517k8 : fixed f1517 128 8=399827384113 :=
  step (rfl : fixed f1517 128 0=0) (by decide +kernel : part f1517 128 0 8=399827384113)

private theorem p1517k16 : fixed f1517 128 16=5898278732836 :=
  step p1517k8 (by decide +kernel : part f1517 128 8 8=5498451348723)

private theorem p1517k24 : fixed f1517 128 24=26122338030103 :=
  step p1517k16 (by decide +kernel : part f1517 128 16 8=20224059297267)

private theorem p1517k32 : fixed f1517 128 32=68994290556148 :=
  step p1517k24 (by decide +kernel : part f1517 128 24 8=42871952526045)

private theorem p1517k40 : fixed f1517 128 40=135548683999461 :=
  step p1517k32 (by decide +kernel : part f1517 128 32 8=66554393443313)

private theorem p1517k48 : fixed f1517 128 48=219914436308406 :=
  step p1517k40 (by decide +kernel : part f1517 128 40 8=84365752308945)

private theorem p1517k56 : fixed f1517 128 56=312909744896330 :=
  step p1517k48 (by decide +kernel : part f1517 128 48 8=92995308587924)

private theorem p1517k64 : fixed f1517 128 64=405764585876430 :=
  step p1517k56 (by decide +kernel : part f1517 128 56 8=92854840980100)

private theorem p1517k72 : fixed f1517 128 72=491820590343750 :=
  step p1517k64 (by decide +kernel : part f1517 128 64 8=86056004467320)

private theorem p1517k80 : fixed f1517 128 80=559879132503706 :=
  step p1517k72 (by decide +kernel : part f1517 128 72 8=68058542159956)

private theorem p1517k88 : fixed f1517 128 88=588088915093320 :=
  step p1517k80 (by decide +kernel : part f1517 128 80 8=28209782589614)

private theorem p1517k96 : fixed f1517 128 96=614683589603731 :=
  step p1517k88 (by decide +kernel : part f1517 128 88 8=26594674510411)

private theorem p1517k103 : fixed f1517 128 103=637214835858840 :=
  step p1517k96 (by decide +kernel : part f1517 128 96 7=22531246255109)

theorem n1517 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4557/5000)) 128 103=637214835858840 := f1517_eq ▸ p1517k103

private def f1519 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (215584544539) 3200000000), (Rat.mk' (55833602349) 640000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (1436665677) 2500000000)⟩

private theorem f1519_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (919/1000)=f1519 := by decide +kernel

private theorem p1519k8 : fixed f1519 128 8=400271892275 :=
  step (rfl : fixed f1519 128 0=0) (by decide +kernel : part f1519 128 0 8=400271892275)

private theorem p1519k16 : fixed f1519 128 16=5924831409496 :=
  step p1519k8 (by decide +kernel : part f1519 128 8 8=5524559517221)

private theorem p1519k24 : fixed f1519 128 24=26357862112685 :=
  step p1519k16 (by decide +kernel : part f1519 128 16 8=20433030703189)

private theorem p1519k32 : fixed f1519 128 32=69888147643756 :=
  step p1519k24 (by decide +kernel : part f1519 128 24 8=43530285531071)

private theorem p1519k40 : fixed f1519 128 40=137481506786139 :=
  step p1519k32 (by decide +kernel : part f1519 128 32 8=67593359142383)

private theorem p1519k48 : fixed f1519 128 48=222345958230102 :=
  step p1519k40 (by decide +kernel : part f1519 128 40 8=84864451443963)

private theorem p1519k56 : fixed f1519 128 56=313550063222147 :=
  step p1519k48 (by decide +kernel : part f1519 128 48 8=91204104992045)

private theorem p1519k64 : fixed f1519 128 64=400413302994126 :=
  step p1519k56 (by decide +kernel : part f1519 128 56 8=86863239771979)

private theorem p1519k72 : fixed f1519 128 72=475102737878461 :=
  step p1519k64 (by decide +kernel : part f1519 128 64 8=74689434884335)

private theorem p1519k80 : fixed f1519 128 80=527877472985967 :=
  step p1519k72 (by decide +kernel : part f1519 128 72 8=52774735107506)

private theorem p1519k88 : fixed f1519 128 88=547136294896650 :=
  step p1519k80 (by decide +kernel : part f1519 128 80 8=19258821910683)

private theorem p1519k96 : fixed f1519 128 96=564069924397600 :=
  step p1519k88 (by decide +kernel : part f1519 128 88 8=16933629500950)

private theorem p1519k104 : fixed f1519 128 104=575262676756838 :=
  step p1519k96 (by decide +kernel : part f1519 128 96 8=11192752359238)

theorem n1519 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (919/1000)) 128 104=575262676756838 := f1519_eq ▸ p1519k104

private def f1520 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (215584544539) 3200000000), (Rat.mk' (55833602349) 640000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1520_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4557/5000)=f1520 := by decide +kernel

private theorem p1520k8 : fixed f1520 64 8=369105941428 :=
  step (rfl : fixed f1520 64 0=0) (by decide +kernel : part f1520 64 0 8=369105941428)

private theorem p1520k16 : fixed f1520 64 16=4243010231027 :=
  step p1520k8 (by decide +kernel : part f1520 64 8 8=3873904289599)

private theorem p1520k24 : fixed f1520 64 24=13245230059435 :=
  step p1520k16 (by decide +kernel : part f1520 64 16 8=9002219828408)

private theorem p1520k32 : fixed f1520 64 32=23959463034430 :=
  step p1520k24 (by decide +kernel : part f1520 64 24 8=10714232974995)

private theorem p1520k40 : fixed f1520 64 40=32441049656606 :=
  step p1520k32 (by decide +kernel : part f1520 64 32 8=8481586622176)

private theorem p1520k48 : fixed f1520 64 48=35217318530974 :=
  step p1520k40 (by decide +kernel : part f1520 64 40 8=2776268874368)

private theorem p1520k51 : fixed f1520 64 51=36230142008287 :=
  step p1520k48 (by decide +kernel : part f1520 64 48 3=1012823477313)

theorem n1520 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4557/5000)) 64 51=36230142008287 := f1520_eq ▸ p1520k51

private def f1522 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (4958444524397) 80000000000), (Rat.mk' (103690975791) 1280000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1522_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8971/10000)=f1522 := by decide +kernel

private theorem p1522k8 : fixed f1522 128 8=398611940290 :=
  step (rfl : fixed f1522 128 0=0) (by decide +kernel : part f1522 128 0 8=398611940290)

private theorem p1522k16 : fixed f1522 128 16=5825133433314 :=
  step p1522k8 (by decide +kernel : part f1522 128 8 8=5426521493024)

private theorem p1522k24 : fixed f1522 128 24=25441113786440 :=
  step p1522k16 (by decide +kernel : part f1522 128 16 8=19615980353126)

private theorem p1522k32 : fixed f1522 128 32=66153228386979 :=
  step p1522k24 (by decide +kernel : part f1522 128 24 8=40712114600539)

private theorem p1522k40 : fixed f1522 128 40=128252887653357 :=
  step p1522k32 (by decide +kernel : part f1522 128 32 8=62099659266378)

private theorem p1522k48 : fixed f1522 128 48=206502663526154 :=
  step p1522k40 (by decide +kernel : part f1522 128 40 8=78249775872797)

private theorem p1522k56 : fixed f1522 128 56=294061803596719 :=
  step p1522k48 (by decide +kernel : part f1522 128 48 8=87559140070565)

private theorem p1522k64 : fixed f1522 128 64=385552328969724 :=
  step p1522k56 (by decide +kernel : part f1522 128 56 8=91490525373005)

private theorem p1522k72 : fixed f1522 128 72=477755775697432 :=
  step p1522k64 (by decide +kernel : part f1522 128 64 8=92203446727708)

private theorem p1522k80 : fixed f1522 128 80=550039231197670 :=
  step p1522k72 (by decide +kernel : part f1522 128 72 8=72283455500238)

private theorem p1522k88 : fixed f1522 128 88=578249013787284 :=
  step p1522k80 (by decide +kernel : part f1522 128 80 8=28209782589614)

private theorem p1522k96 : fixed f1522 128 96=604843688297695 :=
  step p1522k88 (by decide +kernel : part f1522 128 88 8=26594674510411)

private theorem p1522k100 : fixed f1522 128 100=624137667517521 :=
  step p1522k96 (by decide +kernel : part f1522 128 96 4=19293979219826)

theorem n1522 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8971/10000)) 128 100=624137667517521 := f1522_eq ▸ p1522k100

private def f1523 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (215584544539) 3200000000), (Rat.mk' (55833602349) 640000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1523_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8971/10000)=f1523 := by decide +kernel

private theorem p1523k8 : fixed f1523 64 8=364602150046 :=
  step (rfl : fixed f1523 64 0=0) (by decide +kernel : part f1523 64 0 8=364602150046)

private theorem p1523k16 : fixed f1523 64 16=4075727592600 :=
  step p1523k8 (by decide +kernel : part f1523 64 8 8=3711125442554)

private theorem p1523k24 : fixed f1523 64 24=12443327049464 :=
  step p1523k16 (by decide +kernel : part f1523 64 16 8=8367599456864)

private theorem p1523k32 : fixed f1523 64 32=22776521294890 :=
  step p1523k24 (by decide +kernel : part f1523 64 24 8=10333194245426)

private theorem p1523k40 : fixed f1523 64 40=31868541806274 :=
  step p1523k32 (by decide +kernel : part f1523 64 32 8=9092020511384)

private theorem p1523k48 : fixed f1523 64 48=34644810680642 :=
  step p1523k40 (by decide +kernel : part f1523 64 40 8=2776268874368)

private theorem p1523k50 : fixed f1523 64 50=35653735621682 :=
  step p1523k48 (by decide +kernel : part f1523 64 48 2=1008924941040)

theorem n1523 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8971/10000)) 64 50=35653735621682 := f1523_eq ▸ p1523k50

private def f1526 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (116083985521) 1600000000), (Rat.mk' (7976228907) 80000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (1436665677) 2500000000)⟩

private theorem f1526_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (919/1000)=f1526 := by decide +kernel

private theorem p1526k8 : fixed f1526 128 8=399516768123 :=
  step (rfl : fixed f1526 128 0=0) (by decide +kernel : part f1526 128 0 8=399516768123)

private theorem p1526k16 : fixed f1526 128 16=5876779604885 :=
  step p1526k8 (by decide +kernel : part f1526 128 8 8=5477262836762)

private theorem p1526k24 : fixed f1526 128 24=25878631906824 :=
  step p1526k16 (by decide +kernel : part f1526 128 16 8=20001852301939)

private theorem p1526k32 : fixed f1526 128 32=67695134935591 :=
  step p1526k24 (by decide +kernel : part f1526 128 24 8=41816503028767)

private theorem p1526k40 : fixed f1526 128 40=131045698928050 :=
  step p1526k32 (by decide +kernel : part f1526 128 32 8=63350563992459)

private theorem p1526k48 : fixed f1526 128 48=208236856876018 :=
  step p1526k40 (by decide +kernel : part f1526 128 40 8=77191157947968)

private theorem p1526k56 : fixed f1526 128 56=288370875709638 :=
  step p1526k48 (by decide +kernel : part f1526 128 48 8=80134018833620)

private theorem p1526k64 : fixed f1526 128 64=361783664752089 :=
  step p1526k56 (by decide +kernel : part f1526 128 56 8=73412789042451)

private theorem p1526k72 : fixed f1526 128 72=422252302394756 :=
  step p1526k64 (by decide +kernel : part f1526 128 64 8=60468637642667)

private theorem p1526k80 : fixed f1526 128 80=462783392079751 :=
  step p1526k72 (by decide +kernel : part f1526 128 72 8=40531089684995)

private theorem p1526k88 : fixed f1526 128 88=476139417773357 :=
  step p1526k80 (by decide +kernel : part f1526 128 80 8=13356025693606)

private theorem p1526k96 : fixed f1526 128 96=487409265127892 :=
  step p1526k88 (by decide +kernel : part f1526 128 88 8=11269847354535)

private theorem p1526k104 : fixed f1526 128 104=494486403583548 :=
  step p1526k96 (by decide +kernel : part f1526 128 96 8=7077138455656)

theorem n1526 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (919/1000)) 128 104=494486403583548 := f1526_eq ▸ p1526k104

private def f1527 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (116083985521) 1600000000), (Rat.mk' (7976228907) 80000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1527_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4557/5000)=f1527 := by decide +kernel

private theorem p1527k8 : fixed f1527 64 8=366015565549 :=
  step (rfl : fixed f1527 64 0=0) (by decide +kernel : part f1527 64 0 8=366015565549)

private theorem p1527k16 : fixed f1527 64 16=4101164149748 :=
  step p1527k8 (by decide +kernel : part f1527 64 8 8=3735148584199)

private theorem p1527k24 : fixed f1527 64 24=12363009264865 :=
  step p1527k16 (by decide +kernel : part f1527 64 16 8=8261845115117)

private theorem p1527k32 : fixed f1527 64 32=21569600355991 :=
  step p1527k24 (by decide +kernel : part f1527 64 24 8=9206591091126)

private theorem p1527k40 : fixed f1527 64 40=28313023314502 :=
  step p1527k32 (by decide +kernel : part f1527 64 32 8=6743422958511)

private theorem p1527k48 : fixed f1527 64 48=30227786079851 :=
  step p1527k40 (by decide +kernel : part f1527 64 40 8=1914762765349)

private theorem p1527k51 : fixed f1527 64 51=30900933310990 :=
  step p1527k48 (by decide +kernel : part f1527 64 48 3=673147231139)

theorem n1527 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4557/5000)) 64 51=30900933310990 := f1527_eq ▸ p1527k51

private def f1528 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (116083985521) 1600000000), (Rat.mk' (7976228907) 80000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1528_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8971/10000)=f1528 := by decide +kernel

private theorem p1528k8 : fixed f1528 64 8=361213497741 :=
  step (rfl : fixed f1528 64 0=0) (by decide +kernel : part f1528 64 0 8=361213497741)

private theorem p1528k16 : fixed f1528 64 16=3928083477823 :=
  step p1528k8 (by decide +kernel : part f1528 64 8 8=3566869980082)

private theorem p1528k24 : fixed f1528 64 24=11565227159687 :=
  step p1528k16 (by decide +kernel : part f1528 64 16 8=7637143681864)

private theorem p1528k32 : fixed f1528 64 32=20414343936629 :=
  step p1528k24 (by decide +kernel : part f1528 64 24 8=8849116776942)

private theorem p1528k40 : fixed f1528 64 40=27686788910817 :=
  step p1528k32 (by decide +kernel : part f1528 64 32 8=7272444974188)

private theorem p1528k48 : fixed f1528 64 48=29601551676166 :=
  step p1528k40 (by decide +kernel : part f1528 64 40 8=1914762765349)

private theorem p1528k50 : fixed f1528 64 50=30294087195158 :=
  step p1528k48 (by decide +kernel : part f1528 64 48 2=692535518992)

theorem n1528 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8971/10000)) 64 50=30294087195158 := f1528_eq ▸ p1528k50

private def f1530 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (4958444524397) 80000000000), (Rat.mk' (7976228907) 80000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1530_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2179/2500)=f1530 := by decide +kernel

private theorem p1530k8 : fixed f1530 16 8=71107045431 :=
  step (rfl : fixed f1530 16 0=0) (by decide +kernel : part f1530 16 0 8=71107045431)

private theorem p1530k13 : fixed f1530 16 13=96431679747 :=
  step p1530k8 (by decide +kernel : part f1530 16 8 5=25324634316)

theorem n1530 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2179/2500)) 16 13=96431679747 := f1530_eq ▸ p1530k13

private def f1533 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (4958444524397) 80000000000), (Rat.mk' (55833602349) 640000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4610091771) 5000000000)⟩

private theorem f1533_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8839/10000)=f1533 := by decide +kernel

private theorem p1533k8 : fixed f1533 128 8=396167028166 :=
  step (rfl : fixed f1533 128 0=0) (by decide +kernel : part f1533 128 0 8=396167028166)

private theorem p1533k16 : fixed f1533 128 16=5676648640455 :=
  step p1533k8 (by decide +kernel : part f1533 128 8 8=5280481612289)

private theorem p1533k24 : fixed f1533 128 24=24062187563035 :=
  step p1533k16 (by decide +kernel : part f1533 128 16 8=18385538922580)

private theorem p1533k32 : fixed f1533 128 32=60393747179420 :=
  step p1533k24 (by decide +kernel : part f1533 128 24 8=36331559616385)

private theorem p1533k40 : fixed f1533 128 40=113009902935789 :=
  step p1533k32 (by decide +kernel : part f1533 128 32 8=52616155756369)

private theorem p1533k48 : fixed f1533 128 48=176500794891444 :=
  step p1533k40 (by decide +kernel : part f1533 128 40 8=63490891955655)

private theorem p1533k56 : fixed f1533 128 56=246034152177808 :=
  step p1533k48 (by decide +kernel : part f1533 128 48 8=69533357286364)

private theorem p1533k64 : fixed f1533 128 64=319706244042518 :=
  step p1533k56 (by decide +kernel : part f1533 128 56 8=73672091864710)

private theorem p1533k72 : fixed f1533 128 72=398652078244246 :=
  step p1533k64 (by decide +kernel : part f1533 128 64 8=78945834201728)

private theorem p1533k80 : fixed f1533 128 80=468931400668349 :=
  step p1533k72 (by decide +kernel : part f1533 128 72 8=70279322424103)

private theorem p1533k88 : fixed f1533 128 88=497141183257963 :=
  step p1533k80 (by decide +kernel : part f1533 128 80 8=28209782589614)

private theorem p1533k96 : fixed f1533 128 96=523735857768374 :=
  step p1533k88 (by decide +kernel : part f1533 128 88 8=26594674510411)

private theorem p1533k100 : fixed f1533 128 100=543029836988200 :=
  step p1533k96 (by decide +kernel : part f1533 128 96 4=19293979219826)

theorem n1533 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8839/10000)) 128 100=543029836988200 := f1533_eq ▸ p1533k100

private def f1534 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (4958444524397) 80000000000), (Rat.mk' (55833602349) 640000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1534_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1534 := by decide +kernel

private theorem p1534k8 : fixed f1534 64 8=351095418179 :=
  step (rfl : fixed f1534 64 0=0) (by decide +kernel : part f1534 64 0 8=351095418179)

private theorem p1534k16 : fixed f1534 64 16=3540037069249 :=
  step p1534k8 (by decide +kernel : part f1534 64 8 8=3188941651070)

private theorem p1534k24 : fixed f1534 64 24=9758670639556 :=
  step p1534k16 (by decide +kernel : part f1534 64 16 8=6218633570307)

private theorem p1534k32 : fixed f1534 64 32=17380437900772 :=
  step p1534k24 (by decide +kernel : part f1534 64 24 8=7621767261216)

private theorem p1534k40 : fixed f1534 64 40=26989242255706 :=
  step p1534k32 (by decide +kernel : part f1534 64 32 8=9608804354934)

private theorem p1534k48 : fixed f1534 64 48=31077994339292 :=
  step p1534k40 (by decide +kernel : part f1534 64 40 8=4088752083586)

private theorem p1534k50 : fixed f1534 64 50=32570367008572 :=
  step p1534k48 (by decide +kernel : part f1534 64 48 2=1492372669280)

theorem n1534 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2179/2500)) 64 50=32570367008572 := f1534_eq ▸ p1534k50

private def f1535 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (116083985521) 1600000000), (Rat.mk' (7976228907) 80000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1535_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1535 := by decide +kernel

private theorem p1535k8 : fixed f1535 64 8=351638556284 :=
  step (rfl : fixed f1535 64 0=0) (by decide +kernel : part f1535 64 0 8=351638556284)

private theorem p1535k16 : fixed f1535 64 16=3581969180541 :=
  step p1535k8 (by decide +kernel : part f1535 64 8 8=3230330624257)

private theorem p1535k24 : fixed f1535 64 24=10077551586290 :=
  step p1535k16 (by decide +kernel : part f1535 64 16 8=6495582405749)

private theorem p1535k32 : fixed f1535 64 32=18278141890194 :=
  step p1535k24 (by decide +kernel : part f1535 64 24 8=8200590303904)

private theorem p1535k40 : fixed f1535 64 40=26344168934954 :=
  step p1535k32 (by decide +kernel : part f1535 64 32 8=8066027044760)

private theorem p1535k48 : fixed f1535 64 48=28258931700303 :=
  step p1535k40 (by decide +kernel : part f1535 64 40 8=1914762765349)

private theorem p1535k50 : fixed f1535 64 50=28951467219295 :=
  step p1535k48 (by decide +kernel : part f1535 64 48 2=692535518992)

theorem n1535 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2179/2500)) 64 50=28951467219295 := f1535_eq ▸ p1535k50

private def f1572 : Frame := ⟨(Rat.mk' (25059) 50000), (Rat.mk' (2125047653313) 32000000000), (Rat.mk' (8163395253) 100000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (711484261) 1250000000)⟩

private theorem f1572_eq : frame ⟨⟨(48673/100000),(25059/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4621/5000)=f1572 := by decide +kernel

private theorem p1572k8 : fixed f1572 128 8=400394945645 :=
  step (rfl : fixed f1572 128 0=0) (by decide +kernel : part f1572 128 0 8=400394945645)

private theorem p1572k16 : fixed f1572 128 16=5932567225268 :=
  step p1572k8 (by decide +kernel : part f1572 128 8 8=5532172279623)

private theorem p1572k24 : fixed f1572 128 24=26432932750981 :=
  step p1572k16 (by decide +kernel : part f1572 128 16 8=20500365525713)

private theorem p1572k32 : fixed f1572 128 32=70216911194687 :=
  step p1572k24 (by decide +kernel : part f1572 128 24 8=43783978443706)

private theorem p1572k40 : fixed f1572 128 40=138385058222566 :=
  step p1572k32 (by decide +kernel : part f1572 128 32 8=68168147027879)

private theorem p1572k48 : fixed f1572 128 48=224156954778067 :=
  step p1572k40 (by decide +kernel : part f1572 128 40 8=85771896555501)

private theorem p1572k56 : fixed f1572 128 56=316429834314395 :=
  step p1572k48 (by decide +kernel : part f1572 128 48 8=92272879536328)

private theorem p1572k64 : fixed f1572 128 64=404246999586356 :=
  step p1572k56 (by decide +kernel : part f1572 128 56 8=87817165271961)

private theorem p1572k72 : fixed f1572 128 72=479546886474857 :=
  step p1572k64 (by decide +kernel : part f1572 128 64 8=75299886888501)

private theorem p1572k80 : fixed f1572 128 80=533184543113556 :=
  step p1572k72 (by decide +kernel : part f1572 128 72 8=53637656638699)

private theorem p1572k88 : fixed f1572 128 88=553031883481184 :=
  step p1572k80 (by decide +kernel : part f1572 128 80 8=19847340367628)

private theorem p1572k96 : fixed f1572 128 96=570110066565680 :=
  step p1572k88 (by decide +kernel : part f1572 128 88 8=17078183084496)

private theorem p1572k104 : fixed f1572 128 104=581168957710337 :=
  step p1572k96 (by decide +kernel : part f1572 128 96 8=11058891144657)

private theorem p1572k112 : fixed f1572 128 112=584996946297876 :=
  step p1572k104 (by decide +kernel : part f1572 128 104 8=3827988587539)

private theorem p1572k120 : fixed f1572 128 120=585866952737479 :=
  step p1572k112 (by decide +kernel : part f1572 128 112 8=870006439603)

private theorem p1572k128 : fixed f1572 128 128=585978956505140 :=
  step p1572k120 (by decide +kernel : part f1572 128 120 8=112003767661)

theorem n1572 : fixed (frame ⟨⟨(48673/100000),(25059/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4621/5000)) 128 128=585978956505140 := f1572_eq ▸ p1572k128

private def f1573 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (563274272457) 8000000000), (Rat.mk' (34563658597) 400000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (1436665677) 2500000000)⟩

private theorem f1573_eq : frame ⟨⟨(25059/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (919/1000)=f1573 := by decide +kernel

private theorem p1573k8 : fixed f1573 64 8=372248307136 :=
  step (rfl : fixed f1573 64 0=0) (by decide +kernel : part f1573 64 0 8=372248307136)

private theorem p1573k16 : fixed f1573 64 16=4371146051158 :=
  step p1573k8 (by decide +kernel : part f1573 64 8 8=3998897744022)

private theorem p1573k24 : fixed f1573 64 24=13866626592217 :=
  step p1573k16 (by decide +kernel : part f1573 64 16 8=9495480541059)

private theorem p1573k32 : fixed f1573 64 32=24941775373888 :=
  step p1573k24 (by decide +kernel : part f1573 64 24 8=11075148781671)

private theorem p1573k40 : fixed f1573 64 40=32789751474165 :=
  step p1573k32 (by decide +kernel : part f1573 64 32 8=7847976100277)

private theorem p1573k48 : fixed f1573 64 48=34981918128644 :=
  step p1573k40 (by decide +kernel : part f1573 64 40 8=2192166654479)

private theorem p1573k56 : fixed f1573 64 56=35888283044425 :=
  step p1573k48 (by decide +kernel : part f1573 64 48 8=906364915781)

private theorem p1573k64 : fixed f1573 64 64=35943141163710 :=
  step p1573k56 (by decide +kernel : part f1573 64 56 8=54858119285)

theorem n1573 : fixed (frame ⟨⟨(25059/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (919/1000)) 64 64=35943141163710 := f1573_eq ▸ p1573k64

private def f1574 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (2125047653313) 32000000000), (Rat.mk' (34563658597) 400000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1574_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4557/5000)=f1574 := by decide +kernel

private theorem p1574k8 : fixed f1574 128 8=399095813833 :=
  step (rfl : fixed f1574 128 0=0) (by decide +kernel : part f1574 128 0 8=399095813833)

private theorem p1574k16 : fixed f1574 128 16=5852022973765 :=
  step p1574k8 (by decide +kernel : part f1574 128 8 8=5452927159932)

private theorem p1574k24 : fixed f1574 128 24=25665052331661 :=
  step p1574k16 (by decide +kernel : part f1574 128 16 8=19813029357896)

private theorem p1574k32 : fixed f1574 128 32=66922794220563 :=
  step p1574k24 (by decide +kernel : part f1574 128 24 8=41257741888902)

private theorem p1574k40 : fixed f1574 128 40=129519442855721 :=
  step p1574k32 (by decide +kernel : part f1574 128 32 8=62596648635158)

private theorem p1574k48 : fixed f1574 128 48=206742296221750 :=
  step p1574k40 (by decide +kernel : part f1574 128 40 8=77222853366029)

private theorem p1574k56 : fixed f1574 128 56=289314311569005 :=
  step p1574k48 (by decide +kernel : part f1574 128 48 8=82572015347255)

private theorem p1574k64 : fixed f1574 128 64=369102137067527 :=
  step p1574k56 (by decide +kernel : part f1574 128 56 8=79787825498522)

private theorem p1574k72 : fixed f1574 128 72=440526848989898 :=
  step p1574k64 (by decide +kernel : part f1574 128 64 8=71424711922371)

private theorem p1574k80 : fixed f1574 128 80=494714193097580 :=
  step p1574k72 (by decide +kernel : part f1574 128 72 8=54187344107682)

private theorem p1574k88 : fixed f1574 128 88=515329862335578 :=
  step p1574k80 (by decide +kernel : part f1574 128 80 8=20615669237998)

private theorem p1574k96 : fixed f1574 128 96=534144620675261 :=
  step p1574k88 (by decide +kernel : part f1574 128 88 8=18814758339683)

private theorem p1574k104 : fixed f1574 128 104=551241806196487 :=
  step p1574k96 (by decide +kernel : part f1574 128 96 8=17097185521226)

private theorem p1574k112 : fixed f1574 128 112=558355011400380 :=
  step p1574k104 (by decide +kernel : part f1574 128 104 8=7113205203893)

private theorem p1574k120 : fixed f1574 128 120=560318011097267 :=
  step p1574k112 (by decide +kernel : part f1574 128 112 8=1962999696887)

private theorem p1574k128 : fixed f1574 128 128=560624902119115 :=
  step p1574k120 (by decide +kernel : part f1574 128 120 8=306891021848)

theorem n1574 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4557/5000)) 128 128=560624902119115 := f1574_eq ▸ p1574k128

private def f1575 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (92393376231) 1280000000), (Rat.mk' (18611200783) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1575_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4557/5000)=f1575 := by decide +kernel

private theorem p1575k8 : fixed f1575 128 8=399586709461 :=
  step (rfl : fixed f1575 128 0=0) (by decide +kernel : part f1575 128 0 8=399586709461)

private theorem p1575k16 : fixed f1575 128 16=5883414865029 :=
  step p1575k8 (by decide +kernel : part f1575 128 8 8=5483828155568)

private theorem p1575k24 : fixed f1575 128 24=25960883103537 :=
  step p1575k16 (by decide +kernel : part f1575 128 16 8=20077468238508)

private theorem p1575k32 : fixed f1575 128 32=68158562930153 :=
  step p1575k24 (by decide +kernel : part f1575 128 24 8=42197679826616)

private theorem p1575k40 : fixed f1575 128 40=132824139645238 :=
  step p1575k32 (by decide +kernel : part f1575 128 32 8=64665576715085)

private theorem p1575k48 : fixed f1575 128 48=213233909110296 :=
  step p1575k40 (by decide +kernel : part f1575 128 40 8=80409769465058)

private theorem p1575k56 : fixed f1575 128 56=299453670841895 :=
  step p1575k48 (by decide +kernel : part f1575 128 48 8=86219761731599)

private theorem p1575k64 : fixed f1575 128 64=382278725455585 :=
  step p1575k56 (by decide +kernel : part f1575 128 56 8=82825054613690)

private theorem p1575k72 : fixed f1575 128 72=455067450587137 :=
  step p1575k64 (by decide +kernel : part f1575 128 64 8=72788725131552)

private theorem p1575k80 : fixed f1575 128 80=499519561647791 :=
  step p1575k72 (by decide +kernel : part f1575 128 72 8=44452111060654)

private theorem p1575k88 : fixed f1575 128 88=513228929818108 :=
  step p1575k80 (by decide +kernel : part f1575 128 80 8=13709368170317)

private theorem p1575k96 : fixed f1575 128 96=525211145768320 :=
  step p1575k88 (by decide +kernel : part f1575 128 88 8=11982215950212)

private theorem p1575k104 : fixed f1575 128 104=537971825342148 :=
  step p1575k96 (by decide +kernel : part f1575 128 96 8=12760679573828)

private theorem p1575k112 : fixed f1575 128 112=542669255969521 :=
  step p1575k104 (by decide +kernel : part f1575 128 104 8=4697430627373)

private theorem p1575k120 : fixed f1575 128 120=543741099721939 :=
  step p1575k112 (by decide +kernel : part f1575 128 112 8=1071843752418)

private theorem p1575k128 : fixed f1575 128 128=543872808194661 :=
  step p1575k120 (by decide +kernel : part f1575 128 120 8=131708472722)

theorem n1575 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4557/5000)) 128 128=543872808194661 := f1575_eq ▸ p1575k128

private def f1577 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (2125047653313) 32000000000), (Rat.mk' (34563658597) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1577_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8971/10000)=f1577 := by decide +kernel

private theorem p1577k8 : fixed f1577 128 8=397795961708 :=
  step (rfl : fixed f1577 128 0=0) (by decide +kernel : part f1577 128 0 8=397795961708)

private theorem p1577k16 : fixed f1577 128 16=5774377915995 :=
  step p1577k8 (by decide +kernel : part f1577 128 8 8=5376581954287)

private theorem p1577k24 : fixed f1577 128 24=24950436792837 :=
  step p1577k16 (by decide +kernel : part f1577 128 16 8=19176058876842)

private theorem p1577k32 : fixed f1577 128 32=63986976662504 :=
  step p1577k24 (by decide +kernel : part f1577 128 24 8=39036539869667)

private theorem p1577k40 : fixed f1577 128 40=122107332795744 :=
  step p1577k32 (by decide +kernel : part f1577 128 32 8=58120356133240)

private theorem p1577k48 : fixed f1577 128 48=193348005120458 :=
  step p1577k40 (by decide +kernel : part f1577 128 40 8=71240672324714)

private theorem p1577k56 : fixed f1577 128 56=270754093721490 :=
  step p1577k48 (by decide +kernel : part f1577 128 48 8=77406088601032)

private theorem p1577k64 : fixed f1577 128 64=349272927094227 :=
  step p1577k56 (by decide +kernel : part f1577 128 56 8=78518833372737)

private theorem p1577k72 : fixed f1577 128 72=426153996573805 :=
  step p1577k64 (by decide +kernel : part f1577 128 64 8=76881069479578)

private theorem p1577k80 : fixed f1577 128 80=484020537643348 :=
  step p1577k72 (by decide +kernel : part f1577 128 72 8=57866541069543)

private theorem p1577k88 : fixed f1577 128 88=504636206881346 :=
  step p1577k80 (by decide +kernel : part f1577 128 80 8=20615669237998)

private theorem p1577k96 : fixed f1577 128 96=523450965221029 :=
  step p1577k88 (by decide +kernel : part f1577 128 88 8=18814758339683)

private theorem p1577k104 : fixed f1577 128 104=554852477026973 :=
  step p1577k96 (by decide +kernel : part f1577 128 96 8=31401511805944)

private theorem p1577k112 : fixed f1577 128 112=577693648059346 :=
  step p1577k104 (by decide +kernel : part f1577 128 104 8=22841171032373)

private theorem p1577k120 : fixed f1577 128 120=586191104867791 :=
  step p1577k112 (by decide +kernel : part f1577 128 112 8=8497456808445)

private theorem p1577k128 : fixed f1577 128 128=587985871754909 :=
  step p1577k120 (by decide +kernel : part f1577 128 120 8=1794766887118)

theorem n1577 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8971/10000)) 128 128=587985871754909 := f1577_eq ▸ p1577k128

private def f1578 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (92393376231) 1280000000), (Rat.mk' (18611200783) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1578_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8971/10000)=f1578 := by decide +kernel

private theorem p1578k8 : fixed f1578 64 8=361453593531 :=
  step (rfl : fixed f1578 64 0=0) (by decide +kernel : part f1578 64 0 8=361453593531)

private theorem p1578k16 : fixed f1578 64 16=3938426390340 :=
  step p1578k8 (by decide +kernel : part f1578 64 8 8=3576972796809)

private theorem p1578k24 : fixed f1578 64 24=11625476250725 :=
  step p1578k16 (by decide +kernel : part f1578 64 16 8=7687049860385)

private theorem p1578k32 : fixed f1578 64 32=20573023030667 :=
  step p1578k24 (by decide +kernel : part f1578 64 24 8=8947546779942)

private theorem p1578k40 : fixed f1578 64 40=27962158382247 :=
  step p1578k32 (by decide +kernel : part f1578 64 32 8=7389135351580)

private theorem p1578k48 : fixed f1578 64 48=29928362574555 :=
  step p1578k40 (by decide +kernel : part f1578 64 40 8=1966204192308)

private theorem p1578k56 : fixed f1578 64 56=32724276222420 :=
  step p1578k48 (by decide +kernel : part f1578 64 48 8=2795913647865)

private theorem p1578k64 : fixed f1578 64 64=33195995782824 :=
  step p1578k56 (by decide +kernel : part f1578 64 56 8=471719560404)

theorem n1578 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8971/10000)) 64 64=33195995782824 := f1578_eq ▸ p1578k64

end Borcea.HighDrift.Light.Remaining299
