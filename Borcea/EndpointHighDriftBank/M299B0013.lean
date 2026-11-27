import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f195 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(29/80),(3/8)⟩,⟨306,312⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p195k8 : fixed f195 128 8=396377056360 :=
  step (rfl : fixed f195 128 0=0) (by decide +kernel : part f195 128 0 8=396377056360)

private theorem p195k16 : fixed f195 128 16=5688770239148 :=
  step p195k8 (by decide +kernel : part f195 128 8 8=5292393182788)

private theorem p195k24 : fixed f195 128 24=24162800216107 :=
  step p195k16 (by decide +kernel : part f195 128 16 8=18474029976959)

private theorem p195k32 : fixed f195 128 32=60747538059286 :=
  step p195k24 (by decide +kernel : part f195 128 24 8=36584737843179)

private theorem p195k40 : fixed f195 128 40=113727263435414 :=
  step p195k32 (by decide +kernel : part f195 128 32 8=52979725376128)

private theorem p195k48 : fixed f195 128 48=177437522646163 :=
  step p195k40 (by decide +kernel : part f195 128 40 8=63710259210749)

private theorem p195k56 : fixed f195 128 56=246902973214864 :=
  step p195k48 (by decide +kernel : part f195 128 48 8=69465450568701)

private theorem p195k64 : fixed f195 128 64=320961096347580 :=
  step p195k56 (by decide +kernel : part f195 128 56 8=74058123132716)

private theorem p195k72 : fixed f195 128 72=404060076726432 :=
  step p195k64 (by decide +kernel : part f195 128 64 8=83098980378852)

private theorem p195k80 : fixed f195 128 80=509071677939329 :=
  step p195k72 (by decide +kernel : part f195 128 72 8=105011601212897)

private theorem p195k88 : fixed f195 128 88=594340823336873 :=
  step p195k80 (by decide +kernel : part f195 128 80 8=85269145397544)

private theorem p195k96 : fixed f195 128 96=673207375035695 :=
  step p195k88 (by decide +kernel : part f195 128 88 8=78866551698822)

private theorem p195k104 : fixed f195 128 104=802158970645014 :=
  step p195k96 (by decide +kernel : part f195 128 96 8=128951595609319)

private theorem p195k106 : fixed f195 128 106=851331472928911 :=
  step p195k104 (by decide +kernel : part f195 128 104 2=49172502283897)

theorem n195 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(29/80),(3/8)⟩,⟨306,312⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,128,106,0,(107/125),(2343/10000),0,1⟩ :=
  of_fixed p195k106 (by decide +kernel)

private def f197 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨299,306⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p197k8 : fixed f197 128 8=396229898449 :=
  step (rfl : fixed f197 128 0=0) (by decide +kernel : part f197 128 0 8=396229898449)

private theorem p197k16 : fixed f197 128 16=5679415693706 :=
  step p197k8 (by decide +kernel : part f197 128 8 8=5283185795257)

private theorem p197k24 : fixed f197 128 24=24069475012178 :=
  step p197k16 (by decide +kernel : part f197 128 16 8=18390059318472)

private theorem p197k32 : fixed f197 128 32=60317895815706 :=
  step p197k24 (by decide +kernel : part f197 128 24 8=36248420803528)

private theorem p197k40 : fixed f197 128 40=112439307183928 :=
  step p197k32 (by decide +kernel : part f197 128 32 8=52121411368222)

private theorem p197k48 : fixed f197 128 48=174479066585550 :=
  step p197k40 (by decide +kernel : part f197 128 40 8=62039759401622)

private theorem p197k56 : fixed f197 128 56=241162342620416 :=
  step p197k48 (by decide +kernel : part f197 128 48 8=66683276034866)

private theorem p197k64 : fixed f197 128 64=310880402552663 :=
  step p197k56 (by decide +kernel : part f197 128 56 8=69718059932247)

private theorem p197k72 : fixed f197 128 72=387095031478551 :=
  step p197k64 (by decide +kernel : part f197 128 64 8=76214628925888)

private theorem p197k80 : fixed f197 128 80=481012359028338 :=
  step p197k72 (by decide +kernel : part f197 128 72 8=93917327549787)

private theorem p197k88 : fixed f197 128 88=571468571421849 :=
  step p197k80 (by decide +kernel : part f197 128 80 8=90456212393511)

private theorem p197k96 : fixed f197 128 96=657252878558406 :=
  step p197k88 (by decide +kernel : part f197 128 88 8=85784307136557)

private theorem p197k104 : fixed f197 128 104=796879845696074 :=
  step p197k96 (by decide +kernel : part f197 128 96 8=139626967137668)

private theorem p197k107 : fixed f197 128 107=880777714357425 :=
  step p197k104 (by decide +kernel : part f197 128 104 3=83897868661351)

theorem n197 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨299,306⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,107,0,(221/250),(281/1250),0,1⟩ :=
  of_fixed p197k107 (by decide +kernel)

private def f198 : Frame := frame ((⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨306,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p198k8 : fixed f198 128 8=395912023723 :=
  step (rfl : fixed f198 128 0=0) (by decide +kernel : part f198 128 0 8=395912023723)

private theorem p198k16 : fixed f198 128 16=5660016341378 :=
  step p198k8 (by decide +kernel : part f198 128 8 8=5264104317655)

private theorem p198k24 : fixed f198 128 24=23888202491855 :=
  step p198k16 (by decide +kernel : part f198 128 16 8=18228186150477)

private theorem p198k32 : fixed f198 128 32=59550564901935 :=
  step p198k24 (by decide +kernel : part f198 128 24 8=35662362410080)

private theorem p198k40 : fixed f198 128 40=110359636157499 :=
  step p198k32 (by decide +kernel : part f198 128 32 8=50809071255564)

private theorem p198k48 : fixed f198 128 48=170219941113126 :=
  step p198k40 (by decide +kernel : part f198 128 40 8=59860304955627)

private theorem p198k56 : fixed f198 128 56=233892557170416 :=
  step p198k48 (by decide +kernel : part f198 128 48 8=63672616057290)

private theorem p198k64 : fixed f198 128 64=299830227133878 :=
  step p198k56 (by decide +kernel : part f198 128 56 8=65937669963462)

private theorem p198k72 : fixed f198 128 72=371382692258176 :=
  step p198k64 (by decide +kernel : part f198 128 64 8=71552465124298)

private theorem p198k80 : fixed f198 128 80=459230470931942 :=
  step p198k72 (by decide +kernel : part f198 128 72 8=87847778673766)

private theorem p198k88 : fixed f198 128 88=543182363264631 :=
  step p198k80 (by decide +kernel : part f198 128 80 8=83951892332689)

private theorem p198k96 : fixed f198 128 96=622048914963453 :=
  step p198k88 (by decide +kernel : part f198 128 88 8=78866551698822)

private theorem p198k104 : fixed f198 128 104=751000510572772 :=
  step p198k96 (by decide +kernel : part f198 128 96 8=128951595609319)

private theorem p198k105 : fixed f198 128 105=774323805208138 :=
  step p198k104 (by decide +kernel : part f198 128 104 1=23323294635366)

theorem n198 : priced ⟨⟨⟨(19/50),(38731/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(3/8),(2/5)⟩,⟨306,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,105,0,(221/250),(9/40),0,1⟩ :=
  of_fixed p198k105 (by decide +kernel)

private def f200 : Frame := frame ((⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p200k8 : fixed f200 128 8=396709089629 :=
  step (rfl : fixed f200 128 0=0) (by decide +kernel : part f200 128 0 8=396709089629)

private theorem p200k16 : fixed f200 128 16=5709353975476 :=
  step p200k8 (by decide +kernel : part f200 128 8 8=5312644885847)

private theorem p200k24 : fixed f200 128 24=24362511601190 :=
  step p200k16 (by decide +kernel : part f200 128 16 8=18653157625714)

private theorem p200k32 : fixed f200 128 32=61636081356369 :=
  step p200k24 (by decide +kernel : part f200 128 24 8=37273569755179)

private theorem p200k40 : fixed f200 128 40=116291115169692 :=
  step p200k32 (by decide +kernel : part f200 128 32 8=54655033813323)

private theorem p200k48 : fixed f200 128 48=183098634100480 :=
  step p200k40 (by decide +kernel : part f200 128 40 8=66807518930788)

private theorem p200k56 : fixed f200 128 56=257463124608067 :=
  step p200k48 (by decide +kernel : part f200 128 48 8=74364490507587)

private theorem p200k64 : fixed f200 128 64=338800675077216 :=
  step p200k56 (by decide +kernel : part f200 128 56 8=81337550469149)

private theorem p200k72 : fixed f200 128 72=432965638715382 :=
  step p200k64 (by decide +kernel : part f200 128 64 8=94164963638166)

private theorem p200k80 : fixed f200 128 80=554266171624803 :=
  step p200k72 (by decide +kernel : part f200 128 72 8=121300532909421)

private theorem p200k88 : fixed f200 128 88=637736319799312 :=
  step p200k80 (by decide +kernel : part f200 128 80 8=83470148174509)

private theorem p200k96 : fixed f200 128 96=715339405272974 :=
  step p200k88 (by decide +kernel : part f200 128 88 8=77603085473662)

private theorem p200k104 : fixed f200 128 104=842518660617115 :=
  step p200k96 (by decide +kernel : part f200 128 96 8=127179255344141)

theorem n200 : priced ⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(31/32),(48633/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,2⟩ ⟨.gaussian,128,104,0,(883/1000),(2299/10000),0,1⟩ :=
  of_fixed p200k104 (by decide +kernel)

private def f204 : Frame := frame ((⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨299,306⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p204k8 : fixed f204 128 8=396641278458 :=
  step (rfl : fixed f204 128 0=0) (by decide +kernel : part f204 128 0 8=396641278458)

private theorem p204k16 : fixed f204 128 16=5702538728912 :=
  step p204k8 (by decide +kernel : part f204 128 8 8=5305897450454)

private theorem p204k24 : fixed f204 128 24=24258076512608 :=
  step p204k16 (by decide +kernel : part f204 128 16 8=18555537783696)

private theorem p204k32 : fixed f204 128 32=60958527847262 :=
  step p204k24 (by decide +kernel : part f204 128 24 8=36700451334654)

private theorem p204k40 : fixed f204 128 40=113654556773016 :=
  step p204k32 (by decide +kernel : part f204 128 32 8=52696028925754)

private theorem p204k48 : fixed f204 128 48=175753084682306 :=
  step p204k40 (by decide +kernel : part f204 128 40 8=62098527909290)

private theorem p204k56 : fixed f204 128 56=241099130632162 :=
  step p204k48 (by decide +kernel : part f204 128 48 8=65346045949856)

private theorem p204k64 : fixed f204 128 64=307254104123200 :=
  step p204k56 (by decide +kernel : part f204 128 56 8=66154973491038)

private theorem p204k72 : fixed f204 128 72=376893188464740 :=
  step p204k64 (by decide +kernel : part f204 128 64 8=69639084341540)

private theorem p204k80 : fixed f204 128 80=460248928359538 :=
  step p204k72 (by decide +kernel : part f204 128 72 8=83355739894798)

private theorem p204k88 : fixed f204 128 88=541028089050415 :=
  step p204k80 (by decide +kernel : part f204 128 80 8=80779160690877)

private theorem p204k96 : fixed f204 128 96=617482220725587 :=
  step p204k88 (by decide +kernel : part f204 128 88 8=76454131675172)

private theorem p204k104 : fixed f204 128 104=742879700877091 :=
  step p204k96 (by decide +kernel : part f204 128 96 8=125397480151504)

private theorem p204k106 : fixed f204 128 106=790846017291739 :=
  step p204k104 (by decide +kernel : part f204 128 104 2=47966316414648)

theorem n204 : priced ⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(3/8)⟩,⟨299,306⟩,⟨(3/4),(7/8)⟩⟩,1,2⟩ ⟨.gaussian,128,106,0,(107/125),(2387/10000),0,1⟩ :=
  of_fixed p204k106 (by decide +kernel)

private def f206 : Frame := frame ((⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(29/80)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p206k8 : fixed f206 128 8=396655754176 :=
  step (rfl : fixed f206 128 0=0) (by decide +kernel : part f206 128 0 8=396655754176)

private theorem p206k16 : fixed f206 128 16=5706139505015 :=
  step p206k8 (by decide +kernel : part f206 128 8 8=5309483750839)

private theorem p206k24 : fixed f206 128 24=24331924013601 :=
  step p206k16 (by decide +kernel : part f206 128 16 8=18625784508586)

private theorem p206k32 : fixed f206 128 32=61505018167053 :=
  step p206k24 (by decide +kernel : part f206 128 24 8=37173094153452)

private theorem p206k40 : fixed f206 128 40=115930254614288 :=
  step p206k32 (by decide +kernel : part f206 128 32 8=54425236447235)

private theorem p206k48 : fixed f206 128 48=182346401593653 :=
  step p206k40 (by decide +kernel : part f206 128 40 8=66416146979365)

private theorem p206k56 : fixed f206 128 56=256152400522115 :=
  step p206k48 (by decide +kernel : part f206 128 48 8=73805998928462)

private theorem p206k64 : fixed f206 128 64=336760739054466 :=
  step p206k56 (by decide +kernel : part f206 128 56 8=80608338532351)

private theorem p206k72 : fixed f206 128 72=427430913833225 :=
  step p206k64 (by decide +kernel : part f206 128 64 8=90670174778759)

private theorem p206k80 : fixed f206 128 80=534557666672676 :=
  step p206k72 (by decide +kernel : part f206 128 72 8=107126752839451)

private theorem p206k88 : fixed f206 128 88=616935234782343 :=
  step p206k80 (by decide +kernel : part f206 128 80 8=82377568109667)

private theorem p206k96 : fixed f206 128 96=693389366457515 :=
  step p206k88 (by decide +kernel : part f206 128 88 8=76454131675172)

private theorem p206k104 : fixed f206 128 104=817970647114944 :=
  step p206k96 (by decide +kernel : part f206 128 96 8=124581280657429)

private theorem p206k108 : fixed f206 128 108=899183502051926 :=
  step p206k104 (by decide +kernel : part f206 128 104 4=81212854936982)

theorem n206 : priced ⟨⟨⟨(38731/100000),(39461/100000)⟩,⟨(48633/50000),(97657/100000)⟩,⟨(7/20),(29/80)⟩,⟨299,306⟩,⟨(7/8),1⟩⟩,1,2⟩ ⟨.gaussian,128,108,0,(421/500),(487/2000),0,1⟩ :=
  of_fixed p206k108 (by decide +kernel)

end Borcea.HighDrift.Light.L299
