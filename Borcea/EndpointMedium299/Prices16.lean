import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2414 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (1423539) 10240), (Rat.mk' (86849448) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2414_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7213/10000)=f2414 := by decide +kernel

private theorem p2414k8 : fixed f2414 64 8=340473480737 :=
  step (rfl : fixed f2414 64 0=0) (by decide +kernel : part f2414 64 0 8=340473480737)

private theorem p2414k16 : fixed f2414 64 16=3156799181348 :=
  step p2414k8 (by decide +kernel : part f2414 64 8 8=2816325700611)

private theorem p2414k24 : fixed f2414 64 24=7872107268035 :=
  step p2414k16 (by decide +kernel : part f2414 64 16 8=4715308086687)

private theorem p2414k32 : fixed f2414 64 32=12453148818051 :=
  step p2414k24 (by decide +kernel : part f2414 64 24 8=4581041550016)

private theorem p2414k40 : fixed f2414 64 40=14230850483727 :=
  step p2414k32 (by decide +kernel : part f2414 64 32 8=1777701665676)

private theorem p2414k48 : fixed f2414 64 48=14380865205253 :=
  step p2414k40 (by decide +kernel : part f2414 64 40 8=150014721526)

private theorem p2414k56 : fixed f2414 64 56=14776303810803 :=
  step p2414k48 (by decide +kernel : part f2414 64 48 8=395438605550)

theorem n2414 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (7213/10000)) 64 56=14776303810803 := f2414_eq ▸ p2414k56

private def f2415 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (166635) 1024), (Rat.mk' (99256512) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (102017) 125000)⟩

private theorem f2415_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7213/10000)=f2415 := by decide +kernel

private theorem p2415k8 : fixed f2415 32 8=190902853906 :=
  step (rfl : fixed f2415 32 0=0) (by decide +kernel : part f2415 32 0 8=190902853906)

private theorem p2415k16 : fixed f2415 32 16=700596734783 :=
  step p2415k8 (by decide +kernel : part f2415 32 8 8=509693880877)

private theorem p2415k24 : fixed f2415 32 24=780300793640 :=
  step p2415k16 (by decide +kernel : part f2415 32 16 8=79704058857)

private theorem p2415k28 : fixed f2415 32 28=795018790460 :=
  step p2415k24 (by decide +kernel : part f2415 32 24 4=14717996820)

theorem n2415 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (7213/10000)) 32 28=795018790460 := f2415_eq ▸ p2415k28

private def f2416 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (309142678) 1953125), (Rat.mk' (28702148907) 100000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (3362821) 4000000)⟩

private theorem f2416_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)=f2416 := by decide +kernel

private theorem p2416k8 : fixed f2416 128 8=387912750141 :=
  step (rfl : fixed f2416 128 0=0) (by decide +kernel : part f2416 128 0 8=387912750141)

private theorem p2416k16 : fixed f2416 128 16=5192226769649 :=
  step p2416k8 (by decide +kernel : part f2416 128 8 8=4804314019508)

private theorem p2416k24 : fixed f2416 128 24=19826381309249 :=
  step p2416k16 (by decide +kernel : part f2416 128 16 8=14634154539600)

private theorem p2416k32 : fixed f2416 128 32=43897713197237 :=
  step p2416k24 (by decide +kernel : part f2416 128 24 8=24071331887988)

private theorem p2416k40 : fixed f2416 128 40=72102016268859 :=
  step p2416k32 (by decide +kernel : part f2416 128 32 8=28204303071622)

private theorem p2416k48 : fixed f2416 128 48=99566825808535 :=
  step p2416k40 (by decide +kernel : part f2416 128 40 8=27464809539676)

private theorem p2416k56 : fixed f2416 128 56=124317225797698 :=
  step p2416k48 (by decide +kernel : part f2416 128 48 8=24750399989163)

private theorem p2416k64 : fixed f2416 128 64=146455335866815 :=
  step p2416k56 (by decide +kernel : part f2416 128 56 8=22138110069117)

private theorem p2416k72 : fixed f2416 128 72=159047127915465 :=
  step p2416k64 (by decide +kernel : part f2416 128 64 8=12591792048650)

private theorem p2416k80 : fixed f2416 128 80=161188055004927 :=
  step p2416k72 (by decide +kernel : part f2416 128 72 8=2140927089462)

private theorem p2416k88 : fixed f2416 128 88=161514108734118 :=
  step p2416k80 (by decide +kernel : part f2416 128 80 8=326053729191)

private theorem p2416k96 : fixed f2416 128 96=161906146516077 :=
  step p2416k88 (by decide +kernel : part f2416 128 88 8=392037781959)

private theorem p2416k104 : fixed f2416 128 104=162963987053077 :=
  step p2416k96 (by decide +kernel : part f2416 128 96 8=1057840537000)

private theorem p2416k112 : fixed f2416 128 112=164415626128338 :=
  step p2416k104 (by decide +kernel : part f2416 128 104 8=1451639075261)

theorem n2416 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6943/10000)) 128 112=164415626128338 := f2416_eq ▸ p2416k112

private def f2418 : Frame := ⟨(Rat.mk' (2876) 3125), (Rat.mk' (1423539) 10240), (Rat.mk' (99256512) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (155023833) 156250000)⟩

private theorem f2418_eq : frame ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3497/5000)=f2418 := by decide +kernel

private theorem p2418k8 : fixed f2418 64 8=323370457175 :=
  step (rfl : fixed f2418 64 0=0) (by decide +kernel : part f2418 64 0 8=323370457175)

private theorem p2418k16 : fixed f2418 64 16=2643515193859 :=
  step p2418k8 (by decide +kernel : part f2418 64 8 8=2320144736684)

private theorem p2418k24 : fixed f2418 64 24=5946281713089 :=
  step p2418k16 (by decide +kernel : part f2418 64 16 8=3302766519230)

private theorem p2418k32 : fixed f2418 64 32=9214544547321 :=
  step p2418k24 (by decide +kernel : part f2418 64 24 8=3268262834232)

private theorem p2418k40 : fixed f2418 64 40=10901184692512 :=
  step p2418k32 (by decide +kernel : part f2418 64 32 8=1686640145191)

private theorem p2418k48 : fixed f2418 64 48=11051199414038 :=
  step p2418k40 (by decide +kernel : part f2418 64 40 8=150014721526)

private theorem p2418k56 : fixed f2418 64 56=12100633999168 :=
  step p2418k48 (by decide +kernel : part f2418 64 48 8=1049434585130)

theorem n2418 : fixed (frame ⟨⟨(69/80),(2876/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3497/5000)) 64 56=12100633999168 := f2418_eq ▸ p2418k56

private def f2419 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (309142678) 1953125), (Rat.mk' (28702148907) 100000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2419_eq : frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)=f2419 := by decide +kernel

private theorem p2419k8 : fixed f2419 64 8=312919173564 :=
  step (rfl : fixed f2419 64 0=0) (by decide +kernel : part f2419 64 0 8=312919173564)

private theorem p2419k16 : fixed f2419 64 16=2359129613352 :=
  step p2419k8 (by decide +kernel : part f2419 64 8 8=2046210439788)

private theorem p2419k24 : fixed f2419 64 24=4943209157670 :=
  step p2419k16 (by decide +kernel : part f2419 64 16 8=2584079544318)

private theorem p2419k32 : fixed f2419 64 32=7359122128629 :=
  step p2419k24 (by decide +kernel : part f2419 64 24 8=2415912970959)

private theorem p2419k40 : fixed f2419 64 40=8418641642511 :=
  step p2419k32 (by decide +kernel : part f2419 64 32 8=1059519513882)

private theorem p2419k48 : fixed f2419 64 48=8485388235494 :=
  step p2419k40 (by decide +kernel : part f2419 64 40 8=66746592983)

private theorem p2419k56 : fixed f2419 64 56=9059989269988 :=
  step p2419k48 (by decide +kernel : part f2419 64 48 8=574601034494)

theorem n2419 : fixed (frame ⟨⟨(2876/3125),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6727/10000)) 64 56=9059989269988 := f2419_eq ▸ p2419k56

private def f2420 : Frame := ⟨(Rat.mk' (97813) 100000), (Rat.mk' (1423539) 10240), (Rat.mk' (28702148907) 100000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2420_eq : frame ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)=f2420 := by decide +kernel

private theorem p2420k8 : fixed f2420 64 8=306643329451 :=
  step (rfl : fixed f2420 64 0=0) (by decide +kernel : part f2420 64 0 8=306643329451)

private theorem p2420k16 : fixed f2420 64 16=2160480057461 :=
  step p2420k8 (by decide +kernel : part f2420 64 8 8=1853836728010)

private theorem p2420k24 : fixed f2420 64 24=4122428833983 :=
  step p2420k16 (by decide +kernel : part f2420 64 16 8=1961948776522)

private theorem p2420k32 : fixed f2420 64 32=5675443511352 :=
  step p2420k24 (by decide +kernel : part f2420 64 24 8=1553014677369)

private theorem p2420k40 : fixed f2420 64 40=7101981199837 :=
  step p2420k32 (by decide +kernel : part f2420 64 32 8=1426537688485)

private theorem p2420k48 : fixed f2420 64 48=7300196693680 :=
  step p2420k40 (by decide +kernel : part f2420 64 40 8=198215493843)

private theorem p2420k56 : fixed f2420 64 56=8928113257291 :=
  step p2420k48 (by decide +kernel : part f2420 64 48 8=1627916563611)

theorem n2420 : fixed (frame ⟨⟨(69/80),(97813/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3189/5000)) 64 56=8928113257291 := f2420_eq ▸ p2420k56

private def f2437 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (2860647507731) 20000000000), (Rat.mk' (169024540167) 800000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1730549) 2000000)⟩

private theorem f2437_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1337/2000)=f2437 := by decide +kernel

private theorem p2437k8 : fixed f2437 128 8=390129638300 :=
  step (rfl : fixed f2437 128 0=0) (by decide +kernel : part f2437 128 0 8=390129638300)

private theorem p2437k16 : fixed f2437 128 16=5319094968506 :=
  step p2437k8 (by decide +kernel : part f2437 128 8 8=4928965330206)

private theorem p2437k24 : fixed f2437 128 24=20911831686397 :=
  step p2437k16 (by decide +kernel : part f2437 128 16 8=15592736717891)

private theorem p2437k32 : fixed f2437 128 32=48044965166520 :=
  step p2437k24 (by decide +kernel : part f2437 128 24 8=27133133480123)

private theorem p2437k40 : fixed f2437 128 40=82272300314746 :=
  step p2437k32 (by decide +kernel : part f2437 128 32 8=34227335148226)

private theorem p2437k48 : fixed f2437 128 48=118722550095217 :=
  step p2437k40 (by decide +kernel : part f2437 128 40 8=36450249780471)

private theorem p2437k56 : fixed f2437 128 56=155108236278118 :=
  step p2437k48 (by decide +kernel : part f2437 128 48 8=36385686182901)

private theorem p2437k64 : fixed f2437 128 64=191503095294680 :=
  step p2437k56 (by decide +kernel : part f2437 128 56 8=36394859016562)

private theorem p2437k72 : fixed f2437 128 72=212821765795215 :=
  step p2437k64 (by decide +kernel : part f2437 128 64 8=21318670500535)

private theorem p2437k80 : fixed f2437 128 80=217417983418043 :=
  step p2437k72 (by decide +kernel : part f2437 128 72 8=4596217622828)

private theorem p2437k88 : fixed f2437 128 88=218431937239690 :=
  step p2437k80 (by decide +kernel : part f2437 128 80 8=1013953821647)

private theorem p2437k96 : fixed f2437 128 96=219756004594939 :=
  step p2437k88 (by decide +kernel : part f2437 128 88 8=1324067355249)

private theorem p2437k104 : fixed f2437 128 104=223165946949844 :=
  step p2437k96 (by decide +kernel : part f2437 128 96 8=3409942354905)

private theorem p2437k108 : fixed f2437 128 108=226799476023486 :=
  step p2437k104 (by decide +kernel : part f2437 128 104 4=3633529073642)

theorem n2437 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1337/2000)) 128 108=226799476023486 := f2437_eq ▸ p2437k108

private def f2438 : Frame := ⟨(Rat.mk' (51797) 50000), (Rat.mk' (25745827569579) 160000000000), (Rat.mk' (18780504463) 80000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1730549) 2000000)⟩

private theorem f2438_eq : frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1337/2000)=f2438 := by decide +kernel

private theorem p2438k8 : fixed f2438 64 8=331040969063 :=
  step (rfl : fixed f2438 64 0=0) (by decide +kernel : part f2438 64 0 8=331040969063)

private theorem p2438k16 : fixed f2438 64 16=2863195302883 :=
  step p2438k8 (by decide +kernel : part f2438 64 8 8=2532154333820)

private theorem p2438k24 : fixed f2438 64 24=6738526571209 :=
  step p2438k16 (by decide +kernel : part f2438 64 16 8=3875331268326)

private theorem p2438k32 : fixed f2438 64 32=10477893525165 :=
  step p2438k24 (by decide +kernel : part f2438 64 24 8=3739366953956)

private theorem p2438k40 : fixed f2438 64 40=11578912887491 :=
  step p2438k32 (by decide +kernel : part f2438 64 32 8=1101019362326)

private theorem p2438k48 : fixed f2438 64 48=11656863018747 :=
  step p2438k40 (by decide +kernel : part f2438 64 40 8=77950131256)

private theorem p2438k56 : fixed f2438 64 56=11942213417974 :=
  step p2438k48 (by decide +kernel : part f2438 64 48 8=285350399227)

private theorem p2438k57 : fixed f2438 64 57=11946511423259 :=
  step p2438k56 (by decide +kernel : part f2438 64 56 1=4298005285)

theorem n2438 : fixed (frame ⟨⟨(97813/100000),(51797/50000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1337/2000)) 64 57=11946511423259 := f2438_eq ▸ p2438k57

private def f2439 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (802195833491) 5000000000), (Rat.mk' (1071875) 4096), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2439_eq : frame ⟨⟨(51797/50000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3219/5000)=f2439 := by decide +kernel

private theorem p2439k8 : fixed f2439 128 8=387766127520 :=
  step (rfl : fixed f2439 128 0=0) (by decide +kernel : part f2439 128 0 8=387766127520)

private theorem p2439k16 : fixed f2439 128 16=5186107910585 :=
  step p2439k8 (by decide +kernel : part f2439 128 8 8=4798341783065)

private theorem p2439k24 : fixed f2439 128 24=19817386121744 :=
  step p2439k16 (by decide +kernel : part f2439 128 16 8=14631278211159)

private theorem p2439k32 : fixed f2439 128 32=44084449639151 :=
  step p2439k24 (by decide +kernel : part f2439 128 24 8=24267063517407)

private theorem p2439k40 : fixed f2439 128 40=73187212502308 :=
  step p2439k32 (by decide +kernel : part f2439 128 32 8=29102762863157)

private theorem p2439k48 : fixed f2439 128 48=102882878803040 :=
  step p2439k40 (by decide +kernel : part f2439 128 40 8=29695666300732)

private theorem p2439k56 : fixed f2439 128 56=131777549723702 :=
  step p2439k48 (by decide +kernel : part f2439 128 48 8=28894670920662)

private theorem p2439k64 : fixed f2439 128 64=160460441694286 :=
  step p2439k56 (by decide +kernel : part f2439 128 56 8=28682891970584)

private theorem p2439k72 : fixed f2439 128 72=174530814898764 :=
  step p2439k64 (by decide +kernel : part f2439 128 64 8=14070373204478)

private theorem p2439k80 : fixed f2439 128 80=177063597691678 :=
  step p2439k72 (by decide +kernel : part f2439 128 72 8=2532782792914)

private theorem p2439k88 : fixed f2439 128 88=177562912974192 :=
  step p2439k80 (by decide +kernel : part f2439 128 80 8=499315282514)

private theorem p2439k96 : fixed f2439 128 96=178232170325441 :=
  step p2439k88 (by decide +kernel : part f2439 128 88 8=669257351249)

private theorem p2439k104 : fixed f2439 128 104=179987235971796 :=
  step p2439k96 (by decide +kernel : part f2439 128 96 8=1755065646355)

private theorem p2439k112 : fixed f2439 128 112=182618787986814 :=
  step p2439k104 (by decide +kernel : part f2439 128 104 8=2631552015018)

private theorem p2439k114 : fixed f2439 128 114=182703276238699 :=
  step p2439k112 (by decide +kernel : part f2439 128 112 2=84488251885)

theorem n2439 : fixed (frame ⟨⟨(51797/50000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (3219/5000)) 128 114=182703276238699 := f2439_eq ▸ p2439k114

private def f2440 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (66971680783) 400000000), (Rat.mk' (153125) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2440_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3219/5000)=f2440 := by decide +kernel

private theorem p2440k8 : fixed f2440 128 8=386790551715 :=
  step (rfl : fixed f2440 128 0=0) (by decide +kernel : part f2440 128 0 8=386790551715)

private theorem p2440k16 : fixed f2440 128 16=5131703052884 :=
  step p2440k8 (by decide +kernel : part f2440 128 8 8=4744912501169)

private theorem p2440k24 : fixed f2440 128 24=19372471133020 :=
  step p2440k16 (by decide +kernel : part f2440 128 16 8=14240768080136)

private theorem p2440k32 : fixed f2440 128 32=42476820594683 :=
  step p2440k24 (by decide +kernel : part f2440 128 24 8=23104349461663)

private theorem p2440k40 : fixed f2440 128 40=69472791424418 :=
  step p2440k32 (by decide +kernel : part f2440 128 32 8=26995970829735)

private theorem p2440k48 : fixed f2440 128 48=96277618486898 :=
  step p2440k40 (by decide +kernel : part f2440 128 40 8=26804827062480)

private theorem p2440k56 : fixed f2440 128 56=121697689127960 :=
  step p2440k48 (by decide +kernel : part f2440 128 48 8=25420070641062)

private theorem p2440k64 : fixed f2440 128 64=146372972522580 :=
  step p2440k56 (by decide +kernel : part f2440 128 56 8=24675283394620)

private theorem p2440k72 : fixed f2440 128 72=157943854027171 :=
  step p2440k64 (by decide +kernel : part f2440 128 64 8=11570881504591)

private theorem p2440k80 : fixed f2440 128 80=159847273994995 :=
  step p2440k72 (by decide +kernel : part f2440 128 72 8=1903419967824)

private theorem p2440k88 : fixed f2440 128 88=160186987936482 :=
  step p2440k80 (by decide +kernel : part f2440 128 80 8=339713941487)

private theorem p2440k96 : fixed f2440 128 96=160638417043371 :=
  step p2440k88 (by decide +kernel : part f2440 128 88 8=451429106889)

private theorem p2440k104 : fixed f2440 128 104=161849364102147 :=
  step p2440k96 (by decide +kernel : part f2440 128 96 8=1210947058776)

private theorem p2440k112 : fixed f2440 128 112=163668768732114 :=
  step p2440k104 (by decide +kernel : part f2440 128 104 8=1819404629967)

private theorem p2440k114 : fixed f2440 128 114=163720232813144 :=
  step p2440k112 (by decide +kernel : part f2440 128 112 2=51464081030)

theorem n2440 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (3219/5000)) 128 114=163720232813144 := f2440_eq ▸ p2440k114

private def f2442 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2860647507731) 20000000000), (Rat.mk' (275625) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2442_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)=f2442 := by decide +kernel

private theorem p2442k8 : fixed f2442 128 8=384716649670 :=
  step (rfl : fixed f2442 128 0=0) (by decide +kernel : part f2442 128 0 8=384716649670)

private theorem p2442k16 : fixed f2442 128 16=5020574679773 :=
  step p2442k8 (by decide +kernel : part f2442 128 8 8=4635858030103)

private theorem p2442k24 : fixed f2442 128 24=18543080387311 :=
  step p2442k16 (by decide +kernel : part f2442 128 16 8=13522505707538)

private theorem p2442k32 : fixed f2442 128 32=39863770595549 :=
  step p2442k24 (by decide +kernel : part f2442 128 24 8=21320690208238)

private theorem p2442k40 : fixed f2442 128 40=64546572415684 :=
  step p2442k32 (by decide +kernel : part f2442 128 32 8=24682801820135)

private theorem p2442k48 : fixed f2442 128 48=90181433224259 :=
  step p2442k40 (by decide +kernel : part f2442 128 40 8=25634860808575)

private theorem p2442k56 : fixed f2442 128 56=117744498130209 :=
  step p2442k48 (by decide +kernel : part f2442 128 48 8=27563064905950)

private theorem p2442k64 : fixed f2442 128 64=150385577543471 :=
  step p2442k56 (by decide +kernel : part f2442 128 56 8=32641079413262)

private theorem p2442k72 : fixed f2442 128 72=173340406261450 :=
  step p2442k64 (by decide +kernel : part f2442 128 64 8=22954828717979)

private theorem p2442k80 : fixed f2442 128 80=178518409688866 :=
  step p2442k72 (by decide +kernel : part f2442 128 72 8=5178003427416)

private theorem p2442k88 : fixed f2442 128 88=179822577414018 :=
  step p2442k80 (by decide +kernel : part f2442 128 80 8=1304167725152)

private theorem p2442k96 : fixed f2442 128 96=181608018050436 :=
  step p2442k88 (by decide +kernel : part f2442 128 88 8=1785440636418)

private theorem p2442k104 : fixed f2442 128 104=186034869766595 :=
  step p2442k96 (by decide +kernel : part f2442 128 96 8=4426851716159)

private theorem p2442k109 : fixed f2442 128 109=193713056555528 :=
  step p2442k104 (by decide +kernel : part f2442 128 104 5=7678186788933)

theorem n2442 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(9/16)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)) 128 109=193713056555528 := f2442_eq ▸ p2442k109

private def f2443 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (25745827569579) 160000000000), (Rat.mk' (153125) 512), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2443_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)=f2443 := by decide +kernel

private theorem p2443k8 : fixed f2443 64 8=311910443019 :=
  step (rfl : fixed f2443 64 0=0) (by decide +kernel : part f2443 64 0 8=311910443019)

private theorem p2443k16 : fixed f2443 64 16=2332064599320 :=
  step p2443k8 (by decide +kernel : part f2443 64 8 8=2020154156301)

private theorem p2443k24 : fixed f2443 64 24=4933520142768 :=
  step p2443k16 (by decide +kernel : part f2443 64 16 8=2601455543448)

private theorem p2443k32 : fixed f2443 64 32=7970938218452 :=
  step p2443k24 (by decide +kernel : part f2443 64 24 8=3037418075684)

private theorem p2443k40 : fixed f2443 64 40=9171756190527 :=
  step p2443k32 (by decide +kernel : part f2443 64 32 8=1200817972075)

private theorem p2443k48 : fixed f2443 64 48=9277090875948 :=
  step p2443k40 (by decide +kernel : part f2443 64 40 8=105334685421)

private theorem p2443k56 : fixed f2443 64 56=10175790822704 :=
  step p2443k48 (by decide +kernel : part f2443 64 48 8=898699946756)

private theorem p2443k57 : fixed f2443 64 57=10328626505349 :=
  step p2443k56 (by decide +kernel : part f2443 64 56 1=152835682645)

theorem n2443 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)) 64 57=10328626505349 := f2443_eq ▸ p2443k57

private def f2444 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2860647507731) 20000000000), (Rat.mk' (153125) 512), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2444_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5897/10000)=f2444 := by decide +kernel

private theorem p2444k8 : fixed f2444 64 8=304454949648 :=
  step (rfl : fixed f2444 64 0=0) (by decide +kernel : part f2444 64 0 8=304454949648)

private theorem p2444k16 : fixed f2444 64 16=2105758861152 :=
  step p2444k8 (by decide +kernel : part f2444 64 8 8=1801303911504)

private theorem p2444k24 : fixed f2444 64 24=3949471877662 :=
  step p2444k16 (by decide +kernel : part f2444 64 16 8=1843713016510)

private theorem p2444k32 : fixed f2444 64 32=5373771092046 :=
  step p2444k24 (by decide +kernel : part f2444 64 24 8=1424299214384)

private theorem p2444k40 : fixed f2444 64 40=6781246968940 :=
  step p2444k32 (by decide +kernel : part f2444 64 32 8=1407475876894)

private theorem p2444k48 : fixed f2444 64 48=7055628026648 :=
  step p2444k40 (by decide +kernel : part f2444 64 40 8=274381057708)

private theorem p2444k56 : fixed f2444 64 56=9050228079654 :=
  step p2444k48 (by decide +kernel : part f2444 64 48 8=1994600053006)

private theorem p2444k57 : fixed f2444 64 57=10236642041454 :=
  step p2444k56 (by decide +kernel : part f2444 64 56 1=1186413961800)

theorem n2444 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5897/10000)) 64 57=10236642041454 := f2444_eq ▸ p2444k57

private def f2453 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2860647507731) 16000000000), (Rat.mk' (91875) 256), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1139) 1280)⟩

private theorem f2453_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3219/5000)=f2453 := by decide +kernel

private theorem p2453k8 : fixed f2453 128 8=385211141316 :=
  step (rfl : fixed f2453 128 0=0) (by decide +kernel : part f2453 128 0 8=385211141316)

private theorem p2453k16 : fixed f2453 128 16=5044683558379 :=
  step p2453k8 (by decide +kernel : part f2453 128 8 8=4659472417063)

private theorem p2453k24 : fixed f2453 128 24=18673780594522 :=
  step p2453k16 (by decide +kernel : part f2453 128 16 8=13629097036143)

private theorem p2453k32 : fixed f2453 128 32=40008558892824 :=
  step p2453k24 (by decide +kernel : part f2453 128 24 8=21334778298302)

private theorem p2453k40 : fixed f2453 128 40=63903979396610 :=
  step p2453k32 (by decide +kernel : part f2453 128 32 8=23895420503786)

private theorem p2453k48 : fixed f2453 128 48=86601773447859 :=
  step p2453k40 (by decide +kernel : part f2453 128 40 8=22697794051249)

private theorem p2453k56 : fixed f2453 128 56=107246174707884 :=
  step p2453k48 (by decide +kernel : part f2453 128 48 8=20644401260025)

private theorem p2453k64 : fixed f2453 128 64=126569505916668 :=
  step p2453k56 (by decide +kernel : part f2453 128 56 8=19323331208784)

private theorem p2453k72 : fixed f2453 128 72=134999214891876 :=
  step p2453k64 (by decide +kernel : part f2453 128 64 8=8429708975208)

private theorem p2453k80 : fixed f2453 128 80=136197759839767 :=
  step p2453k72 (by decide +kernel : part f2453 128 72 8=1198544947891)

private theorem p2453k88 : fixed f2453 128 88=136379498601176 :=
  step p2453k80 (by decide +kernel : part f2453 128 80 8=181738761409)

private theorem p2453k96 : fixed f2453 128 96=136617622159337 :=
  step p2453k88 (by decide +kernel : part f2453 128 88 8=238123558161)

private theorem p2453k104 : fixed f2453 128 104=137280436453446 :=
  step p2453k96 (by decide +kernel : part f2453 128 96 8=662814294109)

private theorem p2453k112 : fixed f2453 128 112=138281363015497 :=
  step p2453k104 (by decide +kernel : part f2453 128 104 8=1000926562051)

private theorem p2453k114 : fixed f2453 128 114=138304396729277 :=
  step p2453k112 (by decide +kernel : part f2453 128 112 2=23033713780)

theorem n2453 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (3219/5000)) 128 114=138304396729277 := f2453_eq ▸ p2453k114

private def f2454 : Frame := ⟨(Rat.mk' (35) 32), (Rat.mk' (2860647507731) 16000000000), (Rat.mk' (91875) 256), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2454_eq : frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)=f2454 := by decide +kernel

private theorem p2454k8 : fixed f2454 64 8=302390815593 :=
  step (rfl : fixed f2454 64 0=0) (by decide +kernel : part f2454 64 0 8=302390815593)

private theorem p2454k16 : fixed f2454 64 16=2090339613067 :=
  step p2454k8 (by decide +kernel : part f2454 64 8 8=1787948797474)

private theorem p2454k24 : fixed f2454 64 24=4088913847054 :=
  step p2454k16 (by decide +kernel : part f2454 64 16 8=1998574233987)

private theorem p2454k32 : fixed f2454 64 32=6171566295890 :=
  step p2454k24 (by decide +kernel : part f2454 64 24 8=2082652448836)

private theorem p2454k40 : fixed f2454 64 40=6887662052855 :=
  step p2454k32 (by decide +kernel : part f2454 64 32 8=716095756965)

private theorem p2454k48 : fixed f2454 64 48=6928143440434 :=
  step p2454k40 (by decide +kernel : part f2454 64 40 8=40481387579)

private theorem p2454k56 : fixed f2454 64 56=7327630067562 :=
  step p2454k48 (by decide +kernel : part f2454 64 48 8=399486627128)

private theorem p2454k57 : fixed f2454 64 57=7389476033152 :=
  step p2454k56 (by decide +kernel : part f2454 64 56 1=61845965590)

theorem n2454 : fixed (frame ⟨⟨(97813/100000),(35/32)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (6231/10000)) 64 57=7389476033152 := f2454_eq ▸ p2454k57

private def f2463 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (366275) 2048), (Rat.mk' (3656499961) 10000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2463_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (5981/10000)=f2463 := by decide +kernel

private theorem p2463k8 : fixed f2463 32 8=165079947116 :=
  step (rfl : fixed f2463 32 0=0) (by decide +kernel : part f2463 32 0 8=165079947116)

private theorem p2463k16 : fixed f2463 32 16=368940323657 :=
  step p2463k8 (by decide +kernel : part f2463 32 8 8=203860376541)

private theorem p2463k24 : fixed f2463 32 24=418351525856 :=
  step p2463k16 (by decide +kernel : part f2463 32 16 8=49411202199)

private theorem p2463k29 : fixed f2463 32 29=471503907825 :=
  step p2463k24 (by decide +kernel : part f2463 32 24 5=53152381969)

theorem n2463 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (5981/10000)) 32 29=471503907825 := f2463_eq ▸ p2463k29

private def f2465 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (366275) 2048), (Rat.mk' (25595499727) 80000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1877973) 2000000)⟩

private theorem f2465_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (5981/10000)=f2465 := by decide +kernel

private theorem p2465k8 : fixed f2465 128 8=385358685071 :=
  step (rfl : fixed f2465 128 0=0) (by decide +kernel : part f2465 128 0 8=385358685071)

private theorem p2465k16 : fixed f2465 128 16=5055223587726 :=
  step p2465k8 (by decide +kernel : part f2465 128 8 8=4669864902655)

private theorem p2465k24 : fixed f2465 128 24=18801381035742 :=
  step p2465k16 (by decide +kernel : part f2465 128 16 8=13746157448016)

private theorem p2465k32 : fixed f2465 128 32=40675194266591 :=
  step p2465k24 (by decide +kernel : part f2465 128 24 8=21873813230849)

private theorem p2465k40 : fixed f2465 128 40=66028058397556 :=
  step p2465k32 (by decide +kernel : part f2465 128 32 8=25352864130965)

private theorem p2465k48 : fixed f2465 128 48=91603897677228 :=
  step p2465k40 (by decide +kernel : part f2465 128 40 8=25575839279672)

private theorem p2465k56 : fixed f2465 128 56=117091839458338 :=
  step p2465k48 (by decide +kernel : part f2465 128 48 8=25487941781110)

private theorem p2465k64 : fixed f2465 128 64=142851688723320 :=
  step p2465k56 (by decide +kernel : part f2465 128 56 8=25759849264982)

private theorem p2465k72 : fixed f2465 128 72=152806896627207 :=
  step p2465k64 (by decide +kernel : part f2465 128 64 8=9955207903887)

private theorem p2465k80 : fixed f2465 128 80=154376143241797 :=
  step p2465k72 (by decide +kernel : part f2465 128 72 8=1569246614590)

private theorem p2465k88 : fixed f2465 128 88=154702472549891 :=
  step p2465k80 (by decide +kernel : part f2465 128 80 8=326329308094)

private theorem p2465k96 : fixed f2465 128 96=155169649597135 :=
  step p2465k88 (by decide +kernel : part f2465 128 88 8=467177047244)

private theorem p2465k104 : fixed f2465 128 104=155793983767192 :=
  step p2465k96 (by decide +kernel : part f2465 128 96 8=624334170057)

private theorem p2465k112 : fixed f2465 128 112=155908422210008 :=
  step p2465k104 (by decide +kernel : part f2465 128 104 8=114438442816)

private theorem p2465k115 : fixed f2465 128 115=155922690136587 :=
  step p2465k112 (by decide +kernel : part f2465 128 112 3=14267926579)

theorem n2465 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (5981/10000)) 128 115=155922690136587 := f2465_eq ▸ p2465k115

private def f2466 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (214375) 1024), (Rat.mk' (3656499961) 10000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1877973) 2000000)⟩

private theorem f2466_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (5981/10000)=f2466 := by decide +kernel

private theorem p2466k8 : fixed f2466 64 8=310929232777 :=
  step (rfl : fixed f2466 64 0=0) (by decide +kernel : part f2466 64 0 8=310929232777)

private theorem p2466k16 : fixed f2466 64 16=2312115732182 :=
  step p2466k8 (by decide +kernel : part f2466 64 8 8=2001186499405)

private theorem p2466k24 : fixed f2466 64 24=4804371521255 :=
  step p2466k16 (by decide +kernel : part f2466 64 16 8=2492255789073)

private theorem p2466k32 : fixed f2466 64 32=7034018825828 :=
  step p2466k24 (by decide +kernel : part f2466 64 24 8=2229647304573)

private theorem p2466k40 : fixed f2466 64 40=7401552678983 :=
  step p2466k32 (by decide +kernel : part f2466 64 32 8=367533853155)

private theorem p2466k48 : fixed f2466 64 48=7417722367716 :=
  step p2466k40 (by decide +kernel : part f2466 64 40 8=16169688733)

private theorem p2466k56 : fixed f2466 64 56=7431936042399 :=
  step p2466k48 (by decide +kernel : part f2466 64 48 8=14213674683)

private theorem p2466k57 : fixed f2466 64 57=7432042825139 :=
  step p2466k56 (by decide +kernel : part f2466 64 56 1=106782740)

theorem n2466 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (5981/10000)) 64 57=7432042825139 := f2466_eq ▸ p2466k57

private def f2467 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (366275) 2048), (Rat.mk' (3656499961) 10000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2467_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2893/5000)=f2467 := by decide +kernel

private theorem p2467k8 : fixed f2467 64 8=302767505329 :=
  step (rfl : fixed f2467 64 0=0) (by decide +kernel : part f2467 64 0 8=302767505329)

private theorem p2467k16 : fixed f2467 64 16=2099255192960 :=
  step p2467k8 (by decide +kernel : part f2467 64 8 8=1796487687631)

private theorem p2467k24 : fixed f2467 64 24=4123504477409 :=
  step p2467k16 (by decide +kernel : part f2467 64 16 8=2024249284449)

private theorem p2467k32 : fixed f2467 64 32=6518875515851 :=
  step p2467k24 (by decide +kernel : part f2467 64 24 8=2395371038442)

private theorem p2467k40 : fixed f2467 64 40=7375803952451 :=
  step p2467k32 (by decide +kernel : part f2467 64 32 8=856928436600)

private theorem p2467k48 : fixed f2467 64 48=7451627888804 :=
  step p2467k40 (by decide +kernel : part f2467 64 40 8=75823936353)

private theorem p2467k56 : fixed f2467 64 56=8079599145656 :=
  step p2467k48 (by decide +kernel : part f2467 64 48 8=627971256852)

private theorem p2467k57 : fixed f2467 64 57=8386056951396 :=
  step p2467k56 (by decide +kernel : part f2467 64 56 1=306457805740)

theorem n2467 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2893/5000)) 64 57=8386056951396 := f2467_eq ▸ p2467k57

private def f2468 : Frame := ⟨(Rat.mk' (60469) 50000), (Rat.mk' (366275) 2048), (Rat.mk' (3656499961) 10000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2468_eq : frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)=f2468 := by decide +kernel

private theorem p2468k8 : fixed f2468 32 8=115904267877 :=
  step (rfl : fixed f2468 32 0=0) (by decide +kernel : part f2468 32 0 8=115904267877)

private theorem p2468k16 : fixed f2468 32 16=234984753357 :=
  step p2468k8 (by decide +kernel : part f2468 32 8 8=119080485480)

private theorem p2468k24 : fixed f2468 32 24=292155269661 :=
  step p2468k16 (by decide +kernel : part f2468 32 16 8=57170516304)

private theorem p2468k29 : fixed f2468 32 29=533124049710 :=
  step p2468k24 (by decide +kernel : part f2468 32 24 5=240968780049)

theorem n2468 : fixed (frame ⟨⟨(35/32),(60469/50000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (5471/10000)) 32 29=533124049710 := f2468_eq ▸ p2468k29

end Borcea.HighDrift.Light.Remaining299
