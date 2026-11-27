import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f375 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f375_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f375 := by decide +kernel

private theorem p375k8 : fixed f375 128 8=395164136123 :=
  step (rfl : fixed f375 128 0=0) (by decide +kernel : part f375 128 0 8=395164136123)

private theorem p375k16 : fixed f375 128 16=5615124670986 :=
  step p375k8 (by decide +kernel : part f375 128 8 8=5219960534863)

private theorem p375k24 : fixed f375 128 24=23483049083565 :=
  step p375k16 (by decide +kernel : part f375 128 16 8=17867924412579)

private theorem p375k32 : fixed f375 128 32=57922707808148 :=
  step p375k24 (by decide +kernel : part f375 128 24 8=34439658724583)

private theorem p375k40 : fixed f375 128 40=106244611659951 :=
  step p375k32 (by decide +kernel : part f375 128 32 8=48321903851803)

private theorem p375k48 : fixed f375 128 48=162519582168696 :=
  step p375k40 (by decide +kernel : part f375 128 40 8=56274970508745)

private theorem p375k56 : fixed f375 128 56=222222738160996 :=
  step p375k48 (by decide +kernel : part f375 128 48 8=59703155992300)

private theorem p375k64 : fixed f375 128 64=284847407336073 :=
  step p375k56 (by decide +kernel : part f375 128 56 8=62624669175077)

private theorem p375k72 : fixed f375 128 72=355295315258485 :=
  step p375k64 (by decide +kernel : part f375 128 64 8=70447907922412)

private theorem p375k80 : fixed f375 128 80=445813887894020 :=
  step p375k72 (by decide +kernel : part f375 128 72 8=90518572635535)

private theorem p375k88 : fixed f375 128 88=505864094257791 :=
  step p375k80 (by decide +kernel : part f375 128 80 8=60050206363771)

private theorem p375k96 : fixed f375 128 96=561265139095193 :=
  step p375k88 (by decide +kernel : part f375 128 88 8=55401044837402)

private theorem p375k104 : fixed f375 128 104=654301886702192 :=
  step p375k96 (by decide +kernel : part f375 128 96 8=93036747606999)

private theorem p375k109 : fixed f375 128 109=764849270270902 :=
  step p375k104 (by decide +kernel : part f375 128 104 5=110547383568710)

theorem n375 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 128 109=764849270270902 := f375_eq ▸ p375k109

private def f376 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (4220991) 80000), (Rat.mk' (100861) 1600), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f376_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f376 := by decide +kernel

private theorem p376k8 : fixed f376 64 8=351704362571 :=
  step (rfl : fixed f376 64 0=0) (by decide +kernel : part f376 64 0 8=351704362571)

private theorem p376k16 : fixed f376 64 16=3547092896288 :=
  step p376k8 (by decide +kernel : part f376 64 8 8=3195388533717)

private theorem p376k24 : fixed f376 64 24=9630101266369 :=
  step p376k16 (by decide +kernel : part f376 64 16 8=6083008370081)

private theorem p376k32 : fixed f376 64 32=16353380090356 :=
  step p376k24 (by decide +kernel : part f376 64 24 8=6723278823987)

private theorem p376k40 : fixed f376 64 40=24952542318456 :=
  step p376k32 (by decide +kernel : part f376 64 32 8=8599162228100)

private theorem p376k48 : fixed f376 64 48=31073744885794 :=
  step p376k40 (by decide +kernel : part f376 64 40 8=6121202567338)

private theorem p376k55 : fixed f376 64 55=44252490700816 :=
  step p376k48 (by decide +kernel : part f376 64 48 7=13178745815022)

theorem n376 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 55=44252490700816 := f376_eq ▸ p376k55

private def f377 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (2678741) 51200), (Rat.mk' (42229) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f377_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f377 := by decide +kernel

private theorem p377k8 : fixed f377 128 8=394092127433 :=
  step (rfl : fixed f377 128 0=0) (by decide +kernel : part f377 128 0 8=394092127433)

private theorem p377k16 : fixed f377 128 16=5550546058545 :=
  step p377k8 (by decide +kernel : part f377 128 8 8=5156453931112)

private theorem p377k24 : fixed f377 128 24=22892167577623 :=
  step p377k16 (by decide +kernel : part f377 128 16 8=17341621519078)

private theorem p377k32 : fixed f377 128 32=55489531321386 :=
  step p377k24 (by decide +kernel : part f377 128 24 8=32597363743763)

private theorem p377k40 : fixed f377 128 40=99844543517160 :=
  step p377k32 (by decide +kernel : part f377 128 32 8=44355012195774)

private theorem p377k48 : fixed f377 128 48=149785184155006 :=
  step p377k40 (by decide +kernel : part f377 128 40 8=49940640637846)

private theorem p377k56 : fixed f377 128 56=201018970899394 :=
  step p377k48 (by decide +kernel : part f377 128 48 8=51233786744388)

private theorem p377k64 : fixed f377 128 64=253203484499231 :=
  step p377k56 (by decide +kernel : part f377 128 56 8=52184513599837)

private theorem p377k72 : fixed f377 128 72=310722339245954 :=
  step p377k64 (by decide +kernel : part f377 128 64 8=57518854746723)

private theorem p377k80 : fixed f377 128 80=384295788160521 :=
  step p377k72 (by decide +kernel : part f377 128 72 8=73573448914567)

private theorem p377k88 : fixed f377 128 88=431749095968451 :=
  step p377k80 (by decide +kernel : part f377 128 80 8=47453307807930)

private theorem p377k96 : fixed f377 128 96=475053966771710 :=
  step p377k88 (by decide +kernel : part f377 128 88 8=43304870803259)

private theorem p377k104 : fixed f377 128 104=548989982973127 :=
  step p377k96 (by decide +kernel : part f377 128 96 8=73936016201417)

private theorem p377k110 : fixed f377 128 110=665924901679056 :=
  step p377k104 (by decide +kernel : part f377 128 104 6=116934918705929)

theorem n377 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 128 110=665924901679056 := f377_eq ▸ p377k110

private def f381 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f381_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,0⟩ : Slab).box) 0=f381 := by decide +kernel

private theorem p381k8 : fixed f381 128 8=395129671312 :=
  step (rfl : fixed f381 128 0=0) (by decide +kernel : part f381 128 0 8=395129671312)

private theorem p381k16 : fixed f381 128 16=5607202907338 :=
  step p381k8 (by decide +kernel : part f381 128 8 8=5212073236026)

private theorem p381k24 : fixed f381 128 24=23323283191835 :=
  step p381k16 (by decide +kernel : part f381 128 16 8=17716080284497)

private theorem p381k32 : fixed f381 128 32=56770808221206 :=
  step p381k24 (by decide +kernel : part f381 128 24 8=33447525029371)

private theorem p381k40 : fixed f381 128 40=101597291526345 :=
  step p381k32 (by decide +kernel : part f381 128 32 8=44826483305139)

private theorem p381k48 : fixed f381 128 48=149546166595364 :=
  step p381k40 (by decide +kernel : part f381 128 40 8=47948875069019)

private theorem p381k56 : fixed f381 128 56=193794059437853 :=
  step p381k48 (by decide +kernel : part f381 128 48 8=44247892842489)

private theorem p381k64 : fixed f381 128 64=231470428324585 :=
  step p381k56 (by decide +kernel : part f381 128 56 8=37676368886732)

private theorem p381k72 : fixed f381 128 72=263218755704365 :=
  step p381k64 (by decide +kernel : part f381 128 64 8=31748327379780)

private theorem p381k80 : fixed f381 128 80=291958020502128 :=
  step p381k72 (by decide +kernel : part f381 128 72 8=28739264797763)

private theorem p381k88 : fixed f381 128 88=322946830764715 :=
  step p381k80 (by decide +kernel : part f381 128 80 8=30988810262587)

private theorem p381k96 : fixed f381 128 96=368578630829051 :=
  step p381k88 (by decide +kernel : part f381 128 88 8=45631800064336)

private theorem p381k104 : fixed f381 128 104=461027357229215 :=
  step p381k96 (by decide +kernel : part f381 128 96 8=92448726400164)

private theorem p381k111 : fixed f381 128 111=640426275348350 :=
  step p381k104 (by decide +kernel : part f381 128 104 7=179398918119135)

theorem n381 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,0⟩ : Slab).box) 0) 128 111=640426275348350 := f381_eq ▸ p381k111

private def f383 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f383_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f383 := by decide +kernel

private theorem p383k8 : fixed f383 128 8=395164136123 :=
  step (rfl : fixed f383 128 0=0) (by decide +kernel : part f383 128 0 8=395164136123)

private theorem p383k16 : fixed f383 128 16=5615124670986 :=
  step p383k8 (by decide +kernel : part f383 128 8 8=5219960534863)

private theorem p383k24 : fixed f383 128 24=23483049083565 :=
  step p383k16 (by decide +kernel : part f383 128 16 8=17867924412579)

private theorem p383k32 : fixed f383 128 32=57922707808148 :=
  step p383k24 (by decide +kernel : part f383 128 24 8=34439658724583)

private theorem p383k40 : fixed f383 128 40=106244611659951 :=
  step p383k32 (by decide +kernel : part f383 128 32 8=48321903851803)

private theorem p383k48 : fixed f383 128 48=162519582168696 :=
  step p383k40 (by decide +kernel : part f383 128 40 8=56274970508745)

private theorem p383k56 : fixed f383 128 56=222222738160996 :=
  step p383k48 (by decide +kernel : part f383 128 48 8=59703155992300)

private theorem p383k64 : fixed f383 128 64=284847407336073 :=
  step p383k56 (by decide +kernel : part f383 128 56 8=62624669175077)

private theorem p383k72 : fixed f383 128 72=355295315258485 :=
  step p383k64 (by decide +kernel : part f383 128 64 8=70447907922412)

private theorem p383k80 : fixed f383 128 80=445813887894020 :=
  step p383k72 (by decide +kernel : part f383 128 72 8=90518572635535)

private theorem p383k88 : fixed f383 128 88=505864094257791 :=
  step p383k80 (by decide +kernel : part f383 128 80 8=60050206363771)

private theorem p383k96 : fixed f383 128 96=561265139095193 :=
  step p383k88 (by decide +kernel : part f383 128 88 8=55401044837402)

private theorem p383k104 : fixed f383 128 104=654301886702192 :=
  step p383k96 (by decide +kernel : part f383 128 96 8=93036747606999)

private theorem p383k109 : fixed f383 128 109=764849270270902 :=
  step p383k104 (by decide +kernel : part f383 128 104 5=110547383568710)

theorem n383 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 109=764849270270902 := f383_eq ▸ p383k109

private def f385 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f385_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f385 := by decide +kernel

private theorem p385k8 : fixed f385 128 8=395164136123 :=
  step (rfl : fixed f385 128 0=0) (by decide +kernel : part f385 128 0 8=395164136123)

private theorem p385k16 : fixed f385 128 16=5615124670986 :=
  step p385k8 (by decide +kernel : part f385 128 8 8=5219960534863)

private theorem p385k24 : fixed f385 128 24=23483049083565 :=
  step p385k16 (by decide +kernel : part f385 128 16 8=17867924412579)

private theorem p385k32 : fixed f385 128 32=57922707808148 :=
  step p385k24 (by decide +kernel : part f385 128 24 8=34439658724583)

private theorem p385k40 : fixed f385 128 40=106244611659951 :=
  step p385k32 (by decide +kernel : part f385 128 32 8=48321903851803)

private theorem p385k48 : fixed f385 128 48=162519582168696 :=
  step p385k40 (by decide +kernel : part f385 128 40 8=56274970508745)

private theorem p385k56 : fixed f385 128 56=222222738160996 :=
  step p385k48 (by decide +kernel : part f385 128 48 8=59703155992300)

private theorem p385k64 : fixed f385 128 64=284847407336073 :=
  step p385k56 (by decide +kernel : part f385 128 56 8=62624669175077)

private theorem p385k72 : fixed f385 128 72=355295315258485 :=
  step p385k64 (by decide +kernel : part f385 128 64 8=70447907922412)

private theorem p385k80 : fixed f385 128 80=445813887894020 :=
  step p385k72 (by decide +kernel : part f385 128 72 8=90518572635535)

private theorem p385k88 : fixed f385 128 88=505864094257791 :=
  step p385k80 (by decide +kernel : part f385 128 80 8=60050206363771)

private theorem p385k96 : fixed f385 128 96=561265139095193 :=
  step p385k88 (by decide +kernel : part f385 128 88 8=55401044837402)

private theorem p385k104 : fixed f385 128 104=654301886702192 :=
  step p385k96 (by decide +kernel : part f385 128 96 8=93036747606999)

private theorem p385k109 : fixed f385 128 109=764849270270902 :=
  step p385k104 (by decide +kernel : part f385 128 104 5=110547383568710)

theorem n385 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 109=764849270270902 := f385_eq ▸ p385k109

private def f386 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (15581189) 320000), (Rat.mk' (23409) 400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f386_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ : Slab).box) 0=f386 := by decide +kernel

private theorem p386k8 : fixed f386 128 8=395164136123 :=
  step (rfl : fixed f386 128 0=0) (by decide +kernel : part f386 128 0 8=395164136123)

private theorem p386k16 : fixed f386 128 16=5615124670986 :=
  step p386k8 (by decide +kernel : part f386 128 8 8=5219960534863)

private theorem p386k24 : fixed f386 128 24=23483049083565 :=
  step p386k16 (by decide +kernel : part f386 128 16 8=17867924412579)

private theorem p386k32 : fixed f386 128 32=57922707808148 :=
  step p386k24 (by decide +kernel : part f386 128 24 8=34439658724583)

private theorem p386k40 : fixed f386 128 40=106244611659951 :=
  step p386k32 (by decide +kernel : part f386 128 32 8=48321903851803)

private theorem p386k48 : fixed f386 128 48=162519582168696 :=
  step p386k40 (by decide +kernel : part f386 128 40 8=56274970508745)

private theorem p386k56 : fixed f386 128 56=222222738160996 :=
  step p386k48 (by decide +kernel : part f386 128 48 8=59703155992300)

private theorem p386k64 : fixed f386 128 64=284847407336073 :=
  step p386k56 (by decide +kernel : part f386 128 56 8=62624669175077)

private theorem p386k72 : fixed f386 128 72=355295315258485 :=
  step p386k64 (by decide +kernel : part f386 128 64 8=70447907922412)

private theorem p386k80 : fixed f386 128 80=445813887894020 :=
  step p386k72 (by decide +kernel : part f386 128 72 8=90518572635535)

private theorem p386k88 : fixed f386 128 88=505864094257791 :=
  step p386k80 (by decide +kernel : part f386 128 80 8=60050206363771)

private theorem p386k96 : fixed f386 128 96=561265139095193 :=
  step p386k88 (by decide +kernel : part f386 128 88 8=55401044837402)

private theorem p386k104 : fixed f386 128 104=654301886702192 :=
  step p386k96 (by decide +kernel : part f386 128 96 8=93036747606999)

private theorem p386k109 : fixed f386 128 109=764849270270902 :=
  step p386k104 (by decide +kernel : part f386 128 104 5=110547383568710)

theorem n386 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ : Slab).box) 0) 128 109=764849270270902 := f386_eq ▸ p386k109

private def f388 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (4220991) 80000), (Rat.mk' (100861) 1600), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f388_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f388 := by decide +kernel

private theorem p388k8 : fixed f388 64 8=351704362571 :=
  step (rfl : fixed f388 64 0=0) (by decide +kernel : part f388 64 0 8=351704362571)

private theorem p388k16 : fixed f388 64 16=3547092896288 :=
  step p388k8 (by decide +kernel : part f388 64 8 8=3195388533717)

private theorem p388k24 : fixed f388 64 24=9630101266369 :=
  step p388k16 (by decide +kernel : part f388 64 16 8=6083008370081)

private theorem p388k32 : fixed f388 64 32=16353380090356 :=
  step p388k24 (by decide +kernel : part f388 64 24 8=6723278823987)

private theorem p388k40 : fixed f388 64 40=24952542318456 :=
  step p388k32 (by decide +kernel : part f388 64 32 8=8599162228100)

private theorem p388k48 : fixed f388 64 48=31073744885794 :=
  step p388k40 (by decide +kernel : part f388 64 40 8=6121202567338)

private theorem p388k55 : fixed f388 64 55=44252490700816 :=
  step p388k48 (by decide +kernel : part f388 64 48 7=13178745815022)

theorem n388 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 55=44252490700816 := f388_eq ▸ p388k55

private def f389 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (4220991) 80000), (Rat.mk' (100861) 1600), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f389_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f389 := by decide +kernel

private theorem p389k8 : fixed f389 128 8=393941709749 :=
  step (rfl : fixed f389 128 0=0) (by decide +kernel : part f389 128 0 8=393941709749)

private theorem p389k16 : fixed f389 128 16=5541676128134 :=
  step p389k8 (by decide +kernel : part f389 128 8 8=5147734418385)

private theorem p389k24 : fixed f389 128 24=22811989984629 :=
  step p389k16 (by decide +kernel : part f389 128 16 8=17270313856495)

private theorem p389k32 : fixed f389 128 32=55163033562158 :=
  step p389k24 (by decide +kernel : part f389 128 24 8=32351043577529)

private theorem p389k40 : fixed f389 128 40=98993448886141 :=
  step p389k32 (by decide +kernel : part f389 128 32 8=43830415323983)

private theorem p389k48 : fixed f389 128 48=148105250936106 :=
  step p389k40 (by decide +kernel : part f389 128 40 8=49111802049965)

private theorem p389k56 : fixed f389 128 56=198236979674976 :=
  step p389k48 (by decide +kernel : part f389 128 48 8=50131728738870)

private theorem p389k64 : fixed f389 128 64=249059414451633 :=
  step p389k56 (by decide +kernel : part f389 128 56 8=50822434776657)

private theorem p389k72 : fixed f389 128 72=304861533250932 :=
  step p389k64 (by decide +kernel : part f389 128 64 8=55802118799299)

private theorem p389k80 : fixed f389 128 80=375859459782478 :=
  step p389k72 (by decide +kernel : part f389 128 72 8=70997926531546)

private theorem p389k88 : fixed f389 128 88=420307793757110 :=
  step p389k80 (by decide +kernel : part f389 128 80 8=44448333974632)

private theorem p389k96 : fixed f389 128 96=459789657072260 :=
  step p389k88 (by decide +kernel : part f389 128 88 8=39481863315150)

private theorem p389k104 : fixed f389 128 104=527326599060574 :=
  step p389k96 (by decide +kernel : part f389 128 96 8=67536941988314)

private theorem p389k109 : fixed f389 128 109=610352358312443 :=
  step p389k104 (by decide +kernel : part f389 128 104 5=83025759251869)

theorem n389 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 128 109=610352358312443 := f389_eq ▸ p389k109

private def f392 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (2678741) 51200), (Rat.mk' (39204) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f392_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f392 := by decide +kernel

private theorem p392k8 : fixed f392 64 8=352225871771 :=
  step (rfl : fixed f392 64 0=0) (by decide +kernel : part f392 64 0 8=352225871771)

private theorem p392k16 : fixed f392 64 16=3567400168982 :=
  step p392k8 (by decide +kernel : part f392 64 8 8=3215174297211)

private theorem p392k24 : fixed f392 64 24=9737013381852 :=
  step p392k16 (by decide +kernel : part f392 64 16 8=6169613212870)

private theorem p392k32 : fixed f392 64 32=16621375824490 :=
  step p392k24 (by decide +kernel : part f392 64 24 8=6884362442638)

private theorem p392k40 : fixed f392 64 40=25513663293066 :=
  step p392k32 (by decide +kernel : part f392 64 32 8=8892287468576)

private theorem p392k48 : fixed f392 64 48=32121780887453 :=
  step p392k40 (by decide +kernel : part f392 64 40 8=6608117594387)

private theorem p392k55 : fixed f392 64 55=46443177371970 :=
  step p392k48 (by decide +kernel : part f392 64 48 7=14321396484517)

theorem n392 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 55=46443177371970 := f392_eq ▸ p392k55

private def f393 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (2678741) 51200), (Rat.mk' (39204) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f393_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f393 := by decide +kernel

private theorem p393k8 : fixed f393 128 8=394092127433 :=
  step (rfl : fixed f393 128 0=0) (by decide +kernel : part f393 128 0 8=394092127433)

private theorem p393k16 : fixed f393 128 16=5550546058545 :=
  step p393k8 (by decide +kernel : part f393 128 8 8=5156453931112)

private theorem p393k24 : fixed f393 128 24=22892167577623 :=
  step p393k16 (by decide +kernel : part f393 128 16 8=17341621519078)

private theorem p393k32 : fixed f393 128 32=55489531321386 :=
  step p393k24 (by decide +kernel : part f393 128 24 8=32597363743763)

private theorem p393k40 : fixed f393 128 40=99844543517160 :=
  step p393k32 (by decide +kernel : part f393 128 32 8=44355012195774)

private theorem p393k48 : fixed f393 128 48=149785184155006 :=
  step p393k40 (by decide +kernel : part f393 128 40 8=49940640637846)

private theorem p393k56 : fixed f393 128 56=201018970899394 :=
  step p393k48 (by decide +kernel : part f393 128 48 8=51233786744388)

private theorem p393k64 : fixed f393 128 64=253203484499231 :=
  step p393k56 (by decide +kernel : part f393 128 56 8=52184513599837)

private theorem p393k72 : fixed f393 128 72=310722339245954 :=
  step p393k64 (by decide +kernel : part f393 128 64 8=57518854746723)

private theorem p393k80 : fixed f393 128 80=384295788160521 :=
  step p393k72 (by decide +kernel : part f393 128 72 8=73573448914567)

private theorem p393k88 : fixed f393 128 88=431749095968451 :=
  step p393k80 (by decide +kernel : part f393 128 80 8=47453307807930)

private theorem p393k96 : fixed f393 128 96=475053966771710 :=
  step p393k88 (by decide +kernel : part f393 128 88 8=43304870803259)

private theorem p393k104 : fixed f393 128 104=548989982973127 :=
  step p393k96 (by decide +kernel : part f393 128 96 8=73936016201417)

private theorem p393k110 : fixed f393 128 110=665924901679056 :=
  step p393k104 (by decide +kernel : part f393 128 104 6=116934918705929)

theorem n393 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 128 110=665924901679056 := f393_eq ▸ p393k110

private def f394 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (725679) 12800), (Rat.mk' (42229) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f394_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f394 := by decide +kernel

private theorem p394k8 : fixed f394 128 8=392784133333 :=
  step (rfl : fixed f394 128 0=0) (by decide +kernel : part f394 128 0 8=392784133333)

private theorem p394k16 : fixed f394 128 16=5472705601122 :=
  step p394k8 (by decide +kernel : part f394 128 8 8=5079921467789)

private theorem p394k24 : fixed f394 128 24=22192742910558 :=
  step p394k16 (by decide +kernel : part f394 128 16 8=16720037309436)

private theorem p394k32 : fixed f394 128 32=52673541916048 :=
  step p394k24 (by decide +kernel : part f394 128 24 8=30480799005490)

private theorem p394k40 : fixed f394 128 40=92619355073804 :=
  step p394k32 (by decide +kernel : part f394 128 32 8=39945813157756)

private theorem p394k48 : fixed f394 128 48=135769463857764 :=
  step p394k40 (by decide +kernel : part f394 128 40 8=43150108783960)

private theorem p394k56 : fixed f394 128 56=178239278847966 :=
  step p394k48 (by decide +kernel : part f394 128 48 8=42469814990202)

private theorem p394k64 : fixed f394 128 64=219940126035533 :=
  step p394k56 (by decide +kernel : part f394 128 56 8=41700847187567)

private theorem p394k72 : fixed f394 128 72=264720148782142 :=
  step p394k64 (by decide +kernel : part f394 128 64 8=44780022746609)

private theorem p394k80 : fixed f394 128 80=321408562373909 :=
  step p394k72 (by decide +kernel : part f394 128 72 8=56688413591767)

private theorem p394k88 : fixed f394 128 88=355843953708150 :=
  step p394k80 (by decide +kernel : part f394 128 80 8=34435391334241)

private theorem p394k96 : fixed f394 128 96=386053370161916 :=
  step p394k88 (by decide +kernel : part f394 128 88 8=30209416453766)

private theorem p394k104 : fixed f394 128 104=438655522268954 :=
  step p394k96 (by decide +kernel : part f394 128 96 8=52602152107038)

private theorem p394k112 : fixed f394 128 112=576734866678793 :=
  step p394k104 (by decide +kernel : part f394 128 104 8=138079344409839)

private theorem p394k113 : fixed f394 128 113=609955284004418 :=
  step p394k112 (by decide +kernel : part f394 128 112 1=33220417325625)

theorem n394 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 128 113=609955284004418 := f394_eq ▸ p394k113

private def f396 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (18186739) 320000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f396_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f396 := by decide +kernel

private theorem p396k8 : fixed f396 64 8=347567963888 :=
  step (rfl : fixed f396 64 0=0) (by decide +kernel : part f396 64 0 8=347567963888)

private theorem p396k16 : fixed f396 64 16=3388226792540 :=
  step p396k8 (by decide +kernel : part f396 64 8 8=3040658828652)

private theorem p396k24 : fixed f396 64 24=8823101749962 :=
  step p396k16 (by decide +kernel : part f396 64 16 8=5434874957422)

private theorem p396k32 : fixed f396 64 32=14418090151691 :=
  step p396k24 (by decide +kernel : part f396 64 24 8=5594988401729)

private theorem p396k40 : fixed f396 64 40=21291152824359 :=
  step p396k32 (by decide +kernel : part f396 64 32 8=6873062672668)

private theorem p396k48 : fixed f396 64 48=26001375059748 :=
  step p396k40 (by decide +kernel : part f396 64 40 8=4710222235389)

private theorem p396k55 : fixed f396 64 55=36507436042170 :=
  step p396k48 (by decide +kernel : part f396 64 48 7=10506060982422)

theorem n396 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 55=36507436042170 := f396_eq ▸ p396k55

private def f398 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (18186739) 320000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f398_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f398 := by decide +kernel

private theorem p398k8 : fixed f398 64 8=347567963888 :=
  step (rfl : fixed f398 64 0=0) (by decide +kernel : part f398 64 0 8=347567963888)

private theorem p398k16 : fixed f398 64 16=3388226792540 :=
  step p398k8 (by decide +kernel : part f398 64 8 8=3040658828652)

private theorem p398k24 : fixed f398 64 24=8823101749962 :=
  step p398k16 (by decide +kernel : part f398 64 16 8=5434874957422)

private theorem p398k32 : fixed f398 64 32=14418090151691 :=
  step p398k24 (by decide +kernel : part f398 64 24 8=5594988401729)

private theorem p398k40 : fixed f398 64 40=21291152824359 :=
  step p398k32 (by decide +kernel : part f398 64 32 8=6873062672668)

private theorem p398k48 : fixed f398 64 48=26001375059748 :=
  step p398k40 (by decide +kernel : part f398 64 40 8=4710222235389)

private theorem p398k55 : fixed f398 64 55=36507436042170 :=
  step p398k48 (by decide +kernel : part f398 64 48 7=10506060982422)

theorem n398 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 55=36507436042170 := f398_eq ▸ p398k55

private def f400 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (18186739) 320000), (Rat.mk' (57511) 800), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f400_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f400 := by decide +kernel

private theorem p400k8 : fixed f400 128 8=392726170937 :=
  step (rfl : fixed f400 128 0=0) (by decide +kernel : part f400 128 0 8=392726170937)

private theorem p400k16 : fixed f400 128 16=5469342516314 :=
  step p400k8 (by decide +kernel : part f400 128 8 8=5076616345377)

private theorem p400k24 : fixed f400 128 24=22163007167361 :=
  step p400k16 (by decide +kernel : part f400 128 16 8=16693664651047)

private theorem p400k32 : fixed f400 128 32=52554780980492 :=
  step p400k24 (by decide +kernel : part f400 128 24 8=30391773813131)

private theorem p400k40 : fixed f400 128 40=92316498999141 :=
  step p400k32 (by decide +kernel : part f400 128 32 8=39761718018649)

private theorem p400k48 : fixed f400 128 48=135183054778889 :=
  step p400k40 (by decide +kernel : part f400 128 40 8=42866555779748)

private theorem p400k56 : fixed f400 128 56=177283969963294 :=
  step p400k48 (by decide +kernel : part f400 128 48 8=42100915184405)

private theorem p400k64 : fixed f400 128 64=218533242230657 :=
  step p400k56 (by decide +kernel : part f400 128 56 8=41249272267363)

private theorem p400k72 : fixed f400 128 72=262737840150676 :=
  step p400k64 (by decide +kernel : part f400 128 64 8=44204597920019)

private theorem p400k80 : fixed f400 128 80=318428800697073 :=
  step p400k72 (by decide +kernel : part f400 128 72 8=55690960546397)

private theorem p400k88 : fixed f400 128 88=351355281881677 :=
  step p400k80 (by decide +kernel : part f400 128 80 8=32926481184604)

private theorem p400k96 : fixed f400 128 96=379495410027882 :=
  step p400k88 (by decide +kernel : part f400 128 88 8=28140128146205)

private theorem p400k104 : fixed f400 128 104=428530509704803 :=
  step p400k96 (by decide +kernel : part f400 128 96 8=49035099676921)

private theorem p400k110 : fixed f400 128 110=509709061061037 :=
  step p400k104 (by decide +kernel : part f400 128 104 6=81178551356234)

theorem n400 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 128 110=509709061061037 := f400_eq ▸ p400k110

private def f401 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (3126691) 51200), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f401_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f401 := by decide +kernel

private theorem p401k8 : fixed f401 64 8=343262582724 :=
  step (rfl : fixed f401 64 0=0) (by decide +kernel : part f401 64 0 8=343262582724)

private theorem p401k16 : fixed f401 64 16=3229643701340 :=
  step p401k8 (by decide +kernel : part f401 64 8 8=2886381118616)

private theorem p401k24 : fixed f401 64 24=8057678856430 :=
  step p401k16 (by decide +kernel : part f401 64 16 8=4828035155090)

private theorem p401k32 : fixed f401 64 32=12665658671659 :=
  step p401k24 (by decide +kernel : part f401 64 24 8=4607979815229)

private theorem p401k40 : fixed f401 64 40=18064017052657 :=
  step p401k32 (by decide +kernel : part f401 64 32 8=5398358380998)

private theorem p401k48 : fixed f401 64 48=21494931142274 :=
  step p401k40 (by decide +kernel : part f401 64 40 8=3430914089617)

private theorem p401k55 : fixed f401 64 55=29356027946919 :=
  step p401k48 (by decide +kernel : part f401 64 48 7=7861096804645)

theorem n401 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 64 55=29356027946919 := f401_eq ▸ p401k55

end Borcea.HighDrift.Light.Ninety299
