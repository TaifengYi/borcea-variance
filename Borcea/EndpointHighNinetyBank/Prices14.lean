import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f435 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1309099) 20000), (Rat.mk' (439591) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f435_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f435 := by decide +kernel

private theorem p435k8 : fixed f435 128 8=390211293246 :=
  step (rfl : fixed f435 128 0=0) (by decide +kernel : part f435 128 0 8=390211293246)

private theorem p435k16 : fixed f435 128 16=5322307118948 :=
  step p435k8 (by decide +kernel : part f435 128 8 8=4932095825702)

private theorem p435k24 : fixed f435 128 24=20879439731700 :=
  step p435k16 (by decide +kernel : part f435 128 16 8=15557132612752)

private theorem p435k32 : fixed f435 128 32=47575336370709 :=
  step p435k24 (by decide +kernel : part f435 128 24 8=26695896639009)

private theorem p435k40 : fixed f435 128 40=80062024331500 :=
  step p435k32 (by decide +kernel : part f435 128 32 8=32486687960791)

private theorem p435k48 : fixed f435 128 48=112402606076028 :=
  step p435k40 (by decide +kernel : part f435 128 40 8=32340581744528)

private theorem p435k56 : fixed f435 128 56=141744418079858 :=
  step p435k48 (by decide +kernel : part f435 128 48 8=29341812003830)

private theorem p435k64 : fixed f435 128 64=168566658185767 :=
  step p435k56 (by decide +kernel : part f435 128 56 8=26822240105909)

private theorem p435k72 : fixed f435 128 72=195966913061460 :=
  step p435k64 (by decide +kernel : part f435 128 64 8=27400254875693)

private theorem p435k80 : fixed f435 128 80=230216624861082 :=
  step p435k72 (by decide +kernel : part f435 128 72 8=34249711799622)

private theorem p435k88 : fixed f435 128 88=249805763627015 :=
  step p435k80 (by decide +kernel : part f435 128 80 8=19589138765933)

private theorem p435k96 : fixed f435 128 96=266547724799815 :=
  step p435k88 (by decide +kernel : part f435 128 88 8=16741961172800)

private theorem p435k104 : fixed f435 128 104=296857043691548 :=
  step p435k96 (by decide +kernel : part f435 128 96 8=30309318891733)

private theorem p435k112 : fixed f435 128 112=384576001684047 :=
  step p435k104 (by decide +kernel : part f435 128 104 8=87718957992499)

private theorem p435k113 : fixed f435 128 113=407063703845547 :=
  step p435k112 (by decide +kernel : part f435 128 112 1=22487702161500)

theorem n435 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 128 113=407063703845547 := f435_eq ▸ p435k113

private def f437 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f437_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f437 := by decide +kernel

private theorem p437k8 : fixed f437 64 8=340571557253 :=
  step (rfl : fixed f437 64 0=0) (by decide +kernel : part f437 64 0 8=340571557253)

private theorem p437k16 : fixed f437 64 16=3133182724380 :=
  step p437k8 (by decide +kernel : part f437 64 8 8=2792611167127)

private theorem p437k24 : fixed f437 64 24=7613880262283 :=
  step p437k16 (by decide +kernel : part f437 64 16 8=4480697537903)

private theorem p437k32 : fixed f437 64 32=11699721079506 :=
  step p437k24 (by decide +kernel : part f437 64 24 8=4085840817223)

private theorem p437k40 : fixed f437 64 40=16435061612334 :=
  step p437k32 (by decide +kernel : part f437 64 32 8=4735340532828)

private theorem p437k48 : fixed f437 64 48=19796972918557 :=
  step p437k40 (by decide +kernel : part f437 64 40 8=3361911306223)

private theorem p437k56 : fixed f437 64 56=31116251232436 :=
  step p437k48 (by decide +kernel : part f437 64 48 8=11319278313879)

theorem n437 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 56=31116251232436 := f437_eq ▸ p437k56

private def f440 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (349) 4), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f440_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f440 := by decide +kernel

private theorem p440k8 : fixed f440 64 8=340571557253 :=
  step (rfl : fixed f440 64 0=0) (by decide +kernel : part f440 64 0 8=340571557253)

private theorem p440k16 : fixed f440 64 16=3133182724380 :=
  step p440k8 (by decide +kernel : part f440 64 8 8=2792611167127)

private theorem p440k24 : fixed f440 64 24=7613880262283 :=
  step p440k16 (by decide +kernel : part f440 64 16 8=4480697537903)

private theorem p440k32 : fixed f440 64 32=11699721079506 :=
  step p440k24 (by decide +kernel : part f440 64 24 8=4085840817223)

private theorem p440k40 : fixed f440 64 40=16435061612334 :=
  step p440k32 (by decide +kernel : part f440 64 32 8=4735340532828)

private theorem p440k48 : fixed f440 64 48=19796972918557 :=
  step p440k40 (by decide +kernel : part f440 64 40 8=3361911306223)

private theorem p440k56 : fixed f440 64 56=31116251232436 :=
  step p440k48 (by decide +kernel : part f440 64 48 8=11319278313879)

theorem n440 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 56=31116251232436 := f440_eq ▸ p440k56

private def f441 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (349) 4), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f441_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f441 := by decide +kernel

private theorem p441k8 : fixed f441 128 8=390682475236 :=
  step (rfl : fixed f441 128 0=0) (by decide +kernel : part f441 128 0 8=390682475236)

private theorem p441k16 : fixed f441 128 16=5349255987632 :=
  step p441k8 (by decide +kernel : part f441 128 8 8=4958573512396)

private theorem p441k24 : fixed f441 128 24=21110701293173 :=
  step p441k16 (by decide +kernel : part f441 128 16 8=15761445305541)

private theorem p441k32 : fixed f441 128 32=48456038091542 :=
  step p441k24 (by decide +kernel : part f441 128 24 8=27345336798369)

private theorem p441k40 : fixed f441 128 40=82188285965406 :=
  step p441k32 (by decide +kernel : part f441 128 32 8=33732247873864)

private theorem p441k48 : fixed f441 128 48=116283552508467 :=
  step p441k40 (by decide +kernel : part f441 128 40 8=34095266543061)

private theorem p441k56 : fixed f441 128 56=147702857835910 :=
  step p441k48 (by decide +kernel : part f441 128 48 8=31419305327443)

private theorem p441k64 : fixed f441 128 64=176839866219525 :=
  step p441k56 (by decide +kernel : part f441 128 56 8=29137008383615)

private theorem p441k72 : fixed f441 128 72=206942996350604 :=
  step p441k64 (by decide +kernel : part f441 128 64 8=30103130131079)

private theorem p441k80 : fixed f441 128 80=245008399807979 :=
  step p441k72 (by decide +kernel : part f441 128 72 8=38065403457375)

private theorem p441k88 : fixed f441 128 88=268520262791453 :=
  step p441k80 (by decide +kernel : part f441 128 80 8=23511862983474)

private theorem p441k96 : fixed f441 128 96=289862180334440 :=
  step p441k88 (by decide +kernel : part f441 128 88 8=21341917542987)

private theorem p441k104 : fixed f441 128 104=328246273175923 :=
  step p441k96 (by decide +kernel : part f441 128 96 8=38384092841483)

private theorem p441k112 : fixed f441 128 112=436487509306532 :=
  step p441k104 (by decide +kernel : part f441 128 104 8=108241236130609)

theorem n441 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 128 112=436487509306532 := f441_eq ▸ p441k112

private def f442 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (23899171) 320000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f442_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f442 := by decide +kernel

private theorem p442k8 : fixed f442 64 8=330058931423 :=
  step (rfl : fixed f442 64 0=0) (by decide +kernel : part f442 64 0 8=330058931423)

private theorem p442k16 : fixed f442 64 16=2782390026164 :=
  step p442k8 (by decide +kernel : part f442 64 8 8=2452331094741)

private theorem p442k24 : fixed f442 64 24=6115071313399 :=
  step p442k16 (by decide +kernel : part f442 64 16 8=3332681287235)

private theorem p442k32 : fixed f442 64 32=8623623305633 :=
  step p442k24 (by decide +kernel : part f442 64 24 8=2508551992234)

private theorem p442k40 : fixed f442 64 40=11201804474806 :=
  step p442k32 (by decide +kernel : part f442 64 32 8=2578181169173)

private theorem p442k48 : fixed f442 64 48=12753175247880 :=
  step p442k40 (by decide +kernel : part f442 64 40 8=1551370773074)

private theorem p442k56 : fixed f442 64 56=18548319759716 :=
  step p442k48 (by decide +kernel : part f442 64 48 8=5795144511836)

private theorem p442k57 : fixed f442 64 57=21230638696076 :=
  step p442k56 (by decide +kernel : part f442 64 56 1=2682318936360)

theorem n442 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 64 57=21230638696076 := f442_eq ▸ p442k57

private def f446 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (3346109) 80000), (Rat.mk' (1185144301) 15625000), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f446_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ : Slab).box) 0=f446 := by decide +kernel

private theorem p446k8 : fixed f446 64 8=350064329746 :=
  step (rfl : fixed f446 64 0=0) (by decide +kernel : part f446 64 0 8=350064329746)

private theorem p446k16 : fixed f446 64 16=3415446090761 :=
  step p446k8 (by decide +kernel : part f446 64 8 8=3065381761015)

private theorem p446k24 : fixed f446 64 24=8446039593364 :=
  step p446k16 (by decide +kernel : part f446 64 16 8=5030593502603)

private theorem p446k32 : fixed f446 64 32=12130672725778 :=
  step p446k24 (by decide +kernel : part f446 64 24 8=3684633132414)

private theorem p446k40 : fixed f446 64 40=14098998927035 :=
  step p446k32 (by decide +kernel : part f446 64 32 8=1968326201257)

private theorem p446k48 : fixed f446 64 48=15518294002752 :=
  step p446k40 (by decide +kernel : part f446 64 40 8=1419295075717)

private theorem p446k56 : fixed f446 64 56=20088212942798 :=
  step p446k48 (by decide +kernel : part f446 64 48 8=4569918940046)

theorem n446 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ : Slab).box) 0) 64 56=20088212942798 := f446_eq ▸ p446k56

private def f451 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (3346109) 80000), (Rat.mk' (57292334533) 1000000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f451_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),(97657/100000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f451 := by decide +kernel

private theorem p451k8 : fixed f451 128 8=393603607431 :=
  step (rfl : fixed f451 128 0=0) (by decide +kernel : part f451 128 0 8=393603607431)

private theorem p451k16 : fixed f451 128 16=5518799294241 :=
  step p451k8 (by decide +kernel : part f451 128 8 8=5125195686810)

private theorem p451k24 : fixed f451 128 24=22563861238677 :=
  step p451k16 (by decide +kernel : part f451 128 16 8=17045061944436)

private theorem p451k32 : fixed f451 128 32=53923703172437 :=
  step p451k24 (by decide +kernel : part f451 128 24 8=31359841933760)

private theorem p451k40 : fixed f451 128 40=95026972662053 :=
  step p451k32 (by decide +kernel : part f451 128 32 8=41103269489616)

private theorem p451k48 : fixed f451 128 48=138564428995945 :=
  step p451k40 (by decide +kernel : part f451 128 40 8=43537456333892)

private theorem p451k56 : fixed f451 128 56=179201257472312 :=
  step p451k48 (by decide +kernel : part f451 128 48 8=40636828476367)

private theorem p451k64 : fixed f451 128 64=215185795285692 :=
  step p451k56 (by decide +kernel : part f451 128 56 8=35984537813380)

private theorem p451k72 : fixed f451 128 72=247661296937690 :=
  step p451k64 (by decide +kernel : part f451 128 64 8=32475501651998)

private theorem p451k80 : fixed f451 128 80=279838409393984 :=
  step p451k72 (by decide +kernel : part f451 128 72 8=32177112456294)

private theorem p451k88 : fixed f451 128 88=317753076307347 :=
  step p451k80 (by decide +kernel : part f451 128 80 8=37914666913363)

private theorem p451k96 : fixed f451 128 96=375730948622660 :=
  step p451k88 (by decide +kernel : part f451 128 88 8=57977872315313)

private theorem p451k104 : fixed f451 128 104=502394472441103 :=
  step p451k96 (by decide +kernel : part f451 128 96 8=126663523818443)

private theorem p451k107 : fixed f451 128 107=593652437665072 :=
  step p451k104 (by decide +kernel : part f451 128 104 3=91257965223969)

theorem n451 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),(97657/100000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 128 107=593652437665072 := f451_eq ▸ p451k107

private def f454 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f454_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f454 := by decide +kernel

private theorem p454k8 : fixed f454 128 8=393473796903 :=
  step (rfl : fixed f454 128 0=0) (by decide +kernel : part f454 128 0 8=393473796903)

private theorem p454k16 : fixed f454 128 16=5511042858420 :=
  step p454k8 (by decide +kernel : part f454 128 8 8=5117569061517)

private theorem p454k24 : fixed f454 128 24=22493925470402 :=
  step p454k16 (by decide +kernel : part f454 128 16 8=16982882611982)

private theorem p454k32 : fixed f454 128 32=53641973651793 :=
  step p454k24 (by decide +kernel : part f454 128 24 8=31148048181391)

private theorem p454k40 : fixed f454 128 40=94308269636696 :=
  step p454k32 (by decide +kernel : part f454 128 32 8=40666295984903)

private theorem p454k48 : fixed f454 128 48=137190414414317 :=
  step p454k40 (by decide +kernel : part f454 128 40 8=42882144777621)

private theorem p454k56 : fixed f454 128 56=177026510412772 :=
  step p454k48 (by decide +kernel : part f454 128 48 8=39836095998455)

private theorem p454k64 : fixed f454 128 64=212138797103514 :=
  step p454k56 (by decide +kernel : part f454 128 56 8=35112286690742)

private theorem p454k72 : fixed f454 128 72=243697348080080 :=
  step p454k64 (by decide +kernel : part f454 128 64 8=31558550976566)

private theorem p454k80 : fixed f454 128 80=274870328481151 :=
  step p454k72 (by decide +kernel : part f454 128 72 8=31172980401071)

private theorem p454k88 : fixed f454 128 88=311549341619122 :=
  step p454k80 (by decide +kernel : part f454 128 80 8=36679013137971)

private theorem p454k96 : fixed f454 128 96=367687657643089 :=
  step p454k88 (by decide +kernel : part f454 128 88 8=56138316023967)

private theorem p454k104 : fixed f454 128 104=490823530330019 :=
  step p454k96 (by decide +kernel : part f454 128 96 8=123135872686930)

private theorem p454k109 : fixed f454 128 109=657881977849235 :=
  step p454k104 (by decide +kernel : part f454 128 104 5=167058447519216)

theorem n454 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 128 109=657881977849235 := f454_eq ▸ p454k109

private def f456 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f456_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f456 := by decide +kernel

private theorem p456k8 : fixed f456 64 8=349903093014 :=
  step (rfl : fixed f456 64 0=0) (by decide +kernel : part f456 64 0 8=349903093014)

private theorem p456k16 : fixed f456 64 16=3451740028439 :=
  step p456k8 (by decide +kernel : part f456 64 8 8=3101836935425)

private theorem p456k24 : fixed f456 64 24=8926038981136 :=
  step p456k16 (by decide +kernel : part f456 64 16 8=5474298952697)

private theorem p456k32 : fixed f456 64 32=13924270769421 :=
  step p456k24 (by decide +kernel : part f456 64 24 8=4998231788285)

private theorem p456k40 : fixed f456 64 40=18186675829362 :=
  step p456k32 (by decide +kernel : part f456 64 32 8=4262405059941)

private theorem p456k48 : fixed f456 64 48=24616153453223 :=
  step p456k40 (by decide +kernel : part f456 64 40 8=6429477623861)

private theorem p456k54 : fixed f456 64 54=42379269882018 :=
  step p456k48 (by decide +kernel : part f456 64 48 6=17763116428795)

theorem n456 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 64 54=42379269882018 := f456_eq ▸ p456k54

private def f458 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f458_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f458 := by decide +kernel

private theorem p458k8 : fixed f458 64 8=349903093014 :=
  step (rfl : fixed f458 64 0=0) (by decide +kernel : part f458 64 0 8=349903093014)

private theorem p458k16 : fixed f458 64 16=3451740028439 :=
  step p458k8 (by decide +kernel : part f458 64 8 8=3101836935425)

private theorem p458k24 : fixed f458 64 24=8926038981136 :=
  step p458k16 (by decide +kernel : part f458 64 16 8=5474298952697)

private theorem p458k32 : fixed f458 64 32=13924270769421 :=
  step p458k24 (by decide +kernel : part f458 64 24 8=4998231788285)

private theorem p458k40 : fixed f458 64 40=18186675829362 :=
  step p458k32 (by decide +kernel : part f458 64 32 8=4262405059941)

private theorem p458k48 : fixed f458 64 48=24616153453223 :=
  step p458k40 (by decide +kernel : part f458 64 40 8=6429477623861)

private theorem p458k54 : fixed f458 64 54=42379269882018 :=
  step p458k48 (by decide +kernel : part f458 64 48 6=17763116428795)

theorem n458 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 64 54=42379269882018 := f458_eq ▸ p458k54

private def f460 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f460_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f460 := by decide +kernel

private theorem p460k8 : fixed f460 64 8=349903093014 :=
  step (rfl : fixed f460 64 0=0) (by decide +kernel : part f460 64 0 8=349903093014)

private theorem p460k16 : fixed f460 64 16=3451740028439 :=
  step p460k8 (by decide +kernel : part f460 64 8 8=3101836935425)

private theorem p460k24 : fixed f460 64 24=8926038981136 :=
  step p460k16 (by decide +kernel : part f460 64 16 8=5474298952697)

private theorem p460k32 : fixed f460 64 32=13924270769421 :=
  step p460k24 (by decide +kernel : part f460 64 24 8=4998231788285)

private theorem p460k40 : fixed f460 64 40=18186675829362 :=
  step p460k32 (by decide +kernel : part f460 64 32 8=4262405059941)

private theorem p460k48 : fixed f460 64 48=24616153453223 :=
  step p460k40 (by decide +kernel : part f460 64 40 8=6429477623861)

private theorem p460k54 : fixed f460 64 54=42379269882018 :=
  step p460k48 (by decide +kernel : part f460 64 48 6=17763116428795)

theorem n460 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 64 54=42379269882018 := f460_eq ▸ p460k54

private def f462 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f462_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f462 := by decide +kernel

private theorem p462k8 : fixed f462 64 8=349903093014 :=
  step (rfl : fixed f462 64 0=0) (by decide +kernel : part f462 64 0 8=349903093014)

private theorem p462k16 : fixed f462 64 16=3451740028439 :=
  step p462k8 (by decide +kernel : part f462 64 8 8=3101836935425)

private theorem p462k24 : fixed f462 64 24=8926038981136 :=
  step p462k16 (by decide +kernel : part f462 64 16 8=5474298952697)

private theorem p462k32 : fixed f462 64 32=13924270769421 :=
  step p462k24 (by decide +kernel : part f462 64 24 8=4998231788285)

private theorem p462k40 : fixed f462 64 40=18186675829362 :=
  step p462k32 (by decide +kernel : part f462 64 32 8=4262405059941)

private theorem p462k48 : fixed f462 64 48=24616153453223 :=
  step p462k40 (by decide +kernel : part f462 64 40 8=6429477623861)

private theorem p462k54 : fixed f462 64 54=42379269882018 :=
  step p462k48 (by decide +kernel : part f462 64 48 6=17763116428795)

theorem n462 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 64 54=42379269882018 := f462_eq ▸ p462k54

private def f463 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f463_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0=f463 := by decide +kernel

private theorem p463k8 : fixed f463 128 8=393473796903 :=
  step (rfl : fixed f463 128 0=0) (by decide +kernel : part f463 128 0 8=393473796903)

private theorem p463k16 : fixed f463 128 16=5511042858420 :=
  step p463k8 (by decide +kernel : part f463 128 8 8=5117569061517)

private theorem p463k24 : fixed f463 128 24=22493925470402 :=
  step p463k16 (by decide +kernel : part f463 128 16 8=16982882611982)

private theorem p463k32 : fixed f463 128 32=53641973651793 :=
  step p463k24 (by decide +kernel : part f463 128 24 8=31148048181391)

private theorem p463k40 : fixed f463 128 40=94308269636696 :=
  step p463k32 (by decide +kernel : part f463 128 32 8=40666295984903)

private theorem p463k48 : fixed f463 128 48=137190414414317 :=
  step p463k40 (by decide +kernel : part f463 128 40 8=42882144777621)

private theorem p463k56 : fixed f463 128 56=177026510412772 :=
  step p463k48 (by decide +kernel : part f463 128 48 8=39836095998455)

private theorem p463k64 : fixed f463 128 64=212138797103514 :=
  step p463k56 (by decide +kernel : part f463 128 56 8=35112286690742)

private theorem p463k72 : fixed f463 128 72=243697348080080 :=
  step p463k64 (by decide +kernel : part f463 128 64 8=31558550976566)

private theorem p463k80 : fixed f463 128 80=274870328481151 :=
  step p463k72 (by decide +kernel : part f463 128 72 8=31172980401071)

private theorem p463k88 : fixed f463 128 88=311549341619122 :=
  step p463k80 (by decide +kernel : part f463 128 80 8=36679013137971)

private theorem p463k96 : fixed f463 128 96=367687657643089 :=
  step p463k88 (by decide +kernel : part f463 128 88 8=56138316023967)

private theorem p463k104 : fixed f463 128 104=490823530330019 :=
  step p463k96 (by decide +kernel : part f463 128 96 8=123135872686930)

private theorem p463k109 : fixed f463 128 109=657881977849235 :=
  step p463k104 (by decide +kernel : part f463 128 104 5=167058447519216)

theorem n463 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0) 128 109=657881977849235 := f463_eq ▸ p463k109

private def f465 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f465_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f465 := by decide +kernel

private theorem p465k8 : fixed f465 64 8=346753190690 :=
  step (rfl : fixed f465 64 0=0) (by decide +kernel : part f465 64 0 8=346753190690)

private theorem p465k16 : fixed f465 64 16=3327389498835 :=
  step p465k8 (by decide +kernel : part f465 64 8 8=2980636308145)

private theorem p465k24 : fixed f465 64 24=8282815316325 :=
  step p465k16 (by decide +kernel : part f465 64 16 8=4955425817490)

private theorem p465k32 : fixed f465 64 32=12404744669458 :=
  step p465k24 (by decide +kernel : part f465 64 24 8=4121929353133)

private theorem p465k40 : fixed f465 64 40=15488957793367 :=
  step p465k32 (by decide +kernel : part f465 64 32 8=3084213123909)

private theorem p465k48 : fixed f465 64 48=19397063100982 :=
  step p465k40 (by decide +kernel : part f465 64 40 8=3908105307615)

private theorem p465k54 : fixed f465 64 54=28801372454796 :=
  step p465k48 (by decide +kernel : part f465 64 48 6=9404309353814)

theorem n465 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=28801372454796 := f465_eq ▸ p465k54

private def f467 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f467_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f467 := by decide +kernel

private theorem p467k8 : fixed f467 32 8=221275713260 :=
  step (rfl : fixed f467 32 0=0) (by decide +kernel : part f467 32 0 8=221275713260)

private theorem p467k16 : fixed f467 32 16=857878966478 :=
  step p467k8 (by decide +kernel : part f467 32 8 8=636603253218)

private theorem p467k24 : fixed f467 32 24=1388735270862 :=
  step p467k16 (by decide +kernel : part f467 32 16 8=530856304384)

private theorem p467k27 : fixed f467 32 27=2134231029075 :=
  step p467k24 (by decide +kernel : part f467 32 24 3=745495758213)

theorem n467 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 32 27=2134231029075 := f467_eq ▸ p467k27

private def f469 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f469_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f469 := by decide +kernel

private theorem p469k8 : fixed f469 32 8=221275713260 :=
  step (rfl : fixed f469 32 0=0) (by decide +kernel : part f469 32 0 8=221275713260)

private theorem p469k16 : fixed f469 32 16=857878966478 :=
  step p469k8 (by decide +kernel : part f469 32 8 8=636603253218)

private theorem p469k24 : fixed f469 32 24=1388735270862 :=
  step p469k16 (by decide +kernel : part f469 32 16 8=530856304384)

private theorem p469k27 : fixed f469 32 27=2134231029075 :=
  step p469k24 (by decide +kernel : part f469 32 24 3=745495758213)

theorem n469 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 32 27=2134231029075 := f469_eq ▸ p469k27

end Borcea.HighDrift.Light.Ninety299
