import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.R500

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4084 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (133057931407661) 320000000000), (Rat.mk' (69169) 100), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4084_eq : frame ((⟨⟨⟨(119813/100000),(263/200)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4084 := by decide +kernel

private theorem p4084k8 : fixed f4084 64 8=76832884114 :=
  step (rfl : fixed f4084 64 0=0) (by decide +kernel : part f4084 64 0 8=76832884114)

private theorem p4084k16 : fixed f4084 64 16=92399409967 :=
  step p4084k8 (by decide +kernel : part f4084 64 8 8=15566525853)

private theorem p4084k24 : fixed f4084 64 24=92404284696 :=
  step p4084k16 (by decide +kernel : part f4084 64 16 8=4874729)

private theorem p4084k32 : fixed f4084 64 32=92405718296 :=
  step p4084k24 (by decide +kernel : part f4084 64 24 8=1433600)

private theorem p4084k40 : fixed f4084 64 40=92408987703 :=
  step p4084k32 (by decide +kernel : part f4084 64 32 8=3269407)

private theorem p4084k48 : fixed f4084 64 48=92417232951 :=
  step p4084k40 (by decide +kernel : part f4084 64 40 8=8245248)

private theorem p4084k56 : fixed f4084 64 56=92530375736 :=
  step p4084k48 (by decide +kernel : part f4084 64 48 8=113142785)

private theorem p4084k62 : fixed f4084 64 62=2575743096272 :=
  step p4084k56 (by decide +kernel : part f4084 64 56 6=2483212720536)

theorem n4084 : priced ⟨⟨⟨(119813/100000),(263/200)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(2901/10000),0,1⟩ :=
  of_cached_fixed f4084_eq p4084k62 (by decide +kernel)

private def f4085 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (927799) 2048), (Rat.mk' (69169) 80), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4085_eq : frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4085 := by decide +kernel

private theorem p4085k8 : fixed f4085 64 8=68094080589 :=
  step (rfl : fixed f4085 64 0=0) (by decide +kernel : part f4085 64 0 8=68094080589)

private theorem p4085k16 : fixed f4085 64 16=78683287104 :=
  step p4085k8 (by decide +kernel : part f4085 64 8 8=10589206515)

private theorem p4085k24 : fixed f4085 64 24=78685066639 :=
  step p4085k16 (by decide +kernel : part f4085 64 16 8=1779535)

private theorem p4085k32 : fixed f4085 64 32=78686500239 :=
  step p4085k24 (by decide +kernel : part f4085 64 24 8=1433600)

private theorem p4085k40 : fixed f4085 64 40=78689769646 :=
  step p4085k32 (by decide +kernel : part f4085 64 32 8=3269407)

private theorem p4085k48 : fixed f4085 64 48=78698014894 :=
  step p4085k40 (by decide +kernel : part f4085 64 40 8=8245248)

private theorem p4085k56 : fixed f4085 64 56=78733943065 :=
  step p4085k48 (by decide +kernel : part f4085 64 48 8=35928171)

private theorem p4085k62 : fixed f4085 64 62=1652969547250 :=
  step p4085k56 (by decide +kernel : part f4085 64 56 6=1574235604185)

theorem n4085 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(1309/5000),0,1⟩ :=
  of_cached_fixed f4085_eq p4085k62 (by decide +kernel)

private def f4088 : Frame := ⟨(Rat.mk' (173) 160), (Rat.mk' (34361379) 320000), (Rat.mk' (448935) 1024), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4088_eq : frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4088 := by decide +kernel

private theorem p4088k8 : fixed f4088 16 8=4896353980 :=
  step (rfl : fixed f4088 16 0=0) (by decide +kernel : part f4088 16 0 8=4896353980)

private theorem p4088k15 : fixed f4088 16 15=4896796580 :=
  step p4088k8 (by decide +kernel : part f4088 16 8 7=442600)

theorem n4088 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(1059/10000),0,1⟩ :=
  of_cached_fixed f4088_eq p4088k15 (by decide +kernel)

private def f4089 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (8948771) 51200), (Rat.mk' (207507) 320), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4089_eq : frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4089 := by decide +kernel

private theorem p4089k8 : fixed f4089 64 8=146014958498 :=
  step (rfl : fixed f4089 64 0=0) (by decide +kernel : part f4089 64 0 8=146014958498)

private theorem p4089k16 : fixed f4089 64 16=263143368877 :=
  step p4089k8 (by decide +kernel : part f4089 64 8 8=117128410379)

private theorem p4089k24 : fixed f4089 64 24=264657464045 :=
  step p4089k16 (by decide +kernel : part f4089 64 16 8=1514095168)

private theorem p4089k32 : fixed f4089 64 32=264659559988 :=
  step p4089k24 (by decide +kernel : part f4089 64 24 8=2095943)

private theorem p4089k40 : fixed f4089 64 40=264662829395 :=
  step p4089k32 (by decide +kernel : part f4089 64 32 8=3269407)

private theorem p4089k48 : fixed f4089 64 48=264672282434 :=
  step p4089k40 (by decide +kernel : part f4089 64 40 8=9453039)

private theorem p4089k56 : fixed f4089 64 56=647715298524 :=
  step p4089k48 (by decide +kernel : part f4089 64 48 8=383043016090)

private theorem p4089k58 : fixed f4089 64 58=2651062042494 :=
  step p4089k56 (by decide +kernel : part f4089 64 56 2=2003346743970)

theorem n4089 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1351/10000),0,1⟩ :=
  of_cached_fixed f4089_eq p4089k58 (by decide +kernel)

private def f4091 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (103084137) 640000), (Rat.mk' (484183) 640), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4091_eq : frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4091 := by decide +kernel

private theorem p4091k8 : fixed f4091 64 8=157362192429 :=
  step (rfl : fixed f4091 64 0=0) (by decide +kernel : part f4091 64 0 8=157362192429)

private theorem p4091k16 : fixed f4091 64 16=307234891540 :=
  step p4091k8 (by decide +kernel : part f4091 64 8 8=149872699111)

private theorem p4091k24 : fixed f4091 64 24=310194993012 :=
  step p4091k16 (by decide +kernel : part f4091 64 16 8=2960101472)

private theorem p4091k32 : fixed f4091 64 32=310199122220 :=
  step p4091k24 (by decide +kernel : part f4091 64 24 8=4129208)

private theorem p4091k40 : fixed f4091 64 40=310202391627 :=
  step p4091k32 (by decide +kernel : part f4091 64 32 8=3269407)

private theorem p4091k48 : fixed f4091 64 48=310211844666 :=
  step p4091k40 (by decide +kernel : part f4091 64 40 8=9453039)

private theorem p4091k56 : fixed f4091 64 56=936403827064 :=
  step p4091k48 (by decide +kernel : part f4091 64 48 8=626191982398)

private theorem p4091k58 : fixed f4091 64 58=3984623736739 :=
  step p4091k56 (by decide +kernel : part f4091 64 56 2=3048219909675)

theorem n4091 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1589/10000),0,1⟩ :=
  of_cached_fixed f4091_eq p4091k58 (by decide +kernel)

private def f4093 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (240529653) 1280000), (Rat.mk' (207507) 256), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4093_eq : frame ((⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4093 := by decide +kernel

private theorem p4093k8 : fixed f4093 64 8=136078996582 :=
  step (rfl : fixed f4093 64 0=0) (by decide +kernel : part f4093 64 0 8=136078996582)

private theorem p4093k16 : fixed f4093 64 16=229257428122 :=
  step p4093k8 (by decide +kernel : part f4093 64 8 8=93178431540)

private theorem p4093k24 : fixed f4093 64 24=230059973210 :=
  step p4093k16 (by decide +kernel : part f4093 64 16 8=802545088)

private theorem p4093k32 : fixed f4093 64 32=230061524508 :=
  step p4093k24 (by decide +kernel : part f4093 64 24 8=1551298)

private theorem p4093k40 : fixed f4093 64 40=230064793915 :=
  step p4093k32 (by decide +kernel : part f4093 64 32 8=3269407)

private theorem p4093k48 : fixed f4093 64 48=230074246954 :=
  step p4093k40 (by decide +kernel : part f4093 64 40 8=9453039)

private theorem p4093k56 : fixed f4093 64 56=469354585295 :=
  step p4093k48 (by decide +kernel : part f4093 64 48 8=239280338341)

private theorem p4093k58 : fixed f4093 64 58=1810351394885 :=
  step p4093k56 (by decide +kernel : part f4093 64 56 2=1340996809590)

theorem n4093 : priced ⟨⟨⟨(339/400),(263/200)⟩,⟨(7/8),(15/16)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,58,0,1,(1853/10000),0,1⟩ :=
  of_cached_fixed f4093_eq p4093k58 (by decide +kernel)

private def f4096 : Frame := ⟨(Rat.mk' (173) 160), (Rat.mk' (103084137) 512000), (Rat.mk' (4638995) 8192), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4096_eq : frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),(31/32)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4096 := by decide +kernel

private theorem p4096k8 : fixed f4096 16 8=1751894197 :=
  step (rfl : fixed f4096 16 0=0) (by decide +kernel : part f4096 16 0 8=1751894197)

private theorem p4096k15 : fixed f4096 16 15=1752285032 :=
  step p4096k8 (by decide +kernel : part f4096 16 8 7=390835)

theorem n4096 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(15/16),(31/32)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,15,0,1,(993/5000),0,1⟩ :=
  of_cached_fixed f4096_eq p4096k15 (by decide +kernel)

private def f4097 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (26846313) 81920), (Rat.mk' (2144239) 2560), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4097_eq : frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4097 := by decide +kernel

private theorem p4097k8 : fixed f4097 32 8=7044506408 :=
  step (rfl : fixed f4097 32 0=0) (by decide +kernel : part f4097 32 0 8=7044506408)

private theorem p4097k16 : fixed f4097 32 16=7044778162 :=
  step p4097k8 (by decide +kernel : part f4097 32 8 8=271754)

private theorem p4097k24 : fixed f4097 32 24=7045609617 :=
  step p4097k16 (by decide +kernel : part f4097 32 16 8=831455)

private theorem p4097k30 : fixed f4097 32 30=54737378444 :=
  step p4097k24 (by decide +kernel : part f4097 32 24 6=47691768827)

theorem n4097 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(15/16),(31/32)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,30,0,1,(1267/5000),0,1⟩ :=
  of_cached_fixed f4097_eq p4097k30 (by decide +kernel)

private def f4099 : Frame := ⟨(Rat.mk' (173) 160), (Rat.mk' (1065202749) 5120000), (Rat.mk' (149645) 256), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4099_eq : frame ((⟨⟨⟨(339/400),(173/160)⟩,⟨(31/32),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4099 := by decide +kernel

private theorem p4099k8 : fixed f4099 64 8=122145555947 :=
  step (rfl : fixed f4099 64 0=0) (by decide +kernel : part f4099 64 0 8=122145555947)

private theorem p4099k16 : fixed f4099 64 16=188136484530 :=
  step p4099k8 (by decide +kernel : part f4099 64 8 8=65990928583)

private theorem p4099k24 : fixed f4099 64 24=188437532374 :=
  step p4099k16 (by decide +kernel : part f4099 64 16 8=301047844)

private theorem p4099k32 : fixed f4099 64 32=188438965974 :=
  step p4099k24 (by decide +kernel : part f4099 64 24 8=1433600)

private theorem p4099k40 : fixed f4099 64 40=188441988822 :=
  step p4099k32 (by decide +kernel : part f4099 64 32 8=3022848)

private theorem p4099k48 : fixed f4099 64 48=188449375269 :=
  step p4099k40 (by decide +kernel : part f4099 64 40 8=7386447)

private theorem p4099k56 : fixed f4099 64 56=188469165891 :=
  step p4099k48 (by decide +kernel : part f4099 64 48 8=19790622)

private theorem p4099k61 : fixed f4099 64 61=188560381987 :=
  step p4099k56 (by decide +kernel : part f4099 64 56 5=91216096)

theorem n4099 : priced ⟨⟨⟨(339/400),(173/160)⟩,⟨(31/32),1⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,61,0,1,(513/2500),0,1⟩ :=
  of_cached_fixed f4099_eq p4099k61 (by decide +kernel)

private def f4104 : Frame := ⟨(Rat.mk' (119813) 100000), (Rat.mk' (277411901) 819200), (Rat.mk' (14355154969) 25000000), (Rat.mk' (3) 4), (Rat.mk' (19) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4104_eq : frame ((⟨⟨⟨(173/160),(119813/100000)⟩,⟨(31/32),1⟩,⟨(3/4),(19/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4104 := by decide +kernel

private theorem p4104k8 : fixed f4104 128 8=240886630540 :=
  step (rfl : fixed f4104 128 0=0) (by decide +kernel : part f4104 128 0 8=240886630540)

private theorem p4104k16 : fixed f4104 128 16=899301833300 :=
  step p4104k8 (by decide +kernel : part f4104 128 8 8=658415202760)

private theorem p4104k24 : fixed f4104 128 24=1012364072366 :=
  step p4104k16 (by decide +kernel : part f4104 128 16 8=113062239066)

private theorem p4104k32 : fixed f4104 128 32=1014657188398 :=
  step p4104k24 (by decide +kernel : part f4104 128 24 8=2293116032)

private theorem p4104k40 : fixed f4104 128 40=1014666972723 :=
  step p4104k32 (by decide +kernel : part f4104 128 32 8=9784325)

private theorem p4104k48 : fixed f4104 128 48=1014672469555 :=
  step p4104k40 (by decide +kernel : part f4104 128 40 8=5496832)

private theorem p4104k56 : fixed f4104 128 56=1014681521715 :=
  step p4104k48 (by decide +kernel : part f4104 128 48 8=9052160)

private theorem p4104k64 : fixed f4104 128 64=1014695407155 :=
  step p4104k56 (by decide +kernel : part f4104 128 56 8=13885440)

private theorem p4104k72 : fixed f4104 128 72=1014715600435 :=
  step p4104k64 (by decide +kernel : part f4104 128 64 8=20193280)

private theorem p4104k80 : fixed f4104 128 80=1014743772723 :=
  step p4104k72 (by decide +kernel : part f4104 128 72 8=28172288)

private theorem p4104k88 : fixed f4104 128 88=1014796549155 :=
  step p4104k80 (by decide +kernel : part f4104 128 80 8=52776432)

private theorem p4104k96 : fixed f4104 128 96=1014874928546 :=
  step p4104k88 (by decide +kernel : part f4104 128 88 8=78379391)

private theorem p4104k104 : fixed f4104 128 104=1015016058801 :=
  step p4104k96 (by decide +kernel : part f4104 128 96 8=141130255)

private theorem p4104k112 : fixed f4104 128 112=1015359829998 :=
  step p4104k104 (by decide +kernel : part f4104 128 104 8=343771197)

private theorem p4104k120 : fixed f4104 128 120=2335287062773 :=
  step p4104k112 (by decide +kernel : part f4104 128 112 8=1319927232775)

private theorem p4104k123 : fixed f4104 128 123=20057472347362 :=
  step p4104k120 (by decide +kernel : part f4104 128 120 3=17722185284589)

theorem n4104 : priced ⟨⟨⟨(173/160),(119813/100000)⟩,⟨(31/32),1⟩,⟨(3/4),(19/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,123,0,1,(1309/5000),0,1⟩ :=
  of_cached_fixed f4104_eq p4104k123 (by decide +kernel)

private def f4105 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (133057931407661) 320000000000), (Rat.mk' (69169) 100), (Rat.mk' (3) 4), (Rat.mk' (19) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4105_eq : frame ((⟨⟨⟨(119813/100000),(263/200)⟩,⟨(31/32),1⟩,⟨(3/4),(19/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4105 := by decide +kernel

private theorem p4105k8 : fixed f4105 64 8=48271926832 :=
  step (rfl : fixed f4105 64 0=0) (by decide +kernel : part f4105 64 0 8=48271926832)

private theorem p4105k16 : fixed f4105 64 16=51592068537 :=
  step p4105k8 (by decide +kernel : part f4105 64 8 8=3320141705)

private theorem p4105k24 : fixed f4105 64 24=51592619002 :=
  step p4105k16 (by decide +kernel : part f4105 64 16 8=550465)

private theorem p4105k32 : fixed f4105 64 32=51594052602 :=
  step p4105k24 (by decide +kernel : part f4105 64 24 8=1433600)

private theorem p4105k40 : fixed f4105 64 40=51597322009 :=
  step p4105k32 (by decide +kernel : part f4105 64 32 8=3269407)

private theorem p4105k48 : fixed f4105 64 48=51605567257 :=
  step p4105k40 (by decide +kernel : part f4105 64 40 8=8245248)

private theorem p4105k56 : fixed f4105 64 56=51718710042 :=
  step p4105k48 (by decide +kernel : part f4105 64 48 8=113142785)

private theorem p4105k62 : fixed f4105 64 62=2534931430578 :=
  step p4105k56 (by decide +kernel : part f4105 64 56 6=2483212720536)

theorem n4105 : priced ⟨⟨⟨(119813/100000),(263/200)⟩,⟨(31/32),1⟩,⟨(3/4),(19/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(2901/10000),0,1⟩ :=
  of_cached_fixed f4105_eq p4105k62 (by decide +kernel)

private def f4106 : Frame := ⟨(Rat.mk' (263) 200), (Rat.mk' (927799) 2048), (Rat.mk' (69169) 80), (Rat.mk' (3) 4), (Rat.mk' (19) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4106_eq : frame ((⟨⟨⟨(173/160),(263/200)⟩,⟨(31/32),1⟩,⟨(3/4),(19/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4106 := by decide +kernel

private theorem p4106k8 : fixed f4106 64 8=42055324075 :=
  step (rfl : fixed f4106 64 0=0) (by decide +kernel : part f4106 64 0 8=42055324075)

private theorem p4106k16 : fixed f4106 64 16=44098624696 :=
  step p4106k8 (by decide +kernel : part f4106 64 8 8=2043300621)

private theorem p4106k24 : fixed f4106 64 24=44099157176 :=
  step p4106k16 (by decide +kernel : part f4106 64 16 8=532480)

private theorem p4106k32 : fixed f4106 64 32=44100590776 :=
  step p4106k24 (by decide +kernel : part f4106 64 24 8=1433600)

private theorem p4106k40 : fixed f4106 64 40=44103860183 :=
  step p4106k32 (by decide +kernel : part f4106 64 32 8=3269407)

private theorem p4106k48 : fixed f4106 64 48=44112105431 :=
  step p4106k40 (by decide +kernel : part f4106 64 40 8=8245248)

private theorem p4106k56 : fixed f4106 64 56=44148033602 :=
  step p4106k48 (by decide +kernel : part f4106 64 48 8=35928171)

private theorem p4106k62 : fixed f4106 64 62=1618383637787 :=
  step p4106k56 (by decide +kernel : part f4106 64 56 6=1574235604185)

theorem n4106 : priced ⟨⟨⟨(173/160),(263/200)⟩,⟨(31/32),1⟩,⟨(3/4),(19/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,64,62,0,1,(1309/5000),0,1⟩ :=
  of_cached_fixed f4106_eq p4106k62 (by decide +kernel)

private def f4114 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (11692487) 130000), (Rat.mk' (10125) 32), (Rat.mk' (7) 20), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4114_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨0,(1/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4114 := by decide +kernel

private theorem p4114k8 : fixed f4114 32 8=174955121548 :=
  step (rfl : fixed f4114 32 0=0) (by decide +kernel : part f4114 32 0 8=174955121548)

private theorem p4114k15 : fixed f4114 32 15=495787007070 :=
  step p4114k8 (by decide +kernel : part f4114 32 8 7=320831885522)

theorem n4114 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨0,(1/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,15,0,1,(421/10000),0,1⟩ :=
  of_cached_fixed f4114_eq p4114k15 (by decide +kernel)

private def f4119 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (20681531) 250000), (Rat.mk' (1535121) 5120), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4119_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) (2/5)=f4119 := by decide +kernel

private theorem p4119k8 : fixed f4119 64 8=326383615961 :=
  step (rfl : fixed f4119 64 0=0) (by decide +kernel : part f4119 64 0 8=326383615961)

private theorem p4119k16 : fixed f4119 64 16=2660870515776 :=
  step p4119k8 (by decide +kernel : part f4119 64 8 8=2334486899815)

private theorem p4119k24 : fixed f4119 64 24=5677757855644 :=
  step p4119k16 (by decide +kernel : part f4119 64 16 8=3016887339868)

private theorem p4119k32 : fixed f4119 64 32=7940965270112 :=
  step p4119k24 (by decide +kernel : part f4119 64 24 8=2263207414468)

private theorem p4119k39 : fixed f4119 64 39=10249985223811 :=
  step p4119k32 (by decide +kernel : part f4119 64 32 7=2309019953699)

theorem n4119 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/8),(1/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,39,(2/5),(21/40),(21/400),0,1⟩ :=
  of_cached_fixed f4119_eq p4119k39 (by decide +kernel)

private def f4121 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (1040819) 11236), (Rat.mk' (1525107) 5120), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4121_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(3/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4121 := by decide +kernel

private theorem p4121k8 : fixed f4121 32 8=166722737756 :=
  step (rfl : fixed f4121 32 0=0) (by decide +kernel : part f4121 32 0 8=166722737756)

private theorem p4121k16 : fixed f4121 32 16=462626450590 :=
  step p4121k8 (by decide +kernel : part f4121 32 8 8=295903712834)

private theorem p4121k17 : fixed f4121 32 17=491646543010 :=
  step p4121k16 (by decide +kernel : part f4121 32 16 1=29020092420)

theorem n4121 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/8),(3/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,17,0,(91/200),(1/20),0,1⟩ :=
  of_cached_fixed f4121_eq p4121k17 (by decide +kernel)

end Borcea.HighDrift.Light.R500
