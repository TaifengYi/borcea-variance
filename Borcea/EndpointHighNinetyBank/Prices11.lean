import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f344 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (7545369) 160000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f344_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f344 := by decide +kernel

private theorem p344k8 : fixed f344 128 8=395608446216 :=
  step (rfl : fixed f344 128 0=0) (by decide +kernel : part f344 128 0 8=395608446216)

private theorem p344k16 : fixed f344 128 16=5642120708563 :=
  step p344k8 (by decide +kernel : part f344 128 8 8=5246512262347)

private theorem p344k24 : fixed f344 128 24=23732968593290 :=
  step p344k16 (by decide +kernel : part f344 128 16 8=18090847884727)

private theorem p344k32 : fixed f344 128 32=58966558860149 :=
  step p344k24 (by decide +kernel : part f344 128 24 8=35233590266859)

private theorem p344k40 : fixed f344 128 40=109033617711424 :=
  step p344k32 (by decide +kernel : part f344 128 32 8=50067058851275)

private theorem p344k48 : fixed f344 128 48=168156737306115 :=
  step p344k40 (by decide +kernel : part f344 128 40 8=59123119594691)

private theorem p344k56 : fixed f344 128 56=231747917219272 :=
  step p344k48 (by decide +kernel : part f344 128 48 8=63591179913157)

private theorem p344k64 : fixed f344 128 64=299245526342933 :=
  step p344k56 (by decide +kernel : part f344 128 56 8=67497609123661)

private theorem p344k72 : fixed f344 128 72=375778921175549 :=
  step p344k64 (by decide +kernel : part f344 128 64 8=76533394832616)

private theorem p344k80 : fixed f344 128 80=473960223150306 :=
  step p344k72 (by decide +kernel : part f344 128 72 8=98181301974757)

private theorem p344k88 : fixed f344 128 88=539192269469347 :=
  step p344k80 (by decide +kernel : part f344 128 80 8=65232046319041)

private theorem p344k96 : fixed f344 128 96=598950351612636 :=
  step p344k88 (by decide +kernel : part f344 128 88 8=59758082143289)

private theorem p344k104 : fixed f344 128 104=698586230022090 :=
  step p344k96 (by decide +kernel : part f344 128 96 8=99635878409454)

private theorem p344k108 : fixed f344 128 108=786267071466009 :=
  step p344k104 (by decide +kernel : part f344 128 104 4=87680841443919)

theorem n344 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 108=786267071466009 := f344_eq ▸ p344k108

private def f347 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (65559) 1250), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f347_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0=f347 := by decide +kernel

private theorem p347k8 : fixed f347 128 8=396201265470 :=
  step (rfl : fixed f347 128 0=0) (by decide +kernel : part f347 128 0 8=396201265470)

private theorem p347k16 : fixed f347 128 16=5678169437411 :=
  step p347k8 (by decide +kernel : part f347 128 8 8=5281968171941)

private theorem p347k24 : fixed f347 128 24=24068971009296 :=
  step p347k16 (by decide +kernel : part f347 128 16 8=18390801571885)

private theorem p347k32 : fixed f347 128 32=60384600786061 :=
  step p347k24 (by decide +kernel : part f347 128 24 8=36315629776765)

private theorem p347k40 : fixed f347 128 40=112868904321507 :=
  step p347k32 (by decide +kernel : part f347 128 32 8=52484303535446)

private theorem p347k48 : fixed f347 128 48=176012549509547 :=
  step p347k40 (by decide +kernel : part f347 128 40 8=63143645188040)

private theorem p347k56 : fixed f347 128 56=245204493691246 :=
  step p347k48 (by decide +kernel : part f347 128 48 8=69191944181699)

private theorem p347k64 : fixed f347 128 64=319864248580084 :=
  step p347k56 (by decide +kernel : part f347 128 56 8=74659754888838)

private theorem p347k72 : fixed f347 128 72=405512877967319 :=
  step p347k64 (by decide +kernel : part f347 128 64 8=85648629387235)

private theorem p347k80 : fixed f347 128 80=515927646505934 :=
  step p347k72 (by decide +kernel : part f347 128 72 8=110414768538615)

private theorem p347k88 : fixed f347 128 88=591450642906928 :=
  step p347k80 (by decide +kernel : part f347 128 80 8=75522996400994)

private theorem p347k96 : fixed f347 128 96=661949822411613 :=
  step p347k88 (by decide +kernel : part f347 128 88 8=70499179504685)

private theorem p347k104 : fixed f347 128 104=778446072215100 :=
  step p347k96 (by decide +kernel : part f347 128 96 8=116496249803487)

private theorem p347k108 : fixed f347 128 108=879489061487092 :=
  step p347k104 (by decide +kernel : part f347 128 104 4=101042989271992)

theorem n347 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0) 128 108=879489061487092 := f347_eq ▸ p347k108

private def f348 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (7545369) 160000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f348_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0=f348 := by decide +kernel

private theorem p348k8 : fixed f348 64 8=357512001510 :=
  step (rfl : fixed f348 64 0=0) (by decide +kernel : part f348 64 0 8=357512001510)

private theorem p348k16 : fixed f348 64 16=3781067694457 :=
  step p348k8 (by decide +kernel : part f348 64 8 8=3423555692947)

private theorem p348k24 : fixed f348 64 24=10894407628983 :=
  step p348k16 (by decide +kernel : part f348 64 16 8=7113339934526)

private theorem p348k32 : fixed f348 64 32=19568252729139 :=
  step p348k24 (by decide +kernel : part f348 64 24 8=8673845100156)

private theorem p348k40 : fixed f348 64 40=31317556736796 :=
  step p348k32 (by decide +kernel : part f348 64 32 8=11749304007657)

private theorem p348k48 : fixed f348 64 48=40305723017851 :=
  step p348k40 (by decide +kernel : part f348 64 40 8=8988166281055)

private theorem p348k54 : fixed f348 64 54=54183298396383 :=
  step p348k48 (by decide +kernel : part f348 64 48 6=13877575378532)

theorem n348 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0) 64 54=54183298396383 := f348_eq ▸ p348k54

private def f349 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f349_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0=f349 := by decide +kernel

private theorem p349k8 : fixed f349 128 8=396201265470 :=
  step (rfl : fixed f349 128 0=0) (by decide +kernel : part f349 128 0 8=396201265470)

private theorem p349k16 : fixed f349 128 16=5678169437411 :=
  step p349k8 (by decide +kernel : part f349 128 8 8=5281968171941)

private theorem p349k24 : fixed f349 128 24=24068971009296 :=
  step p349k16 (by decide +kernel : part f349 128 16 8=18390801571885)

private theorem p349k32 : fixed f349 128 32=60384600786061 :=
  step p349k24 (by decide +kernel : part f349 128 24 8=36315629776765)

private theorem p349k40 : fixed f349 128 40=112868904321507 :=
  step p349k32 (by decide +kernel : part f349 128 32 8=52484303535446)

private theorem p349k48 : fixed f349 128 48=176012549509547 :=
  step p349k40 (by decide +kernel : part f349 128 40 8=63143645188040)

private theorem p349k56 : fixed f349 128 56=245204493691246 :=
  step p349k48 (by decide +kernel : part f349 128 48 8=69191944181699)

private theorem p349k64 : fixed f349 128 64=319864248580084 :=
  step p349k56 (by decide +kernel : part f349 128 56 8=74659754888838)

private theorem p349k72 : fixed f349 128 72=405512877967319 :=
  step p349k64 (by decide +kernel : part f349 128 64 8=85648629387235)

private theorem p349k80 : fixed f349 128 80=515927646505934 :=
  step p349k72 (by decide +kernel : part f349 128 72 8=110414768538615)

private theorem p349k88 : fixed f349 128 88=591450642906928 :=
  step p349k80 (by decide +kernel : part f349 128 80 8=75522996400994)

private theorem p349k96 : fixed f349 128 96=661949822411613 :=
  step p349k88 (by decide +kernel : part f349 128 88 8=70499179504685)

private theorem p349k104 : fixed f349 128 104=778446072215100 :=
  step p349k96 (by decide +kernel : part f349 128 96 8=116496249803487)

theorem n349 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0) 128 104=778446072215100 := f349_eq ▸ p349k104

private def f350 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f350_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0=f350 := by decide +kernel

private theorem p350k8 : fixed f350 128 8=394249900817 :=
  step (rfl : fixed f350 128 0=0) (by decide +kernel : part f350 128 0 8=394249900817)

private theorem p350k16 : fixed f350 128 16=5558633273929 :=
  step p350k8 (by decide +kernel : part f350 128 8 8=5164383373112)

private theorem p350k24 : fixed f350 128 24=22942927445223 :=
  step p350k16 (by decide +kernel : part f350 128 16 8=17384294171294)

private theorem p350k32 : fixed f350 128 32=55564113563637 :=
  step p350k24 (by decide +kernel : part f350 128 24 8=32621186118414)

private theorem p350k40 : fixed f350 128 40=99589333803946 :=
  step p350k32 (by decide +kernel : part f350 128 32 8=44025220240309)

private theorem p350k48 : fixed f350 128 48=148184989219494 :=
  step p350k40 (by decide +kernel : part f350 128 40 8=48595655415548)

private theorem p350k56 : fixed f350 128 56=196175530207268 :=
  step p350k48 (by decide +kernel : part f350 128 48 8=47990540987774)

private theorem p350k64 : fixed f350 128 64=242003111504863 :=
  step p350k56 (by decide +kernel : part f350 128 56 8=45827581297595)

private theorem p350k72 : fixed f350 128 72=287675316551121 :=
  step p350k64 (by decide +kernel : part f350 128 64 8=45672205046258)

private theorem p350k80 : fixed f350 128 80=339131524457541 :=
  step p350k72 (by decide +kernel : part f350 128 72 8=51456207906420)

private theorem p350k88 : fixed f350 128 88=401463253771482 :=
  step p350k80 (by decide +kernel : part f350 128 80 8=62331729313941)

private theorem p350k96 : fixed f350 128 96=471962433276167 :=
  step p350k88 (by decide +kernel : part f350 128 88 8=70499179504685)

private theorem p350k104 : fixed f350 128 104=588458683079654 :=
  step p350k96 (by decide +kernel : part f350 128 96 8=116496249803487)

private theorem p350k108 : fixed f350 128 108=689501672351646 :=
  step p350k104 (by decide +kernel : part f350 128 104 4=101042989271992)

theorem n350 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0) 128 108=689501672351646 := f350_eq ▸ p350k108

private def f352 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f352_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f352 := by decide +kernel

private theorem p352k8 : fixed f352 128 8=395062337522 :=
  step (rfl : fixed f352 128 0=0) (by decide +kernel : part f352 128 0 8=395062337522)

private theorem p352k16 : fixed f352 128 16=5609101511522 :=
  step p352k8 (by decide +kernel : part f352 128 8 8=5214039174000)

private theorem p352k24 : fixed f352 128 24=23427613981477 :=
  step p352k16 (by decide +kernel : part f352 128 16 8=17818512469955)

private theorem p352k32 : fixed f352 128 32=57691894774014 :=
  step p352k24 (by decide +kernel : part f352 128 24 8=34264280792537)

private theorem p352k40 : fixed f352 128 40=105627850631869 :=
  step p352k32 (by decide +kernel : part f352 128 32 8=47935955857855)

private theorem p352k48 : fixed f352 128 48=161268889147377 :=
  step p352k40 (by decide +kernel : part f352 128 40 8=55641038515508)

private theorem p352k56 : fixed f352 128 56=220095245232493 :=
  step p352k48 (by decide +kernel : part f352 128 48 8=58826356085116)

private theorem p352k64 : fixed f352 128 64=281594457112208 :=
  step p352k56 (by decide +kernel : part f352 128 56 8=61499211879715)

private theorem p352k72 : fixed f352 128 72=350578292767529 :=
  step p352k64 (by decide +kernel : part f352 128 64 8=68983835655321)

private theorem p352k80 : fixed f352 128 80=438674986094864 :=
  step p352k72 (by decide +kernel : part f352 128 72 8=88096693327335)

private theorem p352k88 : fixed f352 128 88=495666579658936 :=
  step p352k80 (by decide +kernel : part f352 128 80 8=56991593564072)

private theorem p352k96 : fixed f352 128 96=546969535307383 :=
  step p352k88 (by decide +kernel : part f352 128 88 8=51302955648447)

private theorem p352k104 : fixed f352 128 104=633219626052038 :=
  step p352k96 (by decide +kernel : part f352 128 96 8=86250090744655)

private theorem p352k108 : fixed f352 128 108=710142205974914 :=
  step p352k104 (by decide +kernel : part f352 128 104 4=76922579922876)

theorem n352 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 128 108=710142205974914 := f352_eq ▸ p352k108

private def f354 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f354_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,64⟩ : Slab).box) 0=f354 := by decide +kernel

private theorem p354k8 : fixed f354 128 8=395062337522 :=
  step (rfl : fixed f354 128 0=0) (by decide +kernel : part f354 128 0 8=395062337522)

private theorem p354k16 : fixed f354 128 16=5609101511522 :=
  step p354k8 (by decide +kernel : part f354 128 8 8=5214039174000)

private theorem p354k24 : fixed f354 128 24=23427613981477 :=
  step p354k16 (by decide +kernel : part f354 128 16 8=17818512469955)

private theorem p354k32 : fixed f354 128 32=57691894774014 :=
  step p354k24 (by decide +kernel : part f354 128 24 8=34264280792537)

private theorem p354k40 : fixed f354 128 40=105627850631869 :=
  step p354k32 (by decide +kernel : part f354 128 32 8=47935955857855)

private theorem p354k48 : fixed f354 128 48=161268889147377 :=
  step p354k40 (by decide +kernel : part f354 128 40 8=55641038515508)

private theorem p354k56 : fixed f354 128 56=220095245232493 :=
  step p354k48 (by decide +kernel : part f354 128 48 8=58826356085116)

private theorem p354k64 : fixed f354 128 64=281594457112208 :=
  step p354k56 (by decide +kernel : part f354 128 56 8=61499211879715)

private theorem p354k72 : fixed f354 128 72=350578292767529 :=
  step p354k64 (by decide +kernel : part f354 128 64 8=68983835655321)

private theorem p354k80 : fixed f354 128 80=438674986094864 :=
  step p354k72 (by decide +kernel : part f354 128 72 8=88096693327335)

private theorem p354k88 : fixed f354 128 88=495666579658936 :=
  step p354k80 (by decide +kernel : part f354 128 80 8=56991593564072)

private theorem p354k96 : fixed f354 128 96=546969535307383 :=
  step p354k88 (by decide +kernel : part f354 128 88 8=51302955648447)

private theorem p354k104 : fixed f354 128 104=633219626052038 :=
  step p354k96 (by decide +kernel : part f354 128 96 8=86250090744655)

private theorem p354k108 : fixed f354 128 108=710142205974914 :=
  step p354k104 (by decide +kernel : part f354 128 104 4=76922579922876)

theorem n354 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,64⟩ : Slab).box) 0) 128 108=710142205974914 := f354_eq ▸ p354k108

private def f355 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (15671151) 320000), (Rat.mk' (586669) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f355_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,64,0⟩ : Slab).box) 0=f355 := by decide +kernel

private theorem p355k8 : fixed f355 128 8=395062337522 :=
  step (rfl : fixed f355 128 0=0) (by decide +kernel : part f355 128 0 8=395062337522)

private theorem p355k16 : fixed f355 128 16=5609101511522 :=
  step p355k8 (by decide +kernel : part f355 128 8 8=5214039174000)

private theorem p355k24 : fixed f355 128 24=23427613981477 :=
  step p355k16 (by decide +kernel : part f355 128 16 8=17818512469955)

private theorem p355k32 : fixed f355 128 32=57691894774014 :=
  step p355k24 (by decide +kernel : part f355 128 24 8=34264280792537)

private theorem p355k40 : fixed f355 128 40=105627850631869 :=
  step p355k32 (by decide +kernel : part f355 128 32 8=47935955857855)

private theorem p355k48 : fixed f355 128 48=161268889147377 :=
  step p355k40 (by decide +kernel : part f355 128 40 8=55641038515508)

private theorem p355k56 : fixed f355 128 56=220095245232493 :=
  step p355k48 (by decide +kernel : part f355 128 48 8=58826356085116)

private theorem p355k64 : fixed f355 128 64=281594457112208 :=
  step p355k56 (by decide +kernel : part f355 128 56 8=61499211879715)

private theorem p355k72 : fixed f355 128 72=350578292767529 :=
  step p355k64 (by decide +kernel : part f355 128 64 8=68983835655321)

private theorem p355k80 : fixed f355 128 80=438674986094864 :=
  step p355k72 (by decide +kernel : part f355 128 72 8=88096693327335)

private theorem p355k88 : fixed f355 128 88=495666579658936 :=
  step p355k80 (by decide +kernel : part f355 128 80 8=56991593564072)

private theorem p355k96 : fixed f355 128 96=546969535307383 :=
  step p355k88 (by decide +kernel : part f355 128 88 8=51302955648447)

private theorem p355k104 : fixed f355 128 104=633219626052038 :=
  step p355k96 (by decide +kernel : part f355 128 96 8=86250090744655)

private theorem p355k107 : fixed f355 128 107=687318696184349 :=
  step p355k104 (by decide +kernel : part f355 128 104 3=54099070132311)

theorem n355 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,64,0⟩ : Slab).box) 0) 128 107=687318696184349 := f355_eq ▸ p355k107

private def f358 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f358_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f358 := by decide +kernel

private theorem p358k8 : fixed f358 128 8=395090848236 :=
  step (rfl : fixed f358 128 0=0) (by decide +kernel : part f358 128 0 8=395090848236)

private theorem p358k16 : fixed f358 128 16=5610919739453 :=
  step p358k8 (by decide +kernel : part f358 128 8 8=5215828891217)

private theorem p358k24 : fixed f358 128 24=23444643801835 :=
  step p358k16 (by decide +kernel : part f358 128 16 8=17833724062382)

private theorem p358k32 : fixed f358 128 32=57762052322507 :=
  step p358k24 (by decide +kernel : part f358 128 24 8=34317408520672)

private theorem p358k40 : fixed f358 128 40=105811147064519 :=
  step p358k32 (by decide +kernel : part f358 128 32 8=48049094742012)

private theorem p358k48 : fixed f358 128 48=161628076987130 :=
  step p358k40 (by decide +kernel : part f358 128 40 8=55816929922611)

private theorem p358k56 : fixed f358 128 56=220677959545132 :=
  step p358k48 (by decide +kernel : part f358 128 48 8=59049882558002)

private theorem p358k64 : fixed f358 128 64=282428951468375 :=
  step p358k56 (by decide +kernel : part f358 128 56 8=61750991923243)

private theorem p358k72 : fixed f358 128 72=351675227376636 :=
  step p358k64 (by decide +kernel : part f358 128 64 8=69246275908261)

private theorem p358k80 : fixed f358 128 80=439664574009994 :=
  step p358k72 (by decide +kernel : part f358 128 72 8=87989346633358)

private theorem p358k88 : fixed f358 128 88=495510526964960 :=
  step p358k80 (by decide +kernel : part f358 128 80 8=55845952954966)

private theorem p358k96 : fixed f358 128 96=544732920460844 :=
  step p358k88 (by decide +kernel : part f358 128 88 8=49222393495884)

private theorem p358k104 : fixed f358 128 104=627422927508980 :=
  step p358k96 (by decide +kernel : part f358 128 96 8=82690007048136)

private theorem p358k107 : fixed f358 128 107=679320314765183 :=
  step p358k104 (by decide +kernel : part f358 128 104 3=51897387256203)

theorem n358 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 128 107=679320314765183 := f358_eq ▸ p358k107

private def f359 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f359_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f359 := by decide +kernel

private theorem p359k8 : fixed f359 64 8=351652848324 :=
  step (rfl : fixed f359 64 0=0) (by decide +kernel : part f359 64 0 8=351652848324)

private theorem p359k16 : fixed f359 64 16=3545324746914 :=
  step p359k8 (by decide +kernel : part f359 64 8 8=3193671898590)

private theorem p359k24 : fixed f359 64 24=9620179150039 :=
  step p359k16 (by decide +kernel : part f359 64 16 8=6074854403125)

private theorem p359k32 : fixed f359 64 32=16324916868209 :=
  step p359k24 (by decide +kernel : part f359 64 24 8=6704737718170)

private theorem p359k40 : fixed f359 64 40=24859548406550 :=
  step p359k32 (by decide +kernel : part f359 64 32 8=8534631538341)

private theorem p359k48 : fixed f359 64 48=30724382231186 :=
  step p359k40 (by decide +kernel : part f359 64 40 8=5864833824636)

private theorem p359k54 : fixed f359 64 54=39973936014093 :=
  step p359k48 (by decide +kernel : part f359 64 48 6=9249553782907)

theorem n359 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 64 54=39973936014093 := f359_eq ▸ p359k54

private def f362 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f362_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f362 := by decide +kernel

private theorem p362k8 : fixed f362 128 8=395090848236 :=
  step (rfl : fixed f362 128 0=0) (by decide +kernel : part f362 128 0 8=395090848236)

private theorem p362k16 : fixed f362 128 16=5610919739453 :=
  step p362k8 (by decide +kernel : part f362 128 8 8=5215828891217)

private theorem p362k24 : fixed f362 128 24=23444643801835 :=
  step p362k16 (by decide +kernel : part f362 128 16 8=17833724062382)

private theorem p362k32 : fixed f362 128 32=57762052322507 :=
  step p362k24 (by decide +kernel : part f362 128 24 8=34317408520672)

private theorem p362k40 : fixed f362 128 40=105811147064519 :=
  step p362k32 (by decide +kernel : part f362 128 32 8=48049094742012)

private theorem p362k48 : fixed f362 128 48=161628076987130 :=
  step p362k40 (by decide +kernel : part f362 128 40 8=55816929922611)

private theorem p362k56 : fixed f362 128 56=220677959545132 :=
  step p362k48 (by decide +kernel : part f362 128 48 8=59049882558002)

private theorem p362k64 : fixed f362 128 64=282428951468375 :=
  step p362k56 (by decide +kernel : part f362 128 56 8=61750991923243)

private theorem p362k72 : fixed f362 128 72=351675227376636 :=
  step p362k64 (by decide +kernel : part f362 128 64 8=69246275908261)

private theorem p362k80 : fixed f362 128 80=439664574009994 :=
  step p362k72 (by decide +kernel : part f362 128 72 8=87989346633358)

private theorem p362k88 : fixed f362 128 88=495510526964960 :=
  step p362k80 (by decide +kernel : part f362 128 80 8=55845952954966)

private theorem p362k96 : fixed f362 128 96=544732920460844 :=
  step p362k88 (by decide +kernel : part f362 128 88 8=49222393495884)

private theorem p362k104 : fixed f362 128 104=627422927508980 :=
  step p362k96 (by decide +kernel : part f362 128 96 8=82690007048136)

private theorem p362k107 : fixed f362 128 107=679320314765183 :=
  step p362k104 (by decide +kernel : part f362 128 104 3=51897387256203)

theorem n362 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=679320314765183 := f362_eq ▸ p362k107

private def f364 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f364_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ : Slab).box) 0=f364 := by decide +kernel

private theorem p364k8 : fixed f364 128 8=395090848236 :=
  step (rfl : fixed f364 128 0=0) (by decide +kernel : part f364 128 0 8=395090848236)

private theorem p364k16 : fixed f364 128 16=5610919739453 :=
  step p364k8 (by decide +kernel : part f364 128 8 8=5215828891217)

private theorem p364k24 : fixed f364 128 24=23444643801835 :=
  step p364k16 (by decide +kernel : part f364 128 16 8=17833724062382)

private theorem p364k32 : fixed f364 128 32=57762052322507 :=
  step p364k24 (by decide +kernel : part f364 128 24 8=34317408520672)

private theorem p364k40 : fixed f364 128 40=105811147064519 :=
  step p364k32 (by decide +kernel : part f364 128 32 8=48049094742012)

private theorem p364k48 : fixed f364 128 48=161628076987130 :=
  step p364k40 (by decide +kernel : part f364 128 40 8=55816929922611)

private theorem p364k56 : fixed f364 128 56=220677959545132 :=
  step p364k48 (by decide +kernel : part f364 128 48 8=59049882558002)

private theorem p364k64 : fixed f364 128 64=282428951468375 :=
  step p364k56 (by decide +kernel : part f364 128 56 8=61750991923243)

private theorem p364k72 : fixed f364 128 72=351675227376636 :=
  step p364k64 (by decide +kernel : part f364 128 64 8=69246275908261)

private theorem p364k80 : fixed f364 128 80=439664574009994 :=
  step p364k72 (by decide +kernel : part f364 128 72 8=87989346633358)

private theorem p364k88 : fixed f364 128 88=495510526964960 :=
  step p364k80 (by decide +kernel : part f364 128 80 8=55845952954966)

private theorem p364k96 : fixed f364 128 96=544732920460844 :=
  step p364k88 (by decide +kernel : part f364 128 88 8=49222393495884)

private theorem p364k104 : fixed f364 128 104=627422927508980 :=
  step p364k96 (by decide +kernel : part f364 128 96 8=82690007048136)

private theorem p364k107 : fixed f364 128 107=679320314765183 :=
  step p364k104 (by decide +kernel : part f364 128 104 3=51897387256203)

theorem n364 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=679320314765183 := f364_eq ▸ p364k107

private def f365 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3905659) 80000), (Rat.mk' (1241959) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f365_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ : Slab).box) 0=f365 := by decide +kernel

private theorem p365k8 : fixed f365 128 8=395090848236 :=
  step (rfl : fixed f365 128 0=0) (by decide +kernel : part f365 128 0 8=395090848236)

private theorem p365k16 : fixed f365 128 16=5610919739453 :=
  step p365k8 (by decide +kernel : part f365 128 8 8=5215828891217)

private theorem p365k24 : fixed f365 128 24=23444643801835 :=
  step p365k16 (by decide +kernel : part f365 128 16 8=17833724062382)

private theorem p365k32 : fixed f365 128 32=57762052322507 :=
  step p365k24 (by decide +kernel : part f365 128 24 8=34317408520672)

private theorem p365k40 : fixed f365 128 40=105811147064519 :=
  step p365k32 (by decide +kernel : part f365 128 32 8=48049094742012)

private theorem p365k48 : fixed f365 128 48=161628076987130 :=
  step p365k40 (by decide +kernel : part f365 128 40 8=55816929922611)

private theorem p365k56 : fixed f365 128 56=220677959545132 :=
  step p365k48 (by decide +kernel : part f365 128 48 8=59049882558002)

private theorem p365k64 : fixed f365 128 64=282428951468375 :=
  step p365k56 (by decide +kernel : part f365 128 56 8=61750991923243)

private theorem p365k72 : fixed f365 128 72=351675227376636 :=
  step p365k64 (by decide +kernel : part f365 128 64 8=69246275908261)

private theorem p365k80 : fixed f365 128 80=439664574009994 :=
  step p365k72 (by decide +kernel : part f365 128 72 8=87989346633358)

private theorem p365k88 : fixed f365 128 88=495510526964960 :=
  step p365k80 (by decide +kernel : part f365 128 80 8=55845952954966)

private theorem p365k96 : fixed f365 128 96=544732920460844 :=
  step p365k88 (by decide +kernel : part f365 128 88 8=49222393495884)

private theorem p365k104 : fixed f365 128 104=627422927508980 :=
  step p365k96 (by decide +kernel : part f365 128 96 8=82690007048136)

private theorem p365k109 : fixed f365 128 109=726202858679873 :=
  step p365k104 (by decide +kernel : part f365 128 104 5=98779931170893)

theorem n365 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ : Slab).box) 0) 128 109=726202858679873 := f365_eq ▸ p365k109

private def f367 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f367_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f367 := by decide +kernel

private theorem p367k8 : fixed f367 64 8=351652848324 :=
  step (rfl : fixed f367 64 0=0) (by decide +kernel : part f367 64 0 8=351652848324)

private theorem p367k16 : fixed f367 64 16=3545324746914 :=
  step p367k8 (by decide +kernel : part f367 64 8 8=3193671898590)

private theorem p367k24 : fixed f367 64 24=9620179150039 :=
  step p367k16 (by decide +kernel : part f367 64 16 8=6074854403125)

private theorem p367k32 : fixed f367 64 32=16324916868209 :=
  step p367k24 (by decide +kernel : part f367 64 24 8=6704737718170)

private theorem p367k40 : fixed f367 64 40=24859548406550 :=
  step p367k32 (by decide +kernel : part f367 64 32 8=8534631538341)

private theorem p367k48 : fixed f367 64 48=30724382231186 :=
  step p367k40 (by decide +kernel : part f367 64 40 8=5864833824636)

private theorem p367k54 : fixed f367 64 54=39973936014093 :=
  step p367k48 (by decide +kernel : part f367 64 48 6=9249553782907)

theorem n367 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 54=39973936014093 := f367_eq ▸ p367k54

private def f369 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f369_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ : Slab).box) 0=f369 := by decide +kernel

private theorem p369k8 : fixed f369 64 8=351652848324 :=
  step (rfl : fixed f369 64 0=0) (by decide +kernel : part f369 64 0 8=351652848324)

private theorem p369k16 : fixed f369 64 16=3545324746914 :=
  step p369k8 (by decide +kernel : part f369 64 8 8=3193671898590)

private theorem p369k24 : fixed f369 64 24=9620179150039 :=
  step p369k16 (by decide +kernel : part f369 64 16 8=6074854403125)

private theorem p369k32 : fixed f369 64 32=16324916868209 :=
  step p369k24 (by decide +kernel : part f369 64 24 8=6704737718170)

private theorem p369k40 : fixed f369 64 40=24859548406550 :=
  step p369k32 (by decide +kernel : part f369 64 32 8=8534631538341)

private theorem p369k48 : fixed f369 64 48=30724382231186 :=
  step p369k40 (by decide +kernel : part f369 64 40 8=5864833824636)

private theorem p369k54 : fixed f369 64 54=39973936014093 :=
  step p369k48 (by decide +kernel : part f369 64 48 6=9249553782907)

theorem n369 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,32,64⟩ : Slab).box) 0) 64 54=39973936014093 := f369_eq ▸ p369k54

private def f370 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (67521379) 1280000), (Rat.mk' (334519) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f370_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ : Slab).box) 0=f370 := by decide +kernel

private theorem p370k8 : fixed f370 64 8=351652848324 :=
  step (rfl : fixed f370 64 0=0) (by decide +kernel : part f370 64 0 8=351652848324)

private theorem p370k16 : fixed f370 64 16=3545324746914 :=
  step p370k8 (by decide +kernel : part f370 64 8 8=3193671898590)

private theorem p370k24 : fixed f370 64 24=9620179150039 :=
  step p370k16 (by decide +kernel : part f370 64 16 8=6074854403125)

private theorem p370k32 : fixed f370 64 32=16324916868209 :=
  step p370k24 (by decide +kernel : part f370 64 24 8=6704737718170)

private theorem p370k40 : fixed f370 64 40=24859548406550 :=
  step p370k32 (by decide +kernel : part f370 64 32 8=8534631538341)

private theorem p370k48 : fixed f370 64 48=30724382231186 :=
  step p370k40 (by decide +kernel : part f370 64 40 8=5864833824636)

private theorem p370k55 : fixed f370 64 55=43228964257508 :=
  step p370k48 (by decide +kernel : part f370 64 48 7=12504582026322)

theorem n370 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,64,0⟩ : Slab).box) 0) 64 55=43228964257508 := f370_eq ▸ p370k55

end Borcea.HighDrift.Light.Ninety299
