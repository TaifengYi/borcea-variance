import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f501 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (21636229429) 250000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f501_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f501 := by decide +kernel

private theorem p501k8 : fixed f501 32 8=190477301715 :=
  step (rfl : fixed f501 32 0=0) (by decide +kernel : part f501 32 0 8=190477301715)

private theorem p501k16 : fixed f501 32 16=577583256778 :=
  step p501k8 (by decide +kernel : part f501 32 8 8=387105955063)

private theorem p501k24 : fixed f501 32 24=825151766537 :=
  step p501k16 (by decide +kernel : part f501 32 16 8=247568509759)

private theorem p501k28 : fixed f501 32 28=2094924278211 :=
  step p501k24 (by decide +kernel : part f501 32 24 4=1269772511674)

theorem n501 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 32 28=2094924278211 := f501_eq ▸ p501k28

private def f503 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (21636229429) 250000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f503_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f503 := by decide +kernel

private theorem p503k8 : fixed f503 32 8=190477301715 :=
  step (rfl : fixed f503 32 0=0) (by decide +kernel : part f503 32 0 8=190477301715)

private theorem p503k16 : fixed f503 32 16=577583256778 :=
  step p503k8 (by decide +kernel : part f503 32 8 8=387105955063)

private theorem p503k24 : fixed f503 32 24=825151766537 :=
  step p503k16 (by decide +kernel : part f503 32 16 8=247568509759)

private theorem p503k28 : fixed f503 32 28=2094924278211 :=
  step p503k24 (by decide +kernel : part f503 32 24 4=1269772511674)

theorem n503 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 32 28=2094924278211 := f503_eq ▸ p503k28

private def f504 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (21636229429) 250000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f504_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0=f504 := by decide +kernel

private theorem p504k8 : fixed f504 128 8=388225364657 :=
  step (rfl : fixed f504 128 0=0) (by decide +kernel : part f504 128 0 8=388225364657)

private theorem p504k16 : fixed f504 128 16=5205289785443 :=
  step p504k8 (by decide +kernel : part f504 128 8 8=4817064420786)

private theorem p504k24 : fixed f504 128 24=19845192044012 :=
  step p504k16 (by decide +kernel : part f504 128 16 8=14639902258569)

private theorem p504k32 : fixed f504 128 32=43499036479978 :=
  step p504k24 (by decide +kernel : part f504 128 24 8=23653844435966)

private theorem p504k40 : fixed f504 128 40=69845124846048 :=
  step p504k32 (by decide +kernel : part f504 128 32 8=26346088366070)

private theorem p504k48 : fixed f504 128 48=93017402456361 :=
  step p504k40 (by decide +kernel : part f504 128 40 8=23172277610313)

private theorem p504k56 : fixed f504 128 56=110786905832261 :=
  step p504k48 (by decide +kernel : part f504 128 48 8=17769503375900)

private theorem p504k64 : fixed f504 128 64=123775724850167 :=
  step p504k56 (by decide +kernel : part f504 128 56 8=12988819017906)

private theorem p504k72 : fixed f504 128 72=133678391742812 :=
  step p504k64 (by decide +kernel : part f504 128 64 8=9902666892645)

private theorem p504k80 : fixed f504 128 80=142347520192386 :=
  step p504k72 (by decide +kernel : part f504 128 72 8=8669128449574)

private theorem p504k88 : fixed f504 128 88=152030840096494 :=
  step p504k80 (by decide +kernel : part f504 128 80 8=9683319904108)

private theorem p504k96 : fixed f504 128 96=167544082398891 :=
  step p504k88 (by decide +kernel : part f504 128 88 8=15513242302397)

private theorem p504k104 : fixed f504 128 104=208151930601767 :=
  step p504k96 (by decide +kernel : part f504 128 96 8=40607848202876)

private theorem p504k112 : fixed f504 128 112=365419732725348 :=
  step p504k104 (by decide +kernel : part f504 128 104 8=157267802123581)

private theorem p504k113 : fixed f504 128 113=403531825284123 :=
  step p504k112 (by decide +kernel : part f504 128 112 1=38112092558775)

theorem n504 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0) 128 113=403531825284123 := f504_eq ▸ p504k113

private def f506 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (9794581) 100000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f506_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f506 := by decide +kernel

private theorem p506k8 : fixed f506 32 8=172058644808 :=
  step (rfl : fixed f506 32 0=0) (by decide +kernel : part f506 32 0 8=172058644808)

private theorem p506k16 : fixed f506 32 16=446454025214 :=
  step p506k8 (by decide +kernel : part f506 32 8 8=274395380406)

private theorem p506k24 : fixed f506 32 24=573178480824 :=
  step p506k16 (by decide +kernel : part f506 32 16 8=126724455610)

private theorem p506k28 : fixed f506 32 28=1427334642525 :=
  step p506k24 (by decide +kernel : part f506 32 24 4=854156161701)

theorem n506 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 32 28=1427334642525 := f506_eq ▸ p506k28

private def f508 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (17177431) 200000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f508_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,0⟩ : Slab).box) 0=f508 := by decide +kernel

private theorem p508k8 : fixed f508 128 8=385271884549 :=
  step (rfl : fixed f508 128 0=0) (by decide +kernel : part f508 128 0 8=385271884549)

private theorem p508k16 : fixed f508 128 16=5039947928792 :=
  step p508k8 (by decide +kernel : part f508 128 8 8=4654676044243)

private theorem p508k24 : fixed f508 128 24=18499823223167 :=
  step p508k16 (by decide +kernel : part f508 128 16 8=13459875294375)

private theorem p508k32 : fixed f508 128 32=38741009274647 :=
  step p508k24 (by decide +kernel : part f508 128 24 8=20241186051480)

private theorem p508k40 : fixed f508 128 40=59344840451497 :=
  step p508k32 (by decide +kernel : part f508 128 32 8=20603831176850)

private theorem p508k48 : fixed f508 128 48=75693446713727 :=
  step p508k40 (by decide +kernel : part f508 128 40 8=16348606262230)

private theorem p508k56 : fixed f508 128 56=86935028668796 :=
  step p508k48 (by decide +kernel : part f508 128 48 8=11241581955069)

private theorem p508k64 : fixed f508 128 64=94320938324804 :=
  step p508k56 (by decide +kernel : part f508 128 56 8=7385909656008)

private theorem p508k72 : fixed f508 128 72=99446572338908 :=
  step p508k64 (by decide +kernel : part f508 128 64 8=5125634014104)

private theorem p508k80 : fixed f508 128 80=103633501360895 :=
  step p508k72 (by decide +kernel : part f508 128 72 8=4186929021987)

private theorem p508k88 : fixed f508 128 88=108171507665080 :=
  step p508k80 (by decide +kernel : part f508 128 80 8=4538006304185)

private theorem p508k96 : fixed f508 128 96=115632526624754 :=
  step p508k88 (by decide +kernel : part f508 128 88 8=7461018959674)

private theorem p508k104 : fixed f508 128 104=137250350158982 :=
  step p508k96 (by decide +kernel : part f508 128 96 8=21617823534228)

private theorem p508k112 : fixed f508 128 112=241334841999709 :=
  step p508k104 (by decide +kernel : part f508 128 104 8=104084491840727)

private theorem p508k114 : fixed f508 128 114=301866836369809 :=
  step p508k112 (by decide +kernel : part f508 128 112 2=60531994370100)

theorem n508 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,0⟩ : Slab).box) 0) 128 114=301866836369809 := f508_eq ▸ p508k114

private def f509 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (23899171) 320000), (Rat.mk' (9794581) 100000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f509_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,2,0⟩ : Slab).box) 0=f509 := by decide +kernel

private theorem p509k8 : fixed f509 32 8=150181239505 :=
  step (rfl : fixed f509 32 0=0) (by decide +kernel : part f509 32 0 8=150181239505)

private theorem p509k16 : fixed f509 32 16=324781494294 :=
  step p509k8 (by decide +kernel : part f509 32 8 8=174600254789)

private theorem p509k24 : fixed f509 32 24=374967419822 :=
  step p509k16 (by decide +kernel : part f509 32 16 8=50185925528)

private theorem p509k29 : fixed f509 32 29=1495561428191 :=
  step p509k24 (by decide +kernel : part f509 32 24 5=1120594008369)

theorem n509 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,2,0⟩ : Slab).box) 0) 32 29=1495561428191 := f509_eq ▸ p509k29

private def f510 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1121549) 20000), (Rat.mk' (9794581) 100000), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f510_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f510 := by decide +kernel

private theorem p510k8 : fixed f510 32 8=174998836109 :=
  step (rfl : fixed f510 32 0=0) (by decide +kernel : part f510 32 0 8=174998836109)

private theorem p510k16 : fixed f510 32 16=453383450102 :=
  step p510k8 (by decide +kernel : part f510 32 8 8=278384613993)

private theorem p510k24 : fixed f510 32 24=539167795090 :=
  step p510k16 (by decide +kernel : part f510 32 16 8=85784344988)

private theorem p510k29 : fixed f510 32 29=1112418432527 :=
  step p510k24 (by decide +kernel : part f510 32 24 5=573250637437)

theorem n510 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 29=1112418432527 := f510_eq ▸ p510k29

private def f516 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (334519) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f516_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0=f516 := by decide +kernel

private theorem p516k8 : fixed f516 16 8=61145455833 :=
  step (rfl : fixed f516 16 0=0) (by decide +kernel : part f516 16 0 8=61145455833)

private theorem p516k14 : fixed f516 16 14=109911323590 :=
  step p516k8 (by decide +kernel : part f516 16 8 6=48765867757)

theorem n516 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,1,2⟩ : Slab).box) 0) 16 14=109911323590 := f516_eq ▸ p516k14

private def f520 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (5312649641) 125000000), (Rat.mk' (2178109) 40000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f520_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(49219/50000),1⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f520 := by decide +kernel

private theorem p520k8 : fixed f520 64 8=349393467273 :=
  step (rfl : fixed f520 64 0=0) (by decide +kernel : part f520 64 0 8=349393467273)

private theorem p520k16 : fixed f520 64 16=3432328916801 :=
  step p520k8 (by decide +kernel : part f520 64 8 8=3082935449528)

private theorem p520k24 : fixed f520 64 24=8829126999596 :=
  step p520k16 (by decide +kernel : part f520 64 16 8=5396798082795)

private theorem p520k32 : fixed f520 64 32=13705034663181 :=
  step p520k24 (by decide +kernel : part f520 64 24 8=4875907663585)

private theorem p520k40 : fixed f520 64 40=17820278851571 :=
  step p520k32 (by decide +kernel : part f520 64 32 8=4115244188390)

private theorem p520k48 : fixed f520 64 48=23990830884861 :=
  step p520k40 (by decide +kernel : part f520 64 40 8=6170552033290)

private theorem p520k54 : fixed f520 64 54=40804523042650 :=
  step p520k48 (by decide +kernel : part f520 64 48 6=16813692157789)

theorem n520 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(49219/50000),1⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=40804523042650 := f520_eq ▸ p520k54

private def f521 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (91845557921) 2000000000), (Rat.mk' (586669) 10000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f521_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f521 := by decide +kernel

private theorem p521k8 : fixed f521 64 8=344936359759 :=
  step (rfl : fixed f521 64 0=0) (by decide +kernel : part f521 64 0 8=344936359759)

private theorem p521k16 : fixed f521 64 16=3264831713357 :=
  step p521k8 (by decide +kernel : part f521 64 8 8=2919895353598)

private theorem p521k24 : fixed f521 64 24=8022743444584 :=
  step p521k16 (by decide +kernel : part f521 64 16 8=4757911731227)

private theorem p521k32 : fixed f521 64 32=11955088258265 :=
  step p521k24 (by decide +kernel : part f521 64 24 8=3932344813681)

private theorem p521k40 : fixed f521 64 40=15024196792594 :=
  step p521k32 (by decide +kernel : part f521 64 32 8=3069108534329)

private theorem p521k48 : fixed f521 64 48=19537585715796 :=
  step p521k40 (by decide +kernel : part f521 64 40 8=4513388923202)

private theorem p521k54 : fixed f521 64 54=32955510380127 :=
  step p521k48 (by decide +kernel : part f521 64 48 6=13417924664331)

theorem n521 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(19/40)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=32955510380127 := f521_eq ▸ p521k54

private def f522 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (586669) 10000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f522_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f522 := by decide +kernel

private theorem p522k8 : fixed f522 64 8=346282715101 :=
  step (rfl : fixed f522 64 0=0) (by decide +kernel : part f522 64 0 8=346282715101)

private theorem p522k16 : fixed f522 64 16=3309879302038 :=
  step p522k8 (by decide +kernel : part f522 64 8 8=2963596586937)

private theorem p522k24 : fixed f522 64 24=8199587365786 :=
  step p522k16 (by decide +kernel : part f522 64 16 8=4889708063748)

private theorem p522k32 : fixed f522 64 32=12227773437521 :=
  step p522k24 (by decide +kernel : part f522 64 24 8=4028186071735)

private theorem p522k40 : fixed f522 64 40=15214900490174 :=
  step p522k32 (by decide +kernel : part f522 64 32 8=2987127052653)

private theorem p522k48 : fixed f522 64 48=18985811523859 :=
  step p522k40 (by decide +kernel : part f522 64 40 8=3770911033685)

private theorem p522k54 : fixed f522 64 54=28109761239117 :=
  step p522k48 (by decide +kernel : part f522 64 48 6=9123949715258)

theorem n522 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=28109761239117 := f522_eq ▸ p522k54

private def f523 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (6201052591) 125000000), (Rat.mk' (334519) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f523_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f523 := by decide +kernel

private theorem p523k8 : fixed f523 64 8=340144552381 :=
  step (rfl : fixed f523 64 0=0) (by decide +kernel : part f523 64 0 8=340144552381)

private theorem p523k16 : fixed f523 64 16=3092986975132 :=
  step p523k8 (by decide +kernel : part f523 64 8 8=2752842422751)

private theorem p523k24 : fixed f523 64 24=7242828307138 :=
  step p523k16 (by decide +kernel : part f523 64 16 8=4149841332006)

private theorem p523k32 : fixed f523 64 32=10353775986216 :=
  step p523k24 (by decide +kernel : part f523 64 24 8=3110947679078)

private theorem p523k40 : fixed f523 64 40=12578850082014 :=
  step p523k32 (by decide +kernel : part f523 64 32 8=2225074095798)

private theorem p523k48 : fixed f523 64 48=15769613922734 :=
  step p523k40 (by decide +kernel : part f523 64 40 8=3190763840720)

private theorem p523k54 : fixed f523 64 54=25968242085849 :=
  step p523k48 (by decide +kernel : part f523 64 48 6=10198628163115)

theorem n523 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 54=25968242085849 := f523_eq ▸ p523k54

private def f524 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (24738404561) 500000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f524_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f524 := by decide +kernel

private theorem p524k8 : fixed f524 128 8=390702076422 :=
  step (rfl : fixed f524 128 0=0) (by decide +kernel : part f524 128 0 8=390702076422)

private theorem p524k16 : fixed f524 128 16=5347744475537 :=
  step p524k8 (by decide +kernel : part f524 128 8 8=4957042399115)

private theorem p524k24 : fixed f524 128 24=21053291920162 :=
  step p524k16 (by decide +kernel : part f524 128 16 8=15705547444625)

private theorem p524k32 : fixed f524 128 32=47997973879535 :=
  step p524k24 (by decide +kernel : part f524 128 24 8=26944681959373)

private theorem p524k40 : fixed f524 128 40=80353414870547 :=
  step p524k32 (by decide +kernel : part f524 128 32 8=32355440991012)

private theorem p524k48 : fixed f524 128 48=111364045731984 :=
  step p524k40 (by decide +kernel : part f524 128 40 8=31010630861437)

private theorem p524k56 : fixed f524 128 56=137406109403078 :=
  step p524k48 (by decide +kernel : part f524 128 48 8=26042063671094)

private theorem p524k64 : fixed f524 128 64=158207353051213 :=
  step p524k56 (by decide +kernel : part f524 128 56 8=20801243648135)

private theorem p524k72 : fixed f524 128 72=175352633293964 :=
  step p524k64 (by decide +kernel : part f524 128 64 8=17145280242751)

private theorem p524k80 : fixed f524 128 80=191245676218483 :=
  step p524k72 (by decide +kernel : part f524 128 72 8=15893042924519)

private theorem p524k88 : fixed f524 128 88=209438451368960 :=
  step p524k80 (by decide +kernel : part f524 128 80 8=18192775150477)

private theorem p524k96 : fixed f524 128 96=237948545093560 :=
  step p524k88 (by decide +kernel : part f524 128 88 8=28510093724600)

private theorem p524k104 : fixed f524 128 104=306518729204448 :=
  step p524k96 (by decide +kernel : part f524 128 96 8=68570184110888)

private theorem p524k110 : fixed f524 128 110=447380128671756 :=
  step p524k104 (by decide +kernel : part f524 128 104 6=140861399467308)

theorem n524 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 110=447380128671756 := f524_eq ▸ p524k110

private def f525 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f525_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f525 := by decide +kernel

private theorem p525k8 : fixed f525 128 8=387915351194 :=
  step (rfl : fixed f525 128 0=0) (by decide +kernel : part f525 128 0 8=387915351194)

private theorem p525k16 : fixed f525 128 16=5187554660736 :=
  step p525k8 (by decide +kernel : part f525 128 8 8=4799639309542)

private theorem p525k24 : fixed f525 128 24=19697747213500 :=
  step p525k16 (by decide +kernel : part f525 128 16 8=14510192552764)

private theorem p525k32 : fixed f525 128 32=42964953122144 :=
  step p525k24 (by decide +kernel : part f525 128 24 8=23267205908644)

private theorem p525k40 : fixed f525 128 40=68636916077670 :=
  step p525k32 (by decide +kernel : part f525 128 32 8=25671962955526)

private theorem p525k48 : fixed f525 128 48=90977141365308 :=
  step p525k40 (by decide +kernel : part f525 128 40 8=22340225287638)

private theorem p525k56 : fixed f525 128 56=107920483542503 :=
  step p525k48 (by decide +kernel : part f525 128 48 8=16943342177195)

private theorem p525k64 : fixed f525 128 64=120177012753042 :=
  step p525k56 (by decide +kernel : part f525 128 56 8=12256529210539)

private theorem p525k72 : fixed f525 128 72=129441733455952 :=
  step p525k64 (by decide +kernel : part f525 128 64 8=9264720702910)

private theorem p525k80 : fixed f525 128 80=137510096167410 :=
  step p525k72 (by decide +kernel : part f525 128 72 8=8068362711458)

private theorem p525k88 : fixed f525 128 88=146521109641428 :=
  step p525k80 (by decide +kernel : part f525 128 80 8=9011013474018)

private theorem p525k96 : fixed f525 128 96=161059017872997 :=
  step p525k88 (by decide +kernel : part f525 128 88 8=14537908231569)

private theorem p525k104 : fixed f525 128 104=199752741559382 :=
  step p525k96 (by decide +kernel : part f525 128 96 8=38693723686385)

private theorem p525k112 : fixed f525 128 112=361861842521125 :=
  step p525k104 (by decide +kernel : part f525 128 104 8=162109100961743)

theorem n525 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 112=361861842521125 := f525_eq ▸ p525k112

private def f530 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (586669) 10000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f530_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f530 := by decide +kernel

private theorem p530k8 : fixed f530 128 8=393344051104 :=
  step (rfl : fixed f530 128 0=0) (by decide +kernel : part f530 128 0 8=393344051104)

private theorem p530k16 : fixed f530 128 16=5503315772311 :=
  step p530k8 (by decide +kernel : part f530 128 8 8=5109971721207)

private theorem p530k24 : fixed f530 128 24=22424377530400 :=
  step p530k16 (by decide +kernel : part f530 128 16 8=16921061758089)

private theorem p530k32 : fixed f530 128 32=53362332967247 :=
  step p530k24 (by decide +kernel : part f530 128 24 8=30937955436847)

private theorem p530k40 : fixed f530 128 40=93596719737950 :=
  step p530k32 (by decide +kernel : part f530 128 32 8=40234386770703)

private theorem p530k48 : fixed f530 128 48=135834469579812 :=
  step p530k40 (by decide +kernel : part f530 128 40 8=42237749841862)

private theorem p530k56 : fixed f530 128 56=174886746606503 :=
  step p530k48 (by decide +kernel : part f530 128 48 8=39052277026691)

private theorem p530k64 : fixed f530 128 64=209149084514801 :=
  step p530k56 (by decide +kernel : part f530 128 56 8=34262337908298)

private theorem p530k72 : fixed f530 128 72=239817708950955 :=
  step p530k64 (by decide +kernel : part f530 128 64 8=30668624436154)

private theorem p530k80 : fixed f530 128 80=270019159030993 :=
  step p530k72 (by decide +kernel : part f530 128 72 8=30201450080038)

private theorem p530k88 : fixed f530 128 88=305504345254293 :=
  step p530k80 (by decide +kernel : part f530 128 80 8=35485186223300)

private theorem p530k96 : fixed f530 128 96=359864008446342 :=
  step p530k88 (by decide +kernel : part f530 128 88 8=54359663192049)

private theorem p530k104 : fixed f530 128 104=479575177743839 :=
  step p530k96 (by decide +kernel : part f530 128 96 8=119711169297497)

private theorem p530k108 : fixed f530 128 108=602301693096767 :=
  step p530k104 (by decide +kernel : part f530 128 104 4=122726515352928)

theorem n530 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 128 108=602301693096767 := f530_eq ▸ p530k108

private def f531 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (6201052591) 125000000), (Rat.mk' (334519) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f531_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f531 := by decide +kernel

private theorem p531k8 : fixed f531 32 8=206993483199 :=
  step (rfl : fixed f531 32 0=0) (by decide +kernel : part f531 32 0 8=206993483199)

private theorem p531k16 : fixed f531 32 16=721897152978 :=
  step p531k8 (by decide +kernel : part f531 32 8 8=514903669779)

private theorem p531k24 : fixed f531 32 24=1142412687029 :=
  step p531k16 (by decide +kernel : part f531 32 16 8=420515534051)

private theorem p531k27 : fixed f531 32 27=1998826918758 :=
  step p531k24 (by decide +kernel : part f531 32 24 3=856414231729)

theorem n531 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 32 27=1998826918758 := f531_eq ▸ p531k27

end Borcea.HighDrift.Light.Ninety299
