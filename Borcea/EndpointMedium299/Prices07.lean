import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1905 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (840146944) 9765625), (Rat.mk' (6349235823) 50000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1361989) 2000000)⟩

private theorem f1905_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8751/10000)=f1905 := by decide +kernel

private theorem p1905k8 : fixed f1905 64 8=358609496351 :=
  step (rfl : fixed f1905 64 0=0) (by decide +kernel : part f1905 64 0 8=358609496351)

private theorem p1905k16 : fixed f1905 64 16=3792462501041 :=
  step p1905k8 (by decide +kernel : part f1905 64 8 8=3433853004690)

private theorem p1905k24 : fixed f1905 64 24=10704238992835 :=
  step p1905k16 (by decide +kernel : part f1905 64 16 8=6911776491794)

private theorem p1905k32 : fixed f1905 64 32=17770398352014 :=
  step p1905k24 (by decide +kernel : part f1905 64 24 8=7066159359179)

private theorem p1905k40 : fixed f1905 64 40=22473604797085 :=
  step p1905k32 (by decide +kernel : part f1905 64 32 8=4703206445071)

private theorem p1905k48 : fixed f1905 64 48=23505976243208 :=
  step p1905k40 (by decide +kernel : part f1905 64 40 8=1032371446123)

private theorem p1905k56 : fixed f1905 64 56=24256449976785 :=
  step p1905k48 (by decide +kernel : part f1905 64 48 8=750473733577)

private theorem p1905k64 : fixed f1905 64 64=24300066973335 :=
  step p1905k56 (by decide +kernel : part f1905 64 56 8=43616996550)

theorem n1905 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8751/10000)) 64 64=24300066973335 := f1905_eq ▸ p1905k64

private def f1906 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (1898421511077) 20000000000), (Rat.mk' (71407) 512), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1906_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8619/10000)=f1906 := by decide +kernel

private theorem p1906k8 : fixed f1906 128 8=396446356429 :=
  step (rfl : fixed f1906 128 0=0) (by decide +kernel : part f1906 128 0 8=396446356429)

private theorem p1906k16 : fixed f1906 128 16=5688641368781 :=
  step p1906k8 (by decide +kernel : part f1906 128 8 8=5292195012352)

private theorem p1906k24 : fixed f1906 128 24=24104043078371 :=
  step p1906k16 (by decide +kernel : part f1906 128 16 8=18415401709590)

private theorem p1906k32 : fixed f1906 128 32=60162649000192 :=
  step p1906k24 (by decide +kernel : part f1906 128 24 8=36058605921821)

private theorem p1906k40 : fixed f1906 128 40=110975061988533 :=
  step p1906k32 (by decide +kernel : part f1906 128 32 8=50812412988341)

private theorem p1906k48 : fixed f1906 128 48=168840905269172 :=
  step p1906k40 (by decide +kernel : part f1906 128 40 8=57865843280639)

private theorem p1906k56 : fixed f1906 128 56=225982895248458 :=
  step p1906k48 (by decide +kernel : part f1906 128 48 8=57141989979286)

private theorem p1906k64 : fixed f1906 128 64=277212863149029 :=
  step p1906k56 (by decide +kernel : part f1906 128 56 8=51229967900571)

private theorem p1906k72 : fixed f1906 128 72=319434432425338 :=
  step p1906k64 (by decide +kernel : part f1906 128 64 8=42221569276309)

private theorem p1906k80 : fixed f1906 128 80=337363471464294 :=
  step p1906k72 (by decide +kernel : part f1906 128 72 8=17929039038956)

private theorem p1906k88 : fixed f1906 128 88=341446866934724 :=
  step p1906k80 (by decide +kernel : part f1906 128 80 8=4083395470430)

private theorem p1906k96 : fixed f1906 128 96=345192603032777 :=
  step p1906k88 (by decide +kernel : part f1906 128 88 8=3745736098053)

private theorem p1906k104 : fixed f1906 128 104=350171763180099 :=
  step p1906k96 (by decide +kernel : part f1906 128 96 8=4979160147322)

private theorem p1906k112 : fixed f1906 128 112=351836800619355 :=
  step p1906k104 (by decide +kernel : part f1906 128 104 8=1665037439256)

private theorem p1906k120 : fixed f1906 128 120=352102765412080 :=
  step p1906k112 (by decide +kernel : part f1906 128 112 8=265964792725)

private theorem p1906k128 : fixed f1906 128 128=352121067640461 :=
  step p1906k120 (by decide +kernel : part f1906 128 120 8=18302228381)

theorem n1906 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8619/10000)) 128 128=352121067640461 := f1906_eq ▸ p1906k128

private def f1907 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (39337984) 390625), (Rat.mk' (10201) 64), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1907_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8619/10000)=f1907 := by decide +kernel

private theorem p1907k8 : fixed f1907 128 8=395615982655 :=
  step (rfl : fixed f1907 128 0=0) (by decide +kernel : part f1907 128 0 8=395615982655)

private theorem p1907k16 : fixed f1907 128 16=5637901390287 :=
  step p1907k8 (by decide +kernel : part f1907 128 8 8=5242285407632)

private theorem p1907k24 : fixed f1907 128 24=23628581522867 :=
  step p1907k16 (by decide +kernel : part f1907 128 16 8=17990680132580)

private theorem p1907k32 : fixed f1907 128 32=58152497005764 :=
  step p1907k24 (by decide +kernel : part f1907 128 24 8=34523915482897)

private theorem p1907k40 : fixed f1907 128 40=105571446443401 :=
  step p1907k32 (by decide +kernel : part f1907 128 32 8=47418949437637)

private theorem p1907k48 : fixed f1907 128 48=157979783162709 :=
  step p1907k40 (by decide +kernel : part f1907 128 40 8=52408336719308)

private theorem p1907k56 : fixed f1907 128 56=208052863864517 :=
  step p1907k48 (by decide +kernel : part f1907 128 48 8=50073080701808)

private theorem p1907k64 : fixed f1907 128 64=251401973020639 :=
  step p1907k56 (by decide +kernel : part f1907 128 56 8=43349109156122)

private theorem p1907k72 : fixed f1907 128 72=285828888836628 :=
  step p1907k64 (by decide +kernel : part f1907 128 64 8=34426915815989)

private theorem p1907k80 : fixed f1907 128 80=299475049201661 :=
  step p1907k72 (by decide +kernel : part f1907 128 72 8=13646160365033)

private theorem p1907k88 : fixed f1907 128 88=302248645140415 :=
  step p1907k80 (by decide +kernel : part f1907 128 80 8=2773595938754)

private theorem p1907k96 : fixed f1907 128 96=304711723655177 :=
  step p1907k88 (by decide +kernel : part f1907 128 88 8=2463078514762)

private theorem p1907k104 : fixed f1907 128 104=307981247301802 :=
  step p1907k96 (by decide +kernel : part f1907 128 96 8=3269523646625)

private theorem p1907k112 : fixed f1907 128 112=308990317376318 :=
  step p1907k104 (by decide +kernel : part f1907 128 104 8=1009070074516)

private theorem p1907k120 : fixed f1907 128 120=309132676539708 :=
  step p1907k112 (by decide +kernel : part f1907 128 112 8=142359163390)

private theorem p1907k128 : fixed f1907 128 128=309140979389079 :=
  step p1907k120 (by decide +kernel : part f1907 128 120 8=8302849371)

theorem n1907 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8619/10000)) 128 128=309140979389079 := f1907_eq ▸ p1907k128

private def f1910 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (840146944) 9765625), (Rat.mk' (6349235823) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (2069662461) 2500000000)⟩

private theorem f1910_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4287/5000)=f1910 := by decide +kernel

private theorem p1910k8 : fixed f1910 64 8=353080937424 :=
  step (rfl : fixed f1910 64 0=0) (by decide +kernel : part f1910 64 0 8=353080937424)

private theorem p1910k16 : fixed f1910 64 16=3607355009302 :=
  step p1910k8 (by decide +kernel : part f1910 64 8 8=3254274071878)

private theorem p1910k24 : fixed f1910 64 24=9927685611992 :=
  step p1910k16 (by decide +kernel : part f1910 64 16 8=6320330602690)

private theorem p1910k32 : fixed f1910 64 32=16760921049372 :=
  step p1910k24 (by decide +kernel : part f1910 64 24 8=6833235437380)

private theorem p1910k40 : fixed f1910 64 40=21884397943264 :=
  step p1910k32 (by decide +kernel : part f1910 64 32 8=5123476893892)

private theorem p1910k48 : fixed f1910 64 48=22916769389387 :=
  step p1910k40 (by decide +kernel : part f1910 64 40 8=1032371446123)

private theorem p1910k56 : fixed f1910 64 56=24785457111195 :=
  step p1910k48 (by decide +kernel : part f1910 64 48 8=1868687721808)

private theorem p1910k64 : fixed f1910 64 64=25062814003381 :=
  step p1910k56 (by decide +kernel : part f1910 64 56 8=277356892186)

theorem n1910 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4287/5000)) 64 64=25062814003381 := f1910_eq ▸ p1910k64

private def f1911 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (1898421511077) 20000000000), (Rat.mk' (71407) 512), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1911_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4217/5000)=f1911 := by decide +kernel

private theorem p1911k8 : fixed f1911 64 8=347688818566 :=
  step (rfl : fixed f1911 64 0=0) (by decide +kernel : part f1911 64 0 8=347688818566)

private theorem p1911k16 : fixed f1911 64 16=3404339748046 :=
  step p1911k8 (by decide +kernel : part f1911 64 8 8=3056650929480)

private theorem p1911k24 : fixed f1911 64 24=8929115908579 :=
  step p1911k16 (by decide +kernel : part f1911 64 16 8=5524776160533)

private theorem p1911k32 : fixed f1911 64 32=14519269235791 :=
  step p1911k24 (by decide +kernel : part f1911 64 24 8=5590153327212)

private theorem p1911k40 : fixed f1911 64 40=18410648065852 :=
  step p1911k32 (by decide +kernel : part f1911 64 32 8=3891378830061)

private theorem p1911k48 : fixed f1911 64 48=19045205483952 :=
  step p1911k40 (by decide +kernel : part f1911 64 40 8=634557418100)

private theorem p1911k56 : fixed f1911 64 56=20290015084563 :=
  step p1911k48 (by decide +kernel : part f1911 64 48 8=1244809600611)

private theorem p1911k64 : fixed f1911 64 64=20457349932290 :=
  step p1911k56 (by decide +kernel : part f1911 64 56 8=167334847727)

theorem n1911 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4217/5000)) 64 64=20457349932290 := f1911_eq ▸ p1911k64

private def f1912 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (39337984) 390625), (Rat.mk' (10201) 64), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1912_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4217/5000)=f1912 := by decide +kernel

private theorem p1912k8 : fixed f1912 64 8=344121107519 :=
  step (rfl : fixed f1912 64 0=0) (by decide +kernel : part f1912 64 0 8=344121107519)

private theorem p1912k16 : fixed f1912 64 16=3272570196838 :=
  step p1912k8 (by decide +kernel : part f1912 64 8 8=2928449089319)

private theorem p1912k24 : fixed f1912 64 24=8285431432526 :=
  step p1912k16 (by decide +kernel : part f1912 64 16 8=5012861235688)

private theorem p1912k32 : fixed f1912 64 32=13044163622333 :=
  step p1912k24 (by decide +kernel : part f1912 64 24 8=4758732189807)

private theorem p1912k40 : fixed f1912 64 40=16151451508316 :=
  step p1912k32 (by decide +kernel : part f1912 64 32 8=3107287885983)

private theorem p1912k48 : fixed f1912 64 48=16581774835937 :=
  step p1912k40 (by decide +kernel : part f1912 64 40 8=430323327621)

private theorem p1912k56 : fixed f1912 64 56=17426060083931 :=
  step p1912k48 (by decide +kernel : part f1912 64 48 8=844285247994)

private theorem p1912k64 : fixed f1912 64 64=17526437456801 :=
  step p1912k56 (by decide +kernel : part f1912 64 56 8=100377372870)

theorem n1912 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4217/5000)) 64 64=17526437456801 := f1912_eq ▸ p1912k64

private def f1919 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (840146944) 9765625), (Rat.mk' (153015) 1024), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1919_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2029/2500)=f1919 := by decide +kernel

private theorem p1919k8 : fixed f1919 16 8=43059425047 :=
  step (rfl : fixed f1919 16 0=0) (by decide +kernel : part f1919 16 0 8=43059425047)

private theorem p1919k13 : fixed f1919 16 13=53100837782 :=
  step p1919k8 (by decide +kernel : part f1919 16 8 5=10041412735)

theorem n1919 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2029/2500)) 16 13=53100837782 := f1919_eq ▸ p1919k13

private def f1921 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (840146944) 9765625), (Rat.mk' (1071105) 8192), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1921_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2029/2500)=f1921 := by decide +kernel

private theorem p1921k8 : fixed f1921 64 8=342016162556 :=
  step (rfl : fixed f1921 64 0=0) (by decide +kernel : part f1921 64 0 8=342016162556)

private theorem p1921k16 : fixed f1921 64 16=3226491011068 :=
  step p1921k8 (by decide +kernel : part f1921 64 8 8=2884474848512)

private theorem p1921k24 : fixed f1921 64 24=8410555383703 :=
  step p1921k16 (by decide +kernel : part f1921 64 16 8=5184064372635)

private theorem p1921k32 : fixed f1921 64 32=15020984089250 :=
  step p1921k24 (by decide +kernel : part f1921 64 24 8=6610428705547)

private theorem p1921k40 : fixed f1921 64 40=21159407964535 :=
  step p1921k32 (by decide +kernel : part f1921 64 32 8=6138423875285)

private theorem p1921k48 : fixed f1921 64 48=22313356660319 :=
  step p1921k40 (by decide +kernel : part f1921 64 40 8=1153948695784)

private theorem p1921k53 : fixed f1921 64 53=24005633322563 :=
  step p1921k48 (by decide +kernel : part f1921 64 48 5=1692276662244)

theorem n1921 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2029/2500)) 64 53=24005633322563 := f1921_eq ▸ p1921k53

private def f1922 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (39337984) 390625), (Rat.mk' (153015) 1024), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1922_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2029/2500)=f1922 := by decide +kernel

private theorem p1922k8 : fixed f1922 32 8=193878731762 :=
  step (rfl : fixed f1922 32 0=0) (by decide +kernel : part f1922 32 0 8=193878731762)

private theorem p1922k16 : fixed f1922 32 16=793391265049 :=
  step p1922k8 (by decide +kernel : part f1922 32 8 8=599512533287)

private theorem p1922k24 : fixed f1922 32 24=1128720623197 :=
  step p1922k16 (by decide +kernel : part f1922 32 16 8=335329358148)

private theorem p1922k26 : fixed f1922 32 26=1178921356699 :=
  step p1922k24 (by decide +kernel : part f1922 32 24 2=50200733502)

theorem n1922 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2029/2500)) 32 26=1178921356699 := f1922_eq ▸ p1922k26

private def f1924 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (180031488) 1953125), (Rat.mk' (10201) 64), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (0) 1), (Rat.mk' (7938837) 8000000)⟩

private theorem f1924_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (8267/10000)=f1924 := by decide +kernel

private theorem p1924k8 : fixed f1924 128 8=389664691035 :=
  step (rfl : fixed f1924 128 0=0) (by decide +kernel : part f1924 128 0 8=389664691035)

private theorem p1924k16 : fixed f1924 128 16=5294280921728 :=
  step p1924k8 (by decide +kernel : part f1924 128 8 8=4904616230693)

private theorem p1924k24 : fixed f1924 128 24=20686970064290 :=
  step p1924k16 (by decide +kernel : part f1924 128 16 8=15392689142562)

private theorem p1924k32 : fixed f1924 128 32=47087758662842 :=
  step p1924k24 (by decide +kernel : part f1924 128 24 8=26400788598552)

private theorem p1924k40 : fixed f1924 128 40=79606100201763 :=
  step p1924k32 (by decide +kernel : part f1924 128 32 8=32518341538921)

private theorem p1924k48 : fixed f1924 128 48=113057251424695 :=
  step p1924k40 (by decide +kernel : part f1924 128 40 8=33451151222932)

private theorem p1924k56 : fixed f1924 128 56=145140319026576 :=
  step p1924k48 (by decide +kernel : part f1924 128 48 8=32083067601881)

private theorem p1924k64 : fixed f1924 128 64=176377088815868 :=
  step p1924k56 (by decide +kernel : part f1924 128 56 8=31236769789292)

private theorem p1924k72 : fixed f1924 128 72=209003744136017 :=
  step p1924k64 (by decide +kernel : part f1924 128 64 8=32626655320149)

private theorem p1924k80 : fixed f1924 128 80=229419011946451 :=
  step p1924k72 (by decide +kernel : part f1924 128 72 8=20415267810434)

private theorem p1924k88 : fixed f1924 128 88=234326608267808 :=
  step p1924k80 (by decide +kernel : part f1924 128 80 8=4907596321357)

private theorem p1924k96 : fixed f1924 128 96=238897131271725 :=
  step p1924k88 (by decide +kernel : part f1924 128 88 8=4570523003917)

private theorem p1924k104 : fixed f1924 128 104=248162512136383 :=
  step p1924k96 (by decide +kernel : part f1924 128 96 8=9265380864658)

private theorem p1924k112 : fixed f1924 128 112=273223218219522 :=
  step p1924k104 (by decide +kernel : part f1924 128 104 8=25060706083139)

private theorem p1924k120 : fixed f1924 128 120=286652254664097 :=
  step p1924k112 (by decide +kernel : part f1924 128 112 8=13429036444575)

private theorem p1924k128 : fixed f1924 128 128=288961710157592 :=
  step p1924k120 (by decide +kernel : part f1924 128 120 8=2309455493495)

theorem n1924 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (8267/10000)) 128 128=288961710157592 := f1924_eq ▸ p1924k128

private def f1925 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (180031488) 1953125), (Rat.mk' (10201) 64), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1925_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2029/2500)=f1925 := by decide +kernel

private theorem p1925k8 : fixed f1925 128 8=386095452887 :=
  step (rfl : fixed f1925 128 0=0) (by decide +kernel : part f1925 128 0 8=386095452887)

private theorem p1925k16 : fixed f1925 128 16=5090880382636 :=
  step p1925k8 (by decide +kernel : part f1925 128 8 8=4704784929749)

private theorem p1925k24 : fixed f1925 128 24=18989107020809 :=
  step p1925k16 (by decide +kernel : part f1925 128 16 8=13898226638173)

private theorem p1925k32 : fixed f1925 128 32=40837731001545 :=
  step p1925k24 (by decide +kernel : part f1925 128 24 8=21848623980736)

private theorem p1925k40 : fixed f1925 128 40=64991570399907 :=
  step p1925k32 (by decide +kernel : part f1925 128 32 8=24153839398362)

private theorem p1925k48 : fixed f1925 128 48=87067890200945 :=
  step p1925k40 (by decide +kernel : part f1925 128 40 8=22076319801038)

private theorem p1925k56 : fixed f1925 128 56=106115484891650 :=
  step p1925k48 (by decide +kernel : part f1925 128 48 8=19047594690705)

private theorem p1925k64 : fixed f1925 128 64=123802584026076 :=
  step p1925k56 (by decide +kernel : part f1925 128 56 8=17687099134426)

private theorem p1925k72 : fixed f1925 128 72=144161444269808 :=
  step p1925k64 (by decide +kernel : part f1925 128 64 8=20358860243732)

private theorem p1925k80 : fixed f1925 128 80=163204526675542 :=
  step p1925k72 (by decide +kernel : part f1925 128 72 8=19043082405734)

private theorem p1925k88 : fixed f1925 128 88=168112122996899 :=
  step p1925k80 (by decide +kernel : part f1925 128 80 8=4907596321357)

private theorem p1925k96 : fixed f1925 128 96=172682646000816 :=
  step p1925k88 (by decide +kernel : part f1925 128 88 8=4570523003917)

private theorem p1925k104 : fixed f1925 128 104=181948026865474 :=
  step p1925k96 (by decide +kernel : part f1925 128 96 8=9265380864658)

private theorem p1925k112 : fixed f1925 128 112=216682999083639 :=
  step p1925k104 (by decide +kernel : part f1925 128 104 8=34734972218165)

private theorem p1925k120 : fixed f1925 128 120=296993257323315 :=
  step p1925k112 (by decide +kernel : part f1925 128 112 8=80310258239676)

private theorem p1925k124 : fixed f1925 128 124=313210502445044 :=
  step p1925k120 (by decide +kernel : part f1925 128 120 4=16217245121729)

theorem n1925 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ (2029/2500)) 128 124=313210502445044 := f1925_eq ▸ p1925k124

private def f1941 : Frame := ⟨(Rat.mk' (2063) 3125), (Rat.mk' (13721300415459) 160000000000), (Rat.mk' (89375349) 781250), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (22049) 31250)⟩

private theorem f1941_eq : frame ⟨⟨(101/160),(2063/3125)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2121/2500)=f1941 := by decide +kernel

private theorem p1941k8 : fixed f1941 128 8=397804532769 :=
  step (rfl : fixed f1941 128 0=0) (by decide +kernel : part f1941 128 0 8=397804532769)

private theorem p1941k16 : fixed f1941 128 16=5772596622048 :=
  step p1941k8 (by decide +kernel : part f1941 128 8 8=5374792089279)

private theorem p1941k24 : fixed f1941 128 24=24910916067948 :=
  step p1941k16 (by decide +kernel : part f1941 128 16 8=19138319445900)

private theorem p1941k32 : fixed f1941 128 32=63696974034711 :=
  step p1941k24 (by decide +kernel : part f1941 128 24 8=38786057966763)

private theorem p1941k40 : fixed f1941 128 40=120897514616641 :=
  step p1941k32 (by decide +kernel : part f1941 128 32 8=57200540581930)

private theorem p1941k48 : fixed f1941 128 48=189794858495798 :=
  step p1941k40 (by decide +kernel : part f1941 128 40 8=68897343879157)

private theorem p1941k56 : fixed f1941 128 56=262463755087128 :=
  step p1941k48 (by decide +kernel : part f1941 128 48 8=72668896591330)

private theorem p1941k64 : fixed f1941 128 64=332682383029630 :=
  step p1941k56 (by decide +kernel : part f1941 128 56 8=70218627942502)

private theorem p1941k72 : fixed f1941 128 72=394955429260900 :=
  step p1941k64 (by decide +kernel : part f1941 128 64 8=62273046231270)

private theorem p1941k80 : fixed f1941 128 80=423961962790276 :=
  step p1941k72 (by decide +kernel : part f1941 128 72 8=29006533529376)

private theorem p1941k88 : fixed f1941 128 88=432228155406175 :=
  step p1941k80 (by decide +kernel : part f1941 128 80 8=8266192615899)

private theorem p1941k96 : fixed f1941 128 96=440529937413206 :=
  step p1941k88 (by decide +kernel : part f1941 128 88 8=8301782007031)

private theorem p1941k103 : fixed f1941 128 103=451171930262811 :=
  step p1941k96 (by decide +kernel : part f1941 128 96 7=10641992849605)

theorem n1941 : fixed (frame ⟨⟨(101/160),(2063/3125)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (2121/2500)) 128 103=451171930262811 := f1941_eq ▸ p1941k103

private def f1942 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (3544723117819091) 39062500000000), (Rat.mk' (99711667629) 800000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f1942_eq : frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1669/2000)=f1942 := by decide +kernel

private theorem p1942k8 : fixed f1942 128 8=397122212652 :=
  step (rfl : fixed f1942 128 0=0) (by decide +kernel : part f1942 128 0 8=397122212652)

private theorem p1942k16 : fixed f1942 128 16=5730629291982 :=
  step p1942k8 (by decide +kernel : part f1942 128 8 8=5333507079330)

private theorem p1942k24 : fixed f1942 128 24=24516619173787 :=
  step p1942k16 (by decide +kernel : part f1942 128 16 8=18785989881805)

private theorem p1942k32 : fixed f1942 128 32=62029571707768 :=
  step p1942k24 (by decide +kernel : part f1942 128 24 8=37512952533981)

private theorem p1942k40 : fixed f1942 128 40=116429155481890 :=
  step p1942k32 (by decide +kernel : part f1942 128 32 8=54399583774122)

private theorem p1942k48 : fixed f1942 128 48=180882547453655 :=
  step p1942k40 (by decide +kernel : part f1942 128 40 8=64453391971765)

private theorem p1942k56 : fixed f1942 128 56=247943517870798 :=
  step p1942k48 (by decide +kernel : part f1942 128 48 8=67060970417143)

private theorem p1942k64 : fixed f1942 128 64=312164568120364 :=
  step p1942k56 (by decide +kernel : part f1942 128 56 8=64221050249566)

private theorem p1942k72 : fixed f1942 128 72=368183429167539 :=
  step p1942k64 (by decide +kernel : part f1942 128 64 8=56018861047175)

private theorem p1942k80 : fixed f1942 128 80=392250584366670 :=
  step p1942k72 (by decide +kernel : part f1942 128 72 8=24067155199131)

private theorem p1942k88 : fixed f1942 128 88=398768706158420 :=
  step p1942k80 (by decide +kernel : part f1942 128 80 8=6518121791750)

private theorem p1942k96 : fixed f1942 128 96=405423583795463 :=
  step p1942k88 (by decide +kernel : part f1942 128 88 8=6654877637043)

private theorem p1942k104 : fixed f1942 128 104=415412196666723 :=
  step p1942k96 (by decide +kernel : part f1942 128 96 8=9988612871260)

theorem n1942 : fixed (frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1669/2000)) 128 104=415412196666723 := f1942_eq ▸ p1942k104

private def f1943 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (198908554327) 2048000000), (Rat.mk' (14244523947) 100000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f1943_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1669/2000)=f1943 := by decide +kernel

private theorem p1943k8 : fixed f1943 128 8=396204254033 :=
  step (rfl : fixed f1943 128 0=0) (by decide +kernel : part f1943 128 0 8=396204254033)

private theorem p1943k16 : fixed f1943 128 16=5674335863115 :=
  step p1943k8 (by decide +kernel : part f1943 128 8 8=5278131609082)

private theorem p1943k24 : fixed f1943 128 24=23984579685892 :=
  step p1943k16 (by decide +kernel : part f1943 128 16 8=18310243822777)

private theorem p1943k32 : fixed f1943 128 32=59751731134384 :=
  step p1943k24 (by decide +kernel : part f1943 128 24 8=35767151448492)

private theorem p1943k40 : fixed f1943 128 40=110201494748555 :=
  step p1943k32 (by decide +kernel : part f1943 128 32 8=50449763614171)

private theorem p1943k48 : fixed f1943 128 48=168093115609205 :=
  step p1943k40 (by decide +kernel : part f1943 128 40 8=57891620860650)

private theorem p1943k56 : fixed f1943 128 56=226273443129382 :=
  step p1943k48 (by decide +kernel : part f1943 128 48 8=58180327520177)

private theorem p1943k64 : fixed f1943 128 64=280015351801824 :=
  step p1943k56 (by decide +kernel : part f1943 128 56 8=53741908672442)

private theorem p1943k72 : fixed f1943 128 72=325112835390958 :=
  step p1943k64 (by decide +kernel : part f1943 128 64 8=45097483589134)

private theorem p1943k80 : fixed f1943 128 80=342992275435185 :=
  step p1943k72 (by decide +kernel : part f1943 128 72 8=17879440044227)

private theorem p1943k88 : fixed f1943 128 88=347283442936109 :=
  step p1943k80 (by decide +kernel : part f1943 128 80 8=4291167500924)

private theorem p1943k96 : fixed f1943 128 96=351540882362881 :=
  step p1943k88 (by decide +kernel : part f1943 128 88 8=4257439426772)

private theorem p1943k104 : fixed f1943 128 104=357960912210459 :=
  step p1943k96 (by decide +kernel : part f1943 128 96 8=6420029847578)

theorem n1943 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1669/2000)) 128 104=357960912210459 := f1943_eq ▸ p1943k104

private def f1946 : Frame := ⟨(Rat.mk' (2063) 3125), (Rat.mk' (2096153086859) 25600000000), (Rat.mk' (89375349) 781250), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (33505401) 39062500)⟩

private theorem f1946_eq : frame ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (829/1000)=f1946 := by decide +kernel

private theorem p1946k8 : fixed f1946 128 8=395145425376 :=
  step (rfl : fixed f1946 128 0=0) (by decide +kernel : part f1946 128 0 8=395145425376)

private theorem p1946k16 : fixed f1946 128 16=5613581046511 :=
  step p1946k8 (by decide +kernel : part f1946 128 8 8=5218435621135)

private theorem p1946k24 : fixed f1946 128 24=23474270833451 :=
  step p1946k16 (by decide +kernel : part f1946 128 16 8=17860689786940)

private theorem p1946k32 : fixed f1946 128 32=57925817960469 :=
  step p1946k24 (by decide +kernel : part f1946 128 24 8=34451547127018)

private theorem p1946k40 : fixed f1946 128 40=106383746128555 :=
  step p1946k32 (by decide +kernel : part f1946 128 32 8=48457928168086)

private theorem p1946k48 : fixed f1946 128 48=163019625772779 :=
  step p1946k40 (by decide +kernel : part f1946 128 40 8=56635879644224)

private theorem p1946k56 : fixed f1946 128 56=223003233183609 :=
  step p1946k48 (by decide +kernel : part f1946 128 48 8=59983607410830)

private theorem p1946k64 : fixed f1946 128 64=284233515156582 :=
  step p1946k56 (by decide +kernel : part f1946 128 56 8=61230281972973)

private theorem p1946k72 : fixed f1946 128 72=346336809571529 :=
  step p1946k64 (by decide +kernel : part f1946 128 64 8=62103294414947)

private theorem p1946k80 : fixed f1946 128 80=381171497393836 :=
  step p1946k72 (by decide +kernel : part f1946 128 72 8=34834687822307)

private theorem p1946k88 : fixed f1946 128 88=391868388238891 :=
  step p1946k80 (by decide +kernel : part f1946 128 80 8=10696890845055)

private theorem p1946k96 : fixed f1946 128 96=402813406329697 :=
  step p1946k88 (by decide +kernel : part f1946 128 88 8=10945018090806)

private theorem p1946k103 : fixed f1946 128 103=420234626339709 :=
  step p1946k96 (by decide +kernel : part f1946 128 96 7=17421220010012)

theorem n1946 : fixed (frame ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (829/1000)) 128 103=420234626339709 := f1946_eq ▸ p1946k103

private def f1947 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (3376850336105571) 39062500000000), (Rat.mk' (99711667629) 800000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f1947_eq : frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1629/2000)=f1947 := by decide +kernel

private theorem p1947k8 : fixed f1947 128 8=394351432905 :=
  step (rfl : fixed f1947 128 0=0) (by decide +kernel : part f1947 128 0 8=394351432905)

private theorem p1947k16 : fixed f1947 128 16=5566163316752 :=
  step p1947k8 (by decide +kernel : part f1947 128 8 8=5171811883847)

private theorem p1947k24 : fixed f1947 128 24=23048280350918 :=
  step p1947k16 (by decide +kernel : part f1947 128 16 8=17482117034166)

private theorem p1947k32 : fixed f1947 128 32=56217440174993 :=
  step p1947k24 (by decide +kernel : part f1947 128 24 8=33169159824075)

private theorem p1947k40 : fixed f1947 128 40=102043130369597 :=
  step p1947k32 (by decide +kernel : part f1947 128 32 8=45825690194604)

private theorem p1947k48 : fixed f1947 128 48=154752982287289 :=
  step p1947k40 (by decide +kernel : part f1947 128 40 8=52709851917692)

private theorem p1947k56 : fixed f1947 128 56=209986281181492 :=
  step p1947k48 (by decide +kernel : part f1947 128 48 8=55233298894203)

private theorem p1947k64 : fixed f1947 128 64=266210354572425 :=
  step p1947k56 (by decide +kernel : part f1947 128 56 8=56224073390933)

private theorem p1947k72 : fixed f1947 128 72=323112896677680 :=
  step p1947k64 (by decide +kernel : part f1947 128 64 8=56902542105255)

private theorem p1947k80 : fixed f1947 128 80=352533899853334 :=
  step p1947k72 (by decide +kernel : part f1947 128 72 8=29421003175654)

private theorem p1947k88 : fixed f1947 128 88=361176559068692 :=
  step p1947k80 (by decide +kernel : part f1947 128 80 8=8642659215358)

private theorem p1947k96 : fixed f1947 128 96=370169316471573 :=
  step p1947k88 (by decide +kernel : part f1947 128 88 8=8992757402881)

private theorem p1947k104 : fixed f1947 128 104=388030242052459 :=
  step p1947k96 (by decide +kernel : part f1947 128 96 8=17860925580886)

theorem n1947 : fixed (frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1629/2000)) 128 104=388030242052459 := f1947_eq ▸ p1947k104

private def f1948 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (189488542887) 2048000000), (Rat.mk' (14244523947) 100000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f1948_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1629/2000)=f1948 := by decide +kernel

private theorem p1948k8 : fixed f1948 64 8=349525760559 :=
  step (rfl : fixed f1948 64 0=0) (by decide +kernel : part f1948 64 0 8=349525760559)

private theorem p1948k16 : fixed f1948 64 16=3484211480828 :=
  step p1948k8 (by decide +kernel : part f1948 64 8 8=3134685720269)

private theorem p1948k24 : fixed f1948 64 24=9428779367756 :=
  step p1948k16 (by decide +kernel : part f1948 64 16 8=5944567886928)

private theorem p1948k32 : fixed f1948 64 32=16032855941573 :=
  step p1948k24 (by decide +kernel : part f1948 64 24 8=6604076573817)

private theorem p1948k40 : fixed f1948 64 40=20926591234310 :=
  step p1948k32 (by decide +kernel : part f1948 64 32 8=4893735292737)

private theorem p1948k48 : fixed f1948 64 48=21864444933566 :=
  step p1948k40 (by decide +kernel : part f1948 64 40 8=937853699256)

private theorem p1948k52 : fixed f1948 64 52=22855864788968 :=
  step p1948k48 (by decide +kernel : part f1948 64 48 4=991419855402)

theorem n1948 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1629/2000)) 64 52=22855864788968 := f1948_eq ▸ p1948k52

private def f1950 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (185901243425651) 2560000000000), (Rat.mk' (14244523947) 100000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1950_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (7807/10000)=f1950 := by decide +kernel

private theorem p1950k8 : fixed f1950 32 8=225812630792 :=
  step (rfl : fixed f1950 32 0=0) (by decide +kernel : part f1950 32 0 8=225812630792)

private theorem p1950k16 : fixed f1950 32 16=763337183146 :=
  step p1950k8 (by decide +kernel : part f1950 32 8 8=537524552354)

private theorem p1950k24 : fixed f1950 32 24=938416865885 :=
  step p1950k16 (by decide +kernel : part f1950 32 16 8=175079682739)

private theorem p1950k26 : fixed f1950 32 26=1175404769758 :=
  step p1950k24 (by decide +kernel : part f1950 32 24 2=236987903873)

theorem n1950 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (7807/10000)) 32 26=1175404769758 := f1950_eq ▸ p1950k26

private def f1956 : Frame := ⟨(Rat.mk' (2063) 3125), (Rat.mk' (200957874133211) 2560000000000), (Rat.mk' (89375349) 781250), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1956_eq : frame ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8117/10000)=f1956 := by decide +kernel

private theorem p1956k8 : fixed f1956 64 8=347737641238 :=
  step (rfl : fixed f1956 64 0=0) (by decide +kernel : part f1956 64 0 8=347737641238)

private theorem p1956k16 : fixed f1956 64 16=3435237432401 :=
  step p1956k8 (by decide +kernel : part f1956 64 8 8=3087499791163)

private theorem p1956k24 : fixed f1956 64 24=9372569356248 :=
  step p1956k16 (by decide +kernel : part f1956 64 16 8=5937331923847)

private theorem p1956k32 : fixed f1956 64 32=16640703046460 :=
  step p1956k24 (by decide +kernel : part f1956 64 24 8=7268133690212)

private theorem p1956k40 : fixed f1956 64 40=23943778157398 :=
  step p1956k32 (by decide +kernel : part f1956 64 32 8=7303075110938)

private theorem p1956k48 : fixed f1956 64 48=26067528393131 :=
  step p1956k40 (by decide +kernel : part f1956 64 40 8=2123750235733)

private theorem p1956k52 : fixed f1956 64 52=28204817812395 :=
  step p1956k48 (by decide +kernel : part f1956 64 48 4=2137289419264)

theorem n1956 : fixed (frame ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8117/10000)) 64 52=28204817812395 := f1956_eq ▸ p1956k52

private def f1957 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (80771710236354059) 976562500000000), (Rat.mk' (99711667629) 800000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1957_eq : frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7967/10000)=f1957 := by decide +kernel

private theorem p1957k8 : fixed f1957 64 8=344707892733 :=
  step (rfl : fixed f1957 64 0=0) (by decide +kernel : part f1957 64 0 8=344707892733)

private theorem p1957k16 : fixed f1957 64 16=3322940969200 :=
  step p1957k8 (by decide +kernel : part f1957 64 8 8=2978233076467)

private theorem p1957k24 : fixed f1957 64 24=8873618379873 :=
  step p1957k16 (by decide +kernel : part f1957 64 16 8=5550677410673)

private theorem p1957k32 : fixed f1957 64 32=15602475531236 :=
  step p1957k24 (by decide +kernel : part f1957 64 24 8=6728857151363)

private theorem p1957k40 : fixed f1957 64 40=22218330303381 :=
  step p1957k32 (by decide +kernel : part f1957 64 32 8=6615854772145)

private theorem p1957k48 : fixed f1957 64 48=24000805438601 :=
  step p1957k40 (by decide +kernel : part f1957 64 40 8=1782475135220)

private theorem p1957k52 : fixed f1957 64 52=25843866252937 :=
  step p1957k48 (by decide +kernel : part f1957 64 48 4=1843060814336)

theorem n1957 : fixed (frame ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (7967/10000)) 64 52=25843866252937 := f1957_eq ▸ p1957k52

end Borcea.HighDrift.Light.Remaining299
