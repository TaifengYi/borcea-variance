import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f471 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f471_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f471 := by decide +kernel

private theorem p471k8 : fixed f471 32 8=221275713260 :=
  step (rfl : fixed f471 32 0=0) (by decide +kernel : part f471 32 0 8=221275713260)

private theorem p471k16 : fixed f471 32 16=857878966478 :=
  step p471k8 (by decide +kernel : part f471 32 8 8=636603253218)

private theorem p471k24 : fixed f471 32 24=1388735270862 :=
  step p471k16 (by decide +kernel : part f471 32 16 8=530856304384)

private theorem p471k27 : fixed f471 32 27=2134231029075 :=
  step p471k24 (by decide +kernel : part f471 32 24 3=745495758213)

theorem n471 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 32 27=2134231029075 := f471_eq ▸ p471k27

private def f472 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10540998923) 250000000), (Rat.mk' (28875261511) 500000000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f472_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0=f472 := by decide +kernel

private theorem p472k8 : fixed f472 64 8=346753190690 :=
  step (rfl : fixed f472 64 0=0) (by decide +kernel : part f472 64 0 8=346753190690)

private theorem p472k16 : fixed f472 64 16=3327389498835 :=
  step p472k8 (by decide +kernel : part f472 64 8 8=2980636308145)

private theorem p472k24 : fixed f472 64 24=8282815316325 :=
  step p472k16 (by decide +kernel : part f472 64 16 8=4955425817490)

private theorem p472k32 : fixed f472 64 32=12404744669458 :=
  step p472k24 (by decide +kernel : part f472 64 24 8=4121929353133)

private theorem p472k40 : fixed f472 64 40=15488957793367 :=
  step p472k32 (by decide +kernel : part f472 64 32 8=3084213123909)

private theorem p472k48 : fixed f472 64 48=19397063100982 :=
  step p472k40 (by decide +kernel : part f472 64 40 8=3908105307615)

private theorem p472k55 : fixed f472 64 55=32706549613107 :=
  step p472k48 (by decide +kernel : part f472 64 48 7=13309486512125)

theorem n472 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0) 64 55=32706549613107 := f472_eq ▸ p472k55

private def f474 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (3905659) 80000), (Rat.mk' (32668121983) 500000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f474_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),(97657/100000)⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f474 := by decide +kernel

private theorem p474k8 : fixed f474 32 8=209186271304 :=
  step (rfl : fixed f474 32 0=0) (by decide +kernel : part f474 32 0 8=209186271304)

private theorem p474k16 : fixed f474 32 16=743226756190 :=
  step p474k8 (by decide +kernel : part f474 32 8 8=534040484886)

private theorem p474k24 : fixed f474 32 24=1193604220470 :=
  step p474k16 (by decide +kernel : part f474 32 16 8=450377464280)

private theorem p474k27 : fixed f474 32 27=2097442416558 :=
  step p474k24 (by decide +kernel : part f474 32 24 3=903838196088)

theorem n474 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(31/32),(97657/100000)⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 32 27=2097442416558 := f474_eq ▸ p474k27

private def f476 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (12303707773) 250000000), (Rat.mk' (16464690661) 250000000), (Rat.mk' (9) 20), (Rat.mk' (19) 40), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f476_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f476 := by decide +kernel

private theorem p476k8 : fixed f476 128 8=390768889162 :=
  step (rfl : fixed f476 128 0=0) (by decide +kernel : part f476 128 0 8=390768889162)

private theorem p476k16 : fixed f476 128 16=5351818912673 :=
  step p476k8 (by decide +kernel : part f476 128 8 8=4961050023511)

private theorem p476k24 : fixed f476 128 24=21088715618804 :=
  step p476k16 (by decide +kernel : part f476 128 16 8=15736896706131)

private theorem p476k32 : fixed f476 128 32=48132908215329 :=
  step p476k24 (by decide +kernel : part f476 128 24 8=27044192596525)

private theorem p476k40 : fixed f476 128 40=80674107567330 :=
  step p476k32 (by decide +kernel : part f476 128 32 8=32541199352001)

private theorem p476k48 : fixed f476 128 48=111931047049584 :=
  step p476k40 (by decide +kernel : part f476 128 40 8=31256939482254)

private theorem p476k56 : fixed f476 128 56=138234446976516 :=
  step p476k48 (by decide +kernel : part f476 128 48 8=26303399926932)

private theorem p476k64 : fixed f476 128 64=159278811690783 :=
  step p476k56 (by decide +kernel : part f476 128 56 8=21044364714267)

private theorem p476k72 : fixed f476 128 72=176638433536265 :=
  step p476k64 (by decide +kernel : part f476 128 64 8=17359621845482)

private theorem p476k80 : fixed f476 128 80=192721991679732 :=
  step p476k72 (by decide +kernel : part f476 128 72 8=16083558143467)

private theorem p476k88 : fixed f476 128 88=211089060236757 :=
  step p476k80 (by decide +kernel : part f476 128 80 8=18367068557025)

private theorem p476k96 : fixed f476 128 96=239730371498997 :=
  step p476k88 (by decide +kernel : part f476 128 88 8=28641311262240)

private theorem p476k104 : fixed f476 128 104=308045760020262 :=
  step p476k96 (by decide +kernel : part f476 128 96 8=68315388521265)

private theorem p476k112 : fixed f476 128 112=512143424146642 :=
  step p476k104 (by decide +kernel : part f476 128 104 8=204097664126380)

theorem n476 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(19/40)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 128 112=512143424146642 := f476_eq ▸ p476k112

private def f477 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (12303707773) 250000000), (Rat.mk' (16464690661) 250000000), (Rat.mk' (19) 40), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f477_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f477 := by decide +kernel

private theorem p477k8 : fixed f477 32 8=200203862912 :=
  step (rfl : fixed f477 32 0=0) (by decide +kernel : part f477 32 0 8=200203862912)

private theorem p477k16 : fixed f477 32 16=649450053375 :=
  step p477k8 (by decide +kernel : part f477 32 8 8=449246190463)

private theorem p477k24 : fixed f477 32 24=918165528434 :=
  step p477k16 (by decide +kernel : part f477 32 16 8=268715475059)

private theorem p477k28 : fixed f477 32 28=1812097690509 :=
  step p477k24 (by decide +kernel : part f477 32 24 4=893932162075)

theorem n477 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(19/40),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 32 28=1812097690509 := f477_eq ▸ p477k28

private def f480 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (15581189) 320000), (Rat.mk' (4123957453) 62500000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f480_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),(97657/100000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f480 := by decide +kernel

private theorem p480k8 : fixed f480 64 8=341451113647 :=
  step (rfl : fixed f480 64 0=0) (by decide +kernel : part f480 64 0 8=341451113647)

private theorem p480k16 : fixed f480 64 16=3138595278402 :=
  step p480k8 (by decide +kernel : part f480 64 8 8=2797144164755)

private theorem p480k24 : fixed f480 64 24=7445783496821 :=
  step p480k16 (by decide +kernel : part f480 64 16 8=4307188218419)

private theorem p480k32 : fixed f480 64 32=10764532668017 :=
  step p480k24 (by decide +kernel : part f480 64 24 8=3318749171196)

private theorem p480k40 : fixed f480 64 40=13202425168726 :=
  step p480k32 (by decide +kernel : part f480 64 32 8=2437892500709)

private theorem p480k48 : fixed f480 64 48=16747490660137 :=
  step p480k40 (by decide +kernel : part f480 64 40 8=3545065491411)

private theorem p480k54 : fixed f480 64 54=28226410298923 :=
  step p480k48 (by decide +kernel : part f480 64 48 6=11478919638786)

theorem n480 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),(97657/100000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 54=28226410298923 := f480_eq ▸ p480k54

private def f482 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (49084263683) 1000000000), (Rat.mk' (2078469151) 31250000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f482_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f482 := by decide +kernel

private theorem p482k8 : fixed f482 64 8=340941208676 :=
  step (rfl : fixed f482 64 0=0) (by decide +kernel : part f482 64 0 8=340941208676)

private theorem p482k16 : fixed f482 64 16=3120594798596 :=
  step p482k8 (by decide +kernel : part f482 64 8 8=2779653589920)

private theorem p482k24 : fixed f482 64 24=7365528639654 :=
  step p482k16 (by decide +kernel : part f482 64 16 8=4244933841058)

private theorem p482k32 : fixed f482 64 32=10602450753230 :=
  step p482k24 (by decide +kernel : part f482 64 24 8=3236922113576)

private theorem p482k40 : fixed f482 64 40=12958179715533 :=
  step p482k32 (by decide +kernel : part f482 64 32 8=2355728962303)

private theorem p482k48 : fixed f482 64 48=16374567767732 :=
  step p482k40 (by decide +kernel : part f482 64 40 8=3416388052199)

private theorem p482k55 : fixed f482 64 55=32052056140591 :=
  step p482k48 (by decide +kernel : part f482 64 48 7=15677488372859)

theorem n482 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 55=32052056140591 := f482_eq ▸ p482k55

private def f484 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (49084263683) 1000000000), (Rat.mk' (2078469151) 31250000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f484_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f484 := by decide +kernel

private theorem p484k8 : fixed f484 64 8=340941208676 :=
  step (rfl : fixed f484 64 0=0) (by decide +kernel : part f484 64 0 8=340941208676)

private theorem p484k16 : fixed f484 64 16=3120594798596 :=
  step p484k8 (by decide +kernel : part f484 64 8 8=2779653589920)

private theorem p484k24 : fixed f484 64 24=7365528639654 :=
  step p484k16 (by decide +kernel : part f484 64 16 8=4244933841058)

private theorem p484k32 : fixed f484 64 32=10602450753230 :=
  step p484k24 (by decide +kernel : part f484 64 24 8=3236922113576)

private theorem p484k40 : fixed f484 64 40=12958179715533 :=
  step p484k32 (by decide +kernel : part f484 64 32 8=2355728962303)

private theorem p484k48 : fixed f484 64 48=16374567767732 :=
  step p484k40 (by decide +kernel : part f484 64 40 8=3416388052199)

private theorem p484k55 : fixed f484 64 55=32052056140591 :=
  step p484k48 (by decide +kernel : part f484 64 48 7=15677488372859)

theorem n484 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 64 55=32052056140591 := f484_eq ▸ p484k55

private def f486 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (49084263683) 1000000000), (Rat.mk' (2078469151) 31250000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f486_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f486 := by decide +kernel

private theorem p486k8 : fixed f486 64 8=340941208676 :=
  step (rfl : fixed f486 64 0=0) (by decide +kernel : part f486 64 0 8=340941208676)

private theorem p486k16 : fixed f486 64 16=3120594798596 :=
  step p486k8 (by decide +kernel : part f486 64 8 8=2779653589920)

private theorem p486k24 : fixed f486 64 24=7365528639654 :=
  step p486k16 (by decide +kernel : part f486 64 16 8=4244933841058)

private theorem p486k32 : fixed f486 64 32=10602450753230 :=
  step p486k24 (by decide +kernel : part f486 64 24 8=3236922113576)

private theorem p486k40 : fixed f486 64 40=12958179715533 :=
  step p486k32 (by decide +kernel : part f486 64 32 8=2355728962303)

private theorem p486k48 : fixed f486 64 48=16374567767732 :=
  step p486k40 (by decide +kernel : part f486 64 40 8=3416388052199)

private theorem p486k55 : fixed f486 64 55=32052056140591 :=
  step p486k48 (by decide +kernel : part f486 64 48 7=15677488372859)

theorem n486 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 64 55=32052056140591 := f486_eq ▸ p486k55

private def f488 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (49084263683) 1000000000), (Rat.mk' (2078469151) 31250000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f488_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f488 := by decide +kernel

private theorem p488k8 : fixed f488 64 8=340941208676 :=
  step (rfl : fixed f488 64 0=0) (by decide +kernel : part f488 64 0 8=340941208676)

private theorem p488k16 : fixed f488 64 16=3120594798596 :=
  step p488k8 (by decide +kernel : part f488 64 8 8=2779653589920)

private theorem p488k24 : fixed f488 64 24=7365528639654 :=
  step p488k16 (by decide +kernel : part f488 64 16 8=4244933841058)

private theorem p488k32 : fixed f488 64 32=10602450753230 :=
  step p488k24 (by decide +kernel : part f488 64 24 8=3236922113576)

private theorem p488k40 : fixed f488 64 40=12958179715533 :=
  step p488k32 (by decide +kernel : part f488 64 32 8=2355728962303)

private theorem p488k48 : fixed f488 64 48=16374567767732 :=
  step p488k40 (by decide +kernel : part f488 64 40 8=3416388052199)

private theorem p488k55 : fixed f488 64 55=32052056140591 :=
  step p488k48 (by decide +kernel : part f488 64 48 7=15677488372859)

theorem n488 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 64 55=32052056140591 := f488_eq ▸ p488k55

private def f489 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (49084263683) 1000000000), (Rat.mk' (2078469151) 31250000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f489_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0=f489 := by decide +kernel

private theorem p489k8 : fixed f489 128 8=390853480842 :=
  step (rfl : fixed f489 128 0=0) (by decide +kernel : part f489 128 0 8=390853480842)

private theorem p489k16 : fixed f489 128 16=5356467254516 :=
  step p489k8 (by decide +kernel : part f489 128 8 8=4965613773674)

private theorem p489k24 : fixed f489 128 24=21128638765341 :=
  step p489k16 (by decide +kernel : part f489 128 16 8=15772171510825)

private theorem p489k32 : fixed f489 128 32=48285679494703 :=
  step p489k24 (by decide +kernel : part f489 128 24 8=27157040729362)

private theorem p489k40 : fixed f489 128 40=81044493914122 :=
  step p489k32 (by decide +kernel : part f489 128 32 8=32758814419419)

private theorem p489k48 : fixed f489 128 48=112605170343916 :=
  step p489k40 (by decide +kernel : part f489 128 40 8=31560676429794)

private theorem p489k56 : fixed f489 128 56=139255301286092 :=
  step p489k48 (by decide +kernel : part f489 128 48 8=26650130942176)

private theorem p489k64 : fixed f489 128 64=160657238043132 :=
  step p489k56 (by decide +kernel : part f489 128 56 8=21401936757040)

private theorem p489k72 : fixed f489 128 72=178382267385267 :=
  step p489k64 (by decide +kernel : part f489 128 64 8=17725029342135)

private theorem p489k80 : fixed f489 128 80=194871519363945 :=
  step p489k72 (by decide +kernel : part f489 128 72 8=16489251978678)

private theorem p489k88 : fixed f489 128 88=213778210918499 :=
  step p489k80 (by decide +kernel : part f489 128 80 8=18906691554554)

private theorem p489k96 : fixed f489 128 96=243376269965944 :=
  step p489k88 (by decide +kernel : part f489 128 88 8=29598059047445)

private theorem p489k104 : fixed f489 128 104=314229830424872 :=
  step p489k96 (by decide +kernel : part f489 128 96 8=70853560458928)

private theorem p489k112 : fixed f489 128 112=540653728300465 :=
  step p489k104 (by decide +kernel : part f489 128 104 8=226423897875593)

theorem n489 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0) 128 112=540653728300465 := f489_eq ▸ p489k112

private def f490 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (18186739) 320000), (Rat.mk' (1185144301) 15625000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f490_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f490 := by decide +kernel

private theorem p490k8 : fixed f490 64 8=331088586504 :=
  step (rfl : fixed f490 64 0=0) (by decide +kernel : part f490 64 0 8=331088586504)

private theorem p490k16 : fixed f490 64 16=2789468471523 :=
  step p490k8 (by decide +kernel : part f490 64 8 8=2458379885019)

private theorem p490k24 : fixed f490 64 24=5980934791288 :=
  step p490k16 (by decide +kernel : part f490 64 16 8=3191466319765)

private theorem p490k32 : fixed f490 64 32=7963621866876 :=
  step p490k24 (by decide +kernel : part f490 64 24 8=1982687075588)

private theorem p490k40 : fixed f490 64 40=9163174228730 :=
  step p490k32 (by decide +kernel : part f490 64 32 8=1199552361854)

private theorem p490k48 : fixed f490 64 48=10811877924167 :=
  step p490k40 (by decide +kernel : part f490 64 40 8=1648703695437)

private theorem p490k56 : fixed f490 64 56=23761292007144 :=
  step p490k48 (by decide +kernel : part f490 64 48 8=12949414082977)

theorem n490 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 56=23761292007144 := f490_eq ▸ p490k56

private def f491 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (3346109) 80000), (Rat.mk' (1185144301) 15625000), (Rat.mk' (1) 2), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f491_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f491 := by decide +kernel

private theorem p491k8 : fixed f491 128 8=391846754277 :=
  step (rfl : fixed f491 128 0=0) (by decide +kernel : part f491 128 0 8=391846754277)

private theorem p491k16 : fixed f491 128 16=5413418107858 :=
  step p491k8 (by decide +kernel : part f491 128 8 8=5021571353581)

private theorem p491k24 : fixed f491 128 24=21609783138921 :=
  step p491k16 (by decide +kernel : part f491 128 16 8=16196365031063)

private theorem p491k32 : fixed f491 128 32=50060832481816 :=
  step p491k24 (by decide +kernel : part f491 128 24 8=28451049342895)

private theorem p491k40 : fixed f491 128 40=85107139201533 :=
  step p491k32 (by decide +kernel : part f491 128 32 8=35046306719717)

private theorem p491k48 : fixed f491 128 48=119442776811127 :=
  step p491k40 (by decide +kernel : part f491 128 40 8=34335637609594)

private theorem p491k56 : fixed f491 128 56=148612768511528 :=
  step p491k48 (by decide +kernel : part f491 128 48 8=29169991700401)

private theorem p491k64 : fixed f491 128 64=171744291190012 :=
  step p491k56 (by decide +kernel : part f491 128 56 8=23131522678484)

private theorem p491k72 : fixed f491 128 72=190133033280309 :=
  step p491k64 (by decide +kernel : part f491 128 64 8=18388742090297)

private theorem p491k80 : fixed f491 128 80=205914899650287 :=
  step p491k72 (by decide +kernel : part f491 128 72 8=15781866369978)

private theorem p491k88 : fixed f491 128 88=221748526780382 :=
  step p491k80 (by decide +kernel : part f491 128 80 8=15833627130095)

private theorem p491k96 : fixed f491 128 96=242004553233258 :=
  step p491k88 (by decide +kernel : part f491 128 88 8=20256026452876)

private theorem p491k104 : fixed f491 128 104=278363847088748 :=
  step p491k96 (by decide +kernel : part f491 128 96 8=36359293855490)

private theorem p491k112 : fixed f491 128 112=380126087115230 :=
  step p491k104 (by decide +kernel : part f491 128 104 8=101762240026482)

private theorem p491k114 : fixed f491 128 114=436665652274730 :=
  step p491k112 (by decide +kernel : part f491 128 112 2=56539565159500)

theorem n491 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(31/32),(49219/50000)⟩,⟨(1/2),(11/20)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 128 114=436665652274730 := f491_eq ▸ p491k114

private def f494 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1121549) 20000), (Rat.mk' (9794581) 100000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f494_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ : Slab).box) 0=f494 := by decide +kernel

private theorem p494k8 : fixed f494 64 8=331750960732 :=
  step (rfl : fixed f494 64 0=0) (by decide +kernel : part f494 64 0 8=331750960732)

private theorem p494k16 : fixed f494 64 16=2767419870448 :=
  step p494k8 (by decide +kernel : part f494 64 8 8=2435668909716)

private theorem p494k24 : fixed f494 64 24=5675611642447 :=
  step p494k16 (by decide +kernel : part f494 64 16 8=2908191771999)

private theorem p494k32 : fixed f494 64 32=7058704698059 :=
  step p494k24 (by decide +kernel : part f494 64 24 8=1383093055612)

private theorem p494k40 : fixed f494 64 40=7530697345596 :=
  step p494k32 (by decide +kernel : part f494 64 32 8=471992647537)

private theorem p494k48 : fixed f494 64 48=7807814307078 :=
  step p494k40 (by decide +kernel : part f494 64 40 8=277116961482)

private theorem p494k56 : fixed f494 64 56=9978205459165 :=
  step p494k48 (by decide +kernel : part f494 64 48 8=2170391152087)

private theorem p494k57 : fixed f494 64 57=12006956306325 :=
  step p494k56 (by decide +kernel : part f494 64 56 1=2028750847160)

theorem n494 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ : Slab).box) 0) 64 57=12006956306325 := f494_eq ▸ p494k57

private def f497 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (21636229429) 250000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f497_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0=f497 := by decide +kernel

private theorem p497k8 : fixed f497 64 8=332150643817 :=
  step (rfl : fixed f497 64 0=0) (by decide +kernel : part f497 64 0 8=332150643817)

private theorem p497k16 : fixed f497 64 16=2823295792454 :=
  step p497k8 (by decide +kernel : part f497 64 8 8=2491145148637)

private theorem p497k24 : fixed f497 64 24=6114944960908 :=
  step p497k16 (by decide +kernel : part f497 64 16 8=3291649168454)

private theorem p497k32 : fixed f497 64 32=8207779962551 :=
  step p497k24 (by decide +kernel : part f497 64 24 8=2092835001643)

private theorem p497k40 : fixed f497 64 40=9503590642726 :=
  step p497k32 (by decide +kernel : part f497 64 32 8=1295810680175)

private theorem p497k48 : fixed f497 64 48=11308428950253 :=
  step p497k40 (by decide +kernel : part f497 64 40 8=1804838307527)

private theorem p497k56 : fixed f497 64 56=26049658486981 :=
  step p497k48 (by decide +kernel : part f497 64 48 8=14741229536728)

theorem n497 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,1,2⟩ : Slab).box) 0) 64 56=26049658486981 := f497_eq ▸ p497k56

private def f499 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (21636229429) 250000000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f499_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0=f499 := by decide +kernel

private theorem p499k8 : fixed f499 32 8=190477301715 :=
  step (rfl : fixed f499 32 0=0) (by decide +kernel : part f499 32 0 8=190477301715)

private theorem p499k16 : fixed f499 32 16=577583256778 :=
  step p499k8 (by decide +kernel : part f499 32 8 8=387105955063)

private theorem p499k24 : fixed f499 32 24=825151766537 :=
  step p499k16 (by decide +kernel : part f499 32 16 8=247568509759)

private theorem p499k28 : fixed f499 32 28=2094924278211 :=
  step p499k24 (by decide +kernel : part f499 32 24 4=1269772511674)

theorem n499 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,2,4⟩ : Slab).box) 0) 32 28=2094924278211 := f499_eq ▸ p499k28

end Borcea.HighDrift.Light.Ninety299
