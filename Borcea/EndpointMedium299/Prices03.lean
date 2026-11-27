import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1706 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (4822828384428110979) 62500000000000000), (Rat.mk' (214221) 2048), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1706_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4217/5000)=f1706 := by decide +kernel

private theorem p1706k8 : fixed f1706 128 8=395970224102 :=
  step (rfl : fixed f1706 128 0=0) (by decide +kernel : part f1706 128 0 8=395970224102)

private theorem p1706k16 : fixed f1706 128 16=5663212704313 :=
  step p1706k8 (by decide +kernel : part f1706 128 8 8=5267242480211)

private theorem p1706k24 : fixed f1706 128 24=23926527935656 :=
  step p1706k16 (by decide +kernel : part f1706 128 16 8=18263315231343)

private theorem p1706k32 : fixed f1706 128 32=59772145226408 :=
  step p1706k24 (by decide +kernel : part f1706 128 24 8=35845617290752)

private theorem p1706k40 : fixed f1706 128 40=111168013648289 :=
  step p1706k32 (by decide +kernel : part f1706 128 32 8=51395868421881)

private theorem p1706k48 : fixed f1706 128 48=172313730745161 :=
  step p1706k40 (by decide +kernel : part f1706 128 40 8=61145717096872)

private theorem p1706k56 : fixed f1706 128 56=237916354498216 :=
  step p1706k48 (by decide +kernel : part f1706 128 48 8=65602623753055)

private theorem p1706k64 : fixed f1706 128 64=305253409467779 :=
  step p1706k56 (by decide +kernel : part f1706 128 56 8=67337054969563)

private theorem p1706k72 : fixed f1706 128 72=373774972242835 :=
  step p1706k64 (by decide +kernel : part f1706 128 64 8=68521562775056)

private theorem p1706k80 : fixed f1706 128 80=415462639823830 :=
  step p1706k72 (by decide +kernel : part f1706 128 72 8=41687667580995)

private theorem p1706k88 : fixed f1706 128 88=428921269415414 :=
  step p1706k80 (by decide +kernel : part f1706 128 80 8=13458629591584)

private theorem p1706k96 : fixed f1706 128 96=442501249148372 :=
  step p1706k88 (by decide +kernel : part f1706 128 88 8=13579979732958)

private theorem p1706k101 : fixed f1706 128 101=455988142257077 :=
  step p1706k96 (by decide +kernel : part f1706 128 96 5=13486893108705)

theorem n1706 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4217/5000)) 128 101=455988142257077 := f1706_eq ▸ p1706k101

private def f1707 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (112909025722397247) 1250000000000000), (Rat.mk' (30603) 256), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1707_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4217/5000)=f1707 := by decide +kernel

private theorem p1707k8 : fixed f1707 64 8=350551747436 :=
  step (rfl : fixed f1707 64 0=0) (by decide +kernel : part f1707 64 0 8=350551747436)

private theorem p1707k16 : fixed f1707 64 16=3513413591780 :=
  step p1707k8 (by decide +kernel : part f1707 64 8 8=3162861844344)

private theorem p1707k24 : fixed f1707 64 24=9483261061159 :=
  step p1707k16 (by decide +kernel : part f1707 64 16 8=5969847469379)

private theorem p1707k32 : fixed f1707 64 32=15837609945417 :=
  step p1707k24 (by decide +kernel : part f1707 64 24 8=6354348884258)

private theorem p1707k40 : fixed f1707 64 40=20494243326106 :=
  step p1707k32 (by decide +kernel : part f1707 64 32 8=4656633380689)

private theorem p1707k48 : fixed f1707 64 48=21358429162119 :=
  step p1707k40 (by decide +kernel : part f1707 64 40 8=864185836013)

private theorem p1707k51 : fixed f1707 64 51=21928641519505 :=
  step p1707k48 (by decide +kernel : part f1707 64 48 3=570212357386)

theorem n1707 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4217/5000)) 64 51=21928641519505 := f1707_eq ▸ p1707k51

private def f1709 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (247053670363136) 3814697265625), (Rat.mk' (30603) 256), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1709_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2029/2500)=f1709 := by decide +kernel

private theorem p1709k8 : fixed f1709 32 8=240293270456 :=
  step (rfl : fixed f1709 32 0=0) (by decide +kernel : part f1709 32 0 8=240293270456)

private theorem p1709k16 : fixed f1709 32 16=915293348989 :=
  step p1709k8 (by decide +kernel : part f1709 32 8 8=675000078533)

private theorem p1709k24 : fixed f1709 32 24=1167004132823 :=
  step p1709k16 (by decide +kernel : part f1709 32 16 8=251710783834)

private theorem p1709k26 : fixed f1709 32 26=1330379662725 :=
  step p1709k24 (by decide +kernel : part f1709 32 24 2=163375529902)

theorem n1709 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2029/2500)) 32 26=1330379662725 := f1709_eq ▸ p1709k26

private def f1712 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (10623691862784) 152587890625), (Rat.mk' (2721101067) 25000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (2436918789) 2500000000)⟩

private theorem f1712_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (1683/2000)=f1712 := by decide +kernel

private theorem p1712k8 : fixed f1712 128 8=394584566907 :=
  step (rfl : fixed f1712 128 0=0) (by decide +kernel : part f1712 128 0 8=394584566907)

private theorem p1712k16 : fixed f1712 128 16=5581755680854 :=
  step p1712k8 (by decide +kernel : part f1712 128 8 8=5187171113947)

private theorem p1712k24 : fixed f1712 128 24=23208513092618 :=
  step p1712k16 (by decide +kernel : part f1712 128 16 8=17626757411764)

private theorem p1712k32 : fixed f1712 128 32=56972220477191 :=
  step p1712k24 (by decide +kernel : part f1712 128 24 8=33763707384573)

private theorem p1712k40 : fixed f1712 128 40=104353389349036 :=
  step p1712k32 (by decide +kernel : part f1712 128 32 8=47381168871845)

private theorem p1712k48 : fixed f1712 128 48=160189887636240 :=
  step p1712k40 (by decide +kernel : part f1712 128 40 8=55836498287204)

private theorem p1712k56 : fixed f1712 128 56=220894441233864 :=
  step p1712k48 (by decide +kernel : part f1712 128 48 8=60704553597624)

private theorem p1712k64 : fixed f1712 128 64=286228028597246 :=
  step p1712k56 (by decide +kernel : part f1712 128 56 8=65333587363382)

private theorem p1712k72 : fixed f1712 128 72=359152177754778 :=
  step p1712k64 (by decide +kernel : part f1712 128 64 8=72924149157532)

private theorem p1712k80 : fixed f1712 128 80=416127493684839 :=
  step p1712k72 (by decide +kernel : part f1712 128 72 8=56975315930061)

private theorem p1712k88 : fixed f1712 128 88=436822309589237 :=
  step p1712k80 (by decide +kernel : part f1712 128 80 8=20694815904398)

private theorem p1712k96 : fixed f1712 128 96=457778171217517 :=
  step p1712k88 (by decide +kernel : part f1712 128 88 8=20955861628280)

private theorem p1712k100 : fixed f1712 128 100=473302274684606 :=
  step p1712k96 (by decide +kernel : part f1712 128 96 4=15524103467089)

theorem n1712 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (1683/2000)) 128 100=473302274684606 := f1712_eq ▸ p1712k100

private def f1713 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (256456208642816) 3814697265625), (Rat.mk' (2721101067) 25000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1713_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (8269/10000)=f1713 := by decide +kernel

private theorem p1713k8 : fixed f1713 64 8=346773187132 :=
  step (rfl : fixed f1713 64 0=0) (by decide +kernel : part f1713 64 0 8=346773187132)

private theorem p1713k16 : fixed f1713 64 16=3374722445739 :=
  step p1713k8 (by decide +kernel : part f1713 64 8 8=3027949258607)

private theorem p1713k24 : fixed f1713 64 24=8917615581244 :=
  step p1713k16 (by decide +kernel : part f1713 64 16 8=5542893135505)

private theorem p1713k32 : fixed f1713 64 32=15299583836041 :=
  step p1713k24 (by decide +kernel : part f1713 64 24 8=6381968254797)

private theorem p1713k40 : fixed f1713 64 40=23736347162769 :=
  step p1713k32 (by decide +kernel : part f1713 64 32 8=8436763326728)

private theorem p1713k48 : fixed f1713 64 48=27477178115337 :=
  step p1713k40 (by decide +kernel : part f1713 64 40 8=3740830952568)

private theorem p1713k50 : fixed f1713 64 50=28912832293426 :=
  step p1713k48 (by decide +kernel : part f1713 64 48 2=1435654178089)

theorem n1713 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (8269/10000)) 64 50=28912832293426 := f1713_eq ▸ p1713k50

private def f1715 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (18534909996478873179) 250000000000000000), (Rat.mk' (30603) 256), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (7938837) 8000000)⟩

private theorem f1715_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (8267/10000)=f1715 := by decide +kernel

private theorem p1715k8 : fixed f1715 128 8=393622734280 :=
  step (rfl : fixed f1715 128 0=0) (by decide +kernel : part f1715 128 0 8=393622734280)

private theorem p1715k16 : fixed f1715 128 16=5524797949984 :=
  step p1715k8 (by decide +kernel : part f1715 128 8 8=5131175215704)

private theorem p1715k24 : fixed f1715 128 24=22700727644714 :=
  step p1715k16 (by decide +kernel : part f1715 128 16 8=17175929694730)

private theorem p1715k32 : fixed f1715 128 32=54950024101532 :=
  step p1715k24 (by decide +kernel : part f1715 128 24 8=32249296456818)

private theorem p1715k40 : fixed f1715 128 40=99233015662754 :=
  step p1715k32 (by decide +kernel : part f1715 128 32 8=44282991561222)

private theorem p1715k48 : fixed f1715 128 48=150413606426297 :=
  step p1715k40 (by decide +kernel : part f1715 128 40 8=51180590763543)

private theorem p1715k56 : fixed f1715 128 56=205341562404499 :=
  step p1715k48 (by decide +kernel : part f1715 128 48 8=54927955978202)

private theorem p1715k64 : fixed f1715 128 64=264278356215255 :=
  step p1715k56 (by decide +kernel : part f1715 128 56 8=58936793810756)

private theorem p1715k72 : fixed f1715 128 72=330597247227398 :=
  step p1715k64 (by decide +kernel : part f1715 128 64 8=66318891012143)

private theorem p1715k80 : fixed f1715 128 80=378774672404327 :=
  step p1715k72 (by decide +kernel : part f1715 128 72 8=48177425176929)

private theorem p1715k88 : fixed f1715 128 88=395279691511510 :=
  step p1715k80 (by decide +kernel : part f1715 128 80 8=16505019107183)

private theorem p1715k96 : fixed f1715 128 96=412195271780804 :=
  step p1715k88 (by decide +kernel : part f1715 128 88 8=16915580269294)

private theorem p1715k101 : fixed f1715 128 101=428871406382343 :=
  step p1715k96 (by decide +kernel : part f1715 128 96 5=16676134601539)

theorem n1715 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (8267/10000)) 128 101=428871406382343 := f1715_eq ▸ p1715k101

private def f1716 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (1116499930297678251) 15625000000000000), (Rat.mk' (30603) 256), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1716_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (2029/2500)=f1716 := by decide +kernel

private theorem p1716k8 : fixed f1716 64 8=343171741694 :=
  step (rfl : fixed f1716 64 0=0) (by decide +kernel : part f1716 64 0 8=343171741694)

private theorem p1716k16 : fixed f1716 64 16=3242551965540 :=
  step p1716k8 (by decide +kernel : part f1716 64 8 8=2899380223846)

private theorem p1716k24 : fixed f1716 64 24=8273525903527 :=
  step p1716k16 (by decide +kernel : part f1716 64 16 8=5030973937987)

private theorem p1716k32 : fixed f1716 64 32=13755288445499 :=
  step p1716k24 (by decide +kernel : part f1716 64 24 8=5481762541972)

private theorem p1716k40 : fixed f1716 64 40=20872248673398 :=
  step p1716k32 (by decide +kernel : part f1716 64 32 8=7116960227899)

private theorem p1716k48 : fixed f1716 64 48=23956634303257 :=
  step p1716k40 (by decide +kernel : part f1716 64 40 8=3084385629859)

private theorem p1716k51 : fixed f1716 64 51=25959326855419 :=
  step p1716k48 (by decide +kernel : part f1716 64 48 3=2002692552162)

theorem n1716 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (2029/2500)) 64 51=25959326855419 := f1716_eq ▸ p1716k51

private def f1735 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (16392702096797824811) 250000000000000000), (Rat.mk' (67459167139) 800000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (732034733) 1250000000)⟩

private theorem f1735_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4541/5000)=f1735 := by decide +kernel

private theorem p1735k8 : fixed f1735 128 8=400571138361 :=
  step (rfl : fixed f1735 128 0=0) (by decide +kernel : part f1735 128 0 8=400571138361)

private theorem p1735k16 : fixed f1735 128 16=5944026839993 :=
  step p1735k8 (by decide +kernel : part f1735 128 8 8=5543455701632)

private theorem p1735k24 : fixed f1735 128 24=26556702033680 :=
  step p1735k16 (by decide +kernel : part f1735 128 16 8=20612675193687)

private theorem p1735k32 : fixed f1735 128 32=70843915116785 :=
  step p1735k24 (by decide +kernel : part f1735 128 24 8=44287213083105)

private theorem p1735k40 : fixed f1735 128 40=140469707274293 :=
  step p1735k32 (by decide +kernel : part f1735 128 32 8=69625792157508)

private theorem p1735k48 : fixed f1735 128 48=229395101089367 :=
  step p1735k40 (by decide +kernel : part f1735 128 40 8=88925393815074)

private theorem p1735k56 : fixed f1735 128 56=327160919087779 :=
  step p1735k48 (by decide +kernel : part f1735 128 48 8=97765817998412)

private theorem p1735k64 : fixed f1735 128 64=423024940525561 :=
  step p1735k56 (by decide +kernel : part f1735 128 56 8=95864021437782)

private theorem p1735k72 : fixed f1735 128 72=508476074134871 :=
  step p1735k64 (by decide +kernel : part f1735 128 64 8=85451133609310)

private theorem p1735k80 : fixed f1735 128 80=569927956060778 :=
  step p1735k72 (by decide +kernel : part f1735 128 72 8=61451881925907)

private theorem p1735k88 : fixed f1735 128 88=593499481283519 :=
  step p1735k80 (by decide +kernel : part f1735 128 80 8=23571525222741)

private theorem p1735k96 : fixed f1735 128 96=615670900974463 :=
  step p1735k88 (by decide +kernel : part f1735 128 88 8=22171419690944)

theorem n1735 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4541/5000)) 128 96=615670900974463 := f1735_eq ▸ p1735k96

private def f1736 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (712726178121644557) 10000000000000000), (Rat.mk' (36324166921) 400000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (732034733) 1250000000)⟩

private theorem f1736_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4541/5000)=f1736 := by decide +kernel

private theorem p1736k8 : fixed f1736 64 8=371946440689 :=
  step (rfl : fixed f1736 64 0=0) (by decide +kernel : part f1736 64 0 8=371946440689)

private theorem p1736k16 : fixed f1736 64 16=4360703686162 :=
  step p1736k8 (by decide +kernel : part f1736 64 8 8=3988757245473)

private theorem p1736k24 : fixed f1736 64 24=13845204614884 :=
  step p1736k16 (by decide +kernel : part f1736 64 16 8=9484500928722)

private theorem p1736k32 : fixed f1736 64 32=25036658941994 :=
  step p1736k24 (by decide +kernel : part f1736 64 24 8=11191454327110)

private theorem p1736k40 : fixed f1736 64 40=33080174106808 :=
  step p1736k32 (by decide +kernel : part f1736 64 32 8=8043515164814)

private theorem p1736k48 : fixed f1736 64 48=35377705413179 :=
  step p1736k40 (by decide +kernel : part f1736 64 40 8=2297531306371)

theorem n1736 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4541/5000)) 64 48=35377705413179 := f1736_eq ▸ p1736k48

private def f1738 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (64377787406515989731) 1000000000000000000), (Rat.mk' (67459167139) 800000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1738_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8999/10000)=f1738 := by decide +kernel

private theorem p1738k8 : fixed f1738 128 8=399467761449 :=
  step (rfl : fixed f1738 128 0=0) (by decide +kernel : part f1738 128 0 8=399467761449)

private theorem p1738k16 : fixed f1738 128 16=5875598745715 :=
  step p1738k8 (by decide +kernel : part f1738 128 8 8=5476130984266)

private theorem p1738k24 : fixed f1738 128 24=25903873930060 :=
  step p1738k16 (by decide +kernel : part f1738 128 16 8=20028275184345)

private theorem p1738k32 : fixed f1738 128 32=68039284966540 :=
  step p1738k24 (by decide +kernel : part f1738 128 24 8=42135411036480)

private theorem p1738k40 : fixed f1738 128 40=132907771438636 :=
  step p1738k32 (by decide +kernel : part f1738 128 32 8=64868486472096)

private theorem p1738k48 : fixed f1738 128 48=214521400927875 :=
  step p1738k40 (by decide +kernel : part f1738 128 40 8=81613629489239)

private theorem p1738k56 : fixed f1738 128 56=304030508438969 :=
  step p1738k48 (by decide +kernel : part f1738 128 48 8=89509107511094)

private theorem p1738k64 : fixed f1738 128 64=393297706391364 :=
  step p1738k56 (by decide +kernel : part f1738 128 56 8=89267197952395)

private theorem p1738k72 : fixed f1738 128 72=476299625828329 :=
  step p1738k64 (by decide +kernel : part f1738 128 64 8=83001919436965)

private theorem p1738k80 : fixed f1738 128 80=540433046629178 :=
  step p1738k72 (by decide +kernel : part f1738 128 72 8=64133420800849)

private theorem p1738k88 : fixed f1738 128 88=566058735324346 :=
  step p1738k80 (by decide +kernel : part f1738 128 80 8=25625688695168)

private theorem p1738k96 : fixed f1738 128 96=590802880305973 :=
  step p1738k88 (by decide +kernel : part f1738 128 88 8=24744144981627)

theorem n1738 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8999/10000)) 128 96=590802880305973 := f1738_eq ▸ p1738k96

private def f1739 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (2799034235065912597) 40000000000000000), (Rat.mk' (36324166921) 400000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1739_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8999/10000)=f1739 := by decide +kernel

private theorem p1739k8 : fixed f1739 64 8=367710642191 :=
  step (rfl : fixed f1739 64 0=0) (by decide +kernel : part f1739 64 0 8=367710642191)

private theorem p1739k16 : fixed f1739 64 16=4182747223873 :=
  step p1739k8 (by decide +kernel : part f1739 64 8 8=3815036581682)

private theorem p1739k24 : fixed f1739 64 24=12914197104173 :=
  step p1739k16 (by decide +kernel : part f1739 64 16 8=8731449880300)

private theorem p1739k32 : fixed f1739 64 32=23210767776152 :=
  step p1739k24 (by decide +kernel : part f1739 64 24 8=10296570671979)

private theorem p1739k40 : fixed f1739 64 40=31287871283184 :=
  step p1739k32 (by decide +kernel : part f1739 64 32 8=8077103507032)

private theorem p1739k48 : fixed f1739 64 48=33834614621628 :=
  step p1739k40 (by decide +kernel : part f1739 64 40 8=2546743338444)

theorem n1739 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8999/10000)) 64 48=33834614621628 := f1739_eq ▸ p1739k48

private def f1741 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (3886198930430095851) 62500000000000000), (Rat.mk' (36324166921) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1741_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (2211/2500)=f1741 := by decide +kernel

private theorem p1741k8 : fixed f1741 32 8=268334036686 :=
  step (rfl : fixed f1741 32 0=0) (by decide +kernel : part f1741 32 0 8=268334036686)

private theorem p1741k16 : fixed f1741 32 16=1304287171230 :=
  step p1741k8 (by decide +kernel : part f1741 32 8 8=1035953134544)

private theorem p1741k24 : fixed f1741 32 24=1969119925227 :=
  step p1741k16 (by decide +kernel : part f1741 32 16 8=664832753997)

theorem n1741 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (2211/2500)) 32 24=1969119925227 := f1741_eq ▸ p1741k24

private def f1744 : Frame := ⟨(Rat.mk' (53009) 100000), (Rat.mk' (3942647744632178699) 62500000000000000), (Rat.mk' (255705821371) 3200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (3952681497) 5000000000)⟩

private theorem f1744_eq : frame ⟨⟨(51563/100000),(53009/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (2227/2500)=f1744 := by decide +kernel

private theorem p1744k8 : fixed f1744 64 8=367516401567 :=
  step (rfl : fixed f1744 64 0=0) (by decide +kernel : part f1744 64 0 8=367516401567)

private theorem p1744k16 : fixed f1744 64 16=4208649223385 :=
  step p1744k8 (by decide +kernel : part f1744 64 8 8=3841132821818)

private theorem p1744k24 : fixed f1744 64 24=13292683883472 :=
  step p1744k16 (by decide +kernel : part f1744 64 16 8=9084034660087)

private theorem p1744k32 : fixed f1744 64 32=25267006290572 :=
  step p1744k24 (by decide +kernel : part f1744 64 24 8=11974322407100)

private theorem p1744k40 : fixed f1744 64 40=36566277502713 :=
  step p1744k32 (by decide +kernel : part f1744 64 32 8=11299271212141)

private theorem p1744k48 : fixed f1744 64 48=40524919401052 :=
  step p1744k40 (by decide +kernel : part f1744 64 40 8=3958641898339)

theorem n1744 : fixed (frame ⟨⟨(51563/100000),(53009/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (2227/2500)) 64 48=40524919401052 := f1744_eq ▸ p1744k48

private def f1745 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (4107219340667256099) 62500000000000000), (Rat.mk' (67459167139) 800000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1995005091) 2500000000)⟩

private theorem f1745_eq : frame ⟨⟨(53009/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (2211/2500)=f1745 := by decide +kernel

private theorem p1745k8 : fixed f1745 64 8=365858106955 :=
  step (rfl : fixed f1745 64 0=0) (by decide +kernel : part f1745 64 0 8=365858106955)

private theorem p1745k16 : fixed f1745 64 16=4136053193424 :=
  step p1745k8 (by decide +kernel : part f1745 64 8 8=3770195086469)

private theorem p1745k24 : fixed f1745 64 24=12864644436424 :=
  step p1745k16 (by decide +kernel : part f1745 64 16 8=8728591243000)

private theorem p1745k32 : fixed f1745 64 32=24152787818904 :=
  step p1745k24 (by decide +kernel : part f1745 64 24 8=11288143382480)

private theorem p1745k40 : fixed f1745 64 40=34544503938033 :=
  step p1745k32 (by decide +kernel : part f1745 64 32 8=10391716119129)

private theorem p1745k48 : fixed f1745 64 48=37986237903334 :=
  step p1745k40 (by decide +kernel : part f1745 64 40 8=3441733965301)

theorem n1745 : fixed (frame ⟨⟨(53009/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (2211/2500)) 64 48=37986237903334 := f1745_eq ▸ p1745k48

private def f1746 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (168965170888265037) 2500000000000000), (Rat.mk' (36324166921) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (1995005091) 2500000000)⟩

private theorem f1746_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (2211/2500)=f1746 := by decide +kernel

private theorem p1746k8 : fixed f1746 64 8=364625970382 :=
  step (rfl : fixed f1746 64 0=0) (by decide +kernel : part f1746 64 0 8=364625970382)

private theorem p1746k16 : fixed f1746 64 16=4081301207356 :=
  step p1746k8 (by decide +kernel : part f1746 64 8 8=3716675236974)

private theorem p1746k24 : fixed f1746 64 24=12528245589571 :=
  step p1746k16 (by decide +kernel : part f1746 64 16 8=8446944382215)

private theorem p1746k32 : fixed f1746 64 32=23210126661530 :=
  step p1746k24 (by decide +kernel : part f1746 64 24 8=10681881071959)

private theorem p1746k40 : fixed f1746 64 40=32809914371874 :=
  step p1746k32 (by decide +kernel : part f1746 64 32 8=9599787710344)

private theorem p1746k48 : fixed f1746 64 48=35825205498237 :=
  step p1746k40 (by decide +kernel : part f1746 64 40 8=3015291126363)

theorem n1746 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (2211/2500)) 64 48=35825205498237 := f1746_eq ▸ p1746k48

private def f1748 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (1507172280420106783) 20000000000000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1748_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8999/10000)=f1748 := by decide +kernel

private theorem p1748k8 : fixed f1748 128 8=399162093090 :=
  step (rfl : fixed f1748 128 0=0) (by decide +kernel : part f1748 128 0 8=399162093090)

private theorem p1748k16 : fixed f1748 128 16=5856748691720 :=
  step p1748k8 (by decide +kernel : part f1748 128 8 8=5457586598630)

private theorem p1748k24 : fixed f1748 128 24=25703540014510 :=
  step p1748k16 (by decide +kernel : part f1748 128 16 8=19846791322790)

private theorem p1748k32 : fixed f1748 128 32=67036844428143 :=
  step p1748k24 (by decide +kernel : part f1748 128 24 8=41333304413633)

private theorem p1748k40 : fixed f1748 128 40=129730721758809 :=
  step p1748k32 (by decide +kernel : part f1748 128 32 8=62693877330666)

private theorem p1748k48 : fixed f1748 128 48=206931543730794 :=
  step p1748k40 (by decide +kernel : part f1748 128 40 8=77200821971985)

private theorem p1748k56 : fixed f1748 128 56=289092633731670 :=
  step p1748k48 (by decide +kernel : part f1748 128 48 8=82161090000876)

private theorem p1748k64 : fixed f1748 128 64=367720901641391 :=
  step p1748k56 (by decide +kernel : part f1748 128 56 8=78628267909721)

private theorem p1748k72 : fixed f1748 128 72=436857584333072 :=
  step p1748k64 (by decide +kernel : part f1748 128 64 8=69136682691681)

private theorem p1748k80 : fixed f1748 128 80=476730140016446 :=
  step p1748k72 (by decide +kernel : part f1748 128 72 8=39872555683374)

private theorem p1748k88 : fixed f1748 128 88=488628139027618 :=
  step p1748k80 (by decide +kernel : part f1748 128 80 8=11897999011172)

private theorem p1748k96 : fixed f1748 128 96=499289019412329 :=
  step p1748k88 (by decide +kernel : part f1748 128 88 8=10660880384711)

theorem n1748 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8999/10000)) 128 96=499289019412329 := f1748_eq ▸ p1748k96

private def f1749 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (90981245862911943) 1250000000000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1995005091) 2500000000)⟩

private theorem f1749_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (2211/2500)=f1749 := by decide +kernel

private theorem p1749k8 : fixed f1749 64 8=361228889630 :=
  step (rfl : fixed f1749 64 0=0) (by decide +kernel : part f1749 64 0 8=361228889630)

private theorem p1749k16 : fixed f1749 64 16=3933446329592 :=
  step p1749k8 (by decide +kernel : part f1749 64 8 8=3572217439962)

private theorem p1749k24 : fixed f1749 64 24=11646060584615 :=
  step p1749k16 (by decide +kernel : part f1749 64 16 8=7712614255023)

private theorem p1749k32 : fixed f1749 64 32=20810720327705 :=
  step p1749k24 (by decide +kernel : part f1749 64 24 8=9164659743090)

private theorem p1749k40 : fixed f1749 64 40=28517493361977 :=
  step p1749k32 (by decide +kernel : part f1749 64 32 8=7706773034272)

private theorem p1749k48 : fixed f1749 64 48=30606041505337 :=
  step p1749k40 (by decide +kernel : part f1749 64 40 8=2088548143360)

theorem n1749 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (2211/2500)) 64 48=30606041505337 := f1749_eq ▸ p1749k48

private def f1754 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (17822355841180473219) 250000000000000000), (Rat.mk' (36528128) 390625), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (46608243) 78125000)⟩

private theorem f1754_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8967/10000)=f1754 := by decide +kernel

private theorem p1754k8 : fixed f1754 128 8=399774389715 :=
  step (rfl : fixed f1754 128 0=0) (by decide +kernel : part f1754 128 0 8=399774389715)

private theorem p1754k16 : fixed f1754 128 16=5893315773459 :=
  step p1754k8 (by decide +kernel : part f1754 128 8 8=5493541383744)

private theorem p1754k24 : fixed f1754 128 24=26055270398847 :=
  step p1754k16 (by decide +kernel : part f1754 128 16 8=20161954625388)

private theorem p1754k32 : fixed f1754 128 32=68573702111776 :=
  step p1754k24 (by decide +kernel : part f1754 128 24 8=42518431712929)

private theorem p1754k40 : fixed f1754 128 40=133903937373696 :=
  step p1754k32 (by decide +kernel : part f1754 128 32 8=65330235261920)

private theorem p1754k48 : fixed f1754 128 48=215248101200863 :=
  step p1754k40 (by decide +kernel : part f1754 128 40 8=81344163827167)

private theorem p1754k56 : fixed f1754 128 56=302379247794705 :=
  step p1754k48 (by decide +kernel : part f1754 128 48 8=87131146593842)

private theorem p1754k64 : fixed f1754 128 64=385699807161955 :=
  step p1754k56 (by decide +kernel : part f1754 128 56 8=83320559367250)

private theorem p1754k72 : fixed f1754 128 72=458245501992369 :=
  step p1754k64 (by decide +kernel : part f1754 128 64 8=72545694830414)

private theorem p1754k80 : fixed f1754 128 80=507293955627368 :=
  step p1754k72 (by decide +kernel : part f1754 128 72 8=49048453634999)

private theorem p1754k88 : fixed f1754 128 88=524384149372015 :=
  step p1754k80 (by decide +kernel : part f1754 128 80 8=17090193744647)

private theorem p1754k96 : fixed f1754 128 96=540640769500750 :=
  step p1754k88 (by decide +kernel : part f1754 128 88 8=16256620128735)

private theorem p1754k98 : fixed f1754 128 98=544622195540580 :=
  step p1754k96 (by decide +kernel : part f1754 128 96 2=3981426039830)

theorem n1754 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8967/10000)) 128 98=544622195540580 := f1754_eq ▸ p1754k98

private def f1755 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (774885036573064053) 10000000000000000), (Rat.mk' (39337984) 390625), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (46608243) 78125000)⟩

private theorem f1755_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8967/10000)=f1755 := by decide +kernel

private theorem p1755k8 : fixed f1755 64 8=368811557695 :=
  step (rfl : fixed f1755 64 0=0) (by decide +kernel : part f1755 64 0 8=368811557695)

private theorem p1755k16 : fixed f1755 64 16=4216590417501 :=
  step p1755k8 (by decide +kernel : part f1755 64 8 8=3847778859806)

private theorem p1755k24 : fixed f1755 64 24=12967112094820 :=
  step p1755k16 (by decide +kernel : part f1755 64 16 8=8750521677319)

private theorem p1755k32 : fixed f1755 64 32=22773449754660 :=
  step p1755k24 (by decide +kernel : part f1755 64 24 8=9806337659840)

private theorem p1755k40 : fixed f1755 64 40=29377542875657 :=
  step p1755k32 (by decide +kernel : part f1755 64 32 8=6604093120997)

private theorem p1755k48 : fixed f1755 64 48=31038383064137 :=
  step p1755k40 (by decide +kernel : part f1755 64 40 8=1660840188480)

private theorem p1755k49 : fixed f1755 64 49=31233345259517 :=
  step p1755k48 (by decide +kernel : part f1755 64 48 1=194962195380)

theorem n1755 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8967/10000)) 64 49=31233345259517 := f1755_eq ▸ p1755k49

private def f1757 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (4367581935632336291) 62500000000000000), (Rat.mk' (36528128) 390625), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1757_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4439/5000)=f1757 := by decide +kernel

private theorem p1757k8 : fixed f1757 128 8=398595230267 :=
  step (rfl : fixed f1757 128 0=0) (by decide +kernel : part f1757 128 0 8=398595230267)

private theorem p1757k16 : fixed f1757 128 16=5820922504898 :=
  step p1757k8 (by decide +kernel : part f1757 128 8 8=5422327274631)

private theorem p1757k24 : fixed f1757 128 24=25373799282658 :=
  step p1757k16 (by decide +kernel : part f1757 128 16 8=19552876777760)

private theorem p1757k32 : fixed f1757 128 32=65699164752454 :=
  step p1757k24 (by decide +kernel : part f1757 128 24 8=40325365469796)

private theorem p1757k40 : fixed f1757 128 40=126315676453695 :=
  step p1757k32 (by decide +kernel : part f1757 128 32 8=60616511701241)

private theorem p1757k48 : fixed f1757 128 48=200653674609108 :=
  step p1757k40 (by decide +kernel : part f1757 128 40 8=74337998155413)

private theorem p1757k56 : fixed f1757 128 56=280187106806303 :=
  step p1757k48 (by decide +kernel : part f1757 128 48 8=79533432197195)

private theorem p1757k64 : fixed f1757 128 64=357786358823447 :=
  step p1757k56 (by decide +kernel : part f1757 128 56 8=77599252017144)

private theorem p1757k72 : fixed f1757 128 72=428643151427114 :=
  step p1757k64 (by decide +kernel : part f1757 128 64 8=70856792603667)

private theorem p1757k80 : fixed f1757 128 80=480493559330022 :=
  step p1757k72 (by decide +kernel : part f1757 128 72 8=51850407902908)

private theorem p1757k88 : fixed f1757 128 88=499329986082933 :=
  step p1757k80 (by decide +kernel : part f1757 128 80 8=18836426752911)

private theorem p1757k96 : fixed f1757 128 96=517621798273364 :=
  step p1757k88 (by decide +kernel : part f1757 128 88 8=18291812190431)

private theorem p1757k98 : fixed f1757 128 98=523514829895894 :=
  step p1757k96 (by decide +kernel : part f1757 128 96 2=5893031622530)

theorem n1757 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ (4439/5000)) 128 98=523514829895894 := f1757_eq ▸ p1757k98

end Borcea.HighDrift.Light.Remaining299
