import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1786 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (14607297443586409) 156250000000000), (Rat.mk' (11239424) 78125), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1786_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4439/5000)=f1786 := by decide +kernel

private theorem p1786k8 : fixed f1786 64 8=360755481190 :=
  step (rfl : fixed f1786 64 0=0) (by decide +kernel : part f1786 64 0 8=360755481190)

private theorem p1786k16 : fixed f1786 64 16=3882303197624 :=
  step p1786k8 (by decide +kernel : part f1786 64 8 8=3521547716434)

private theorem p1786k24 : fixed f1786 64 24=11047582231279 :=
  step p1786k16 (by decide +kernel : part f1786 64 16 8=7165279033655)

private theorem p1786k32 : fixed f1786 64 32=18216605551109 :=
  step p1786k24 (by decide +kernel : part f1786 64 24 8=7169023319830)

private theorem p1786k40 : fixed f1786 64 40=22223882966149 :=
  step p1786k32 (by decide +kernel : part f1786 64 32 8=4007277415040)

private theorem p1786k48 : fixed f1786 64 48=22774262539807 :=
  step p1786k40 (by decide +kernel : part f1786 64 40 8=550379573658)

private theorem p1786k49 : fixed f1786 64 49=22866450484267 :=
  step p1786k48 (by decide +kernel : part f1786 64 48 1=92187944460)

theorem n1786 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4439/5000)) 64 49=22866450484267 := f1786_eq ▸ p1786k49

private def f1788 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (12997320837558849) 156250000000000), (Rat.mk' (5189166703) 40000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1995005091) 2500000000)⟩

private theorem f1788_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2211/2500)=f1788 := by decide +kernel

private theorem p1788k8 : fixed f1788 64 8=354544272419 :=
  step (rfl : fixed f1788 64 0=0) (by decide +kernel : part f1788 64 0 8=354544272419)

private theorem p1788k16 : fixed f1788 64 16=3655965346066 :=
  step p1788k8 (by decide +kernel : part f1788 64 8 8=3301421073647)

private theorem p1788k24 : fixed f1788 64 24=10092029758876 :=
  step p1788k16 (by decide +kernel : part f1788 64 16 8=6436064412810)

private theorem p1788k32 : fixed f1788 64 32=16845356163931 :=
  step p1788k24 (by decide +kernel : part f1788 64 24 8=6753326405055)

private theorem p1788k40 : fixed f1788 64 40=21826577348458 :=
  step p1788k32 (by decide +kernel : part f1788 64 32 8=4981221184527)

private theorem p1788k48 : fixed f1788 64 48=22830519768149 :=
  step p1788k40 (by decide +kernel : part f1788 64 40 8=1003942419691)

theorem n1788 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2211/2500)) 64 48=22830519768149 := f1788_eq ▸ p1788k48

private def f1789 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (56251694592313609) 625000000000000), (Rat.mk' (11239424) 78125), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (127020861) 156250000)⟩

private theorem f1789_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8711/10000)=f1789 := by decide +kernel

private theorem p1789k8 : fixed f1789 64 8=350408930627 :=
  step (rfl : fixed f1789 64 0=0) (by decide +kernel : part f1789 64 0 8=350408930627)

private theorem p1789k16 : fixed f1789 64 16=3497908313070 :=
  step p1789k8 (by decide +kernel : part f1789 64 8 8=3147499382443)

private theorem p1789k24 : fixed f1789 64 24=9310436148770 :=
  step p1789k16 (by decide +kernel : part f1789 64 16 8=5812527835700)

private theorem p1789k32 : fixed f1789 64 32=15122342840418 :=
  step p1789k24 (by decide +kernel : part f1789 64 24 8=5811906691648)

private theorem p1789k40 : fixed f1789 64 40=19170544435722 :=
  step p1789k32 (by decide +kernel : part f1789 64 32 8=4048201595304)

private theorem p1789k48 : fixed f1789 64 48=19870854189088 :=
  step p1789k40 (by decide +kernel : part f1789 64 40 8=700309753366)

private theorem p1789k49 : fixed f1789 64 49=19988722917498 :=
  step p1789k48 (by decide +kernel : part f1789 64 48 1=117868728410)

theorem n1789 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8711/10000)) 64 49=19988722917498 := f1789_eq ▸ p1789k49

private def f1790 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (7976228907) 100000000), (Rat.mk' (11239424) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1790_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)=f1790 := by decide +kernel

private theorem p1790k8 : fixed f1790 128 8=392317851631 :=
  step (rfl : fixed f1790 128 0=0) (by decide +kernel : part f1790 128 0 8=392317851631)

private theorem p1790k16 : fixed f1790 128 16=5449005776232 :=
  step p1790k8 (by decide +kernel : part f1790 128 8 8=5056687924601)

private theorem p1790k24 : fixed f1790 128 24=22051808906060 :=
  step p1790k16 (by decide +kernel : part f1790 128 16 8=16602803129828)

private theorem p1790k32 : fixed f1790 128 32=52482690946634 :=
  step p1790k24 (by decide +kernel : part f1790 128 24 8=30430882040574)

private theorem p1790k40 : fixed f1790 128 40=93271789966419 :=
  step p1790k32 (by decide +kernel : part f1790 128 32 8=40789099019785)

private theorem p1790k48 : fixed f1790 128 48=139625283803981 :=
  step p1790k40 (by decide +kernel : part f1790 128 40 8=46353493837562)

private theorem p1790k56 : fixed f1790 128 56=189308934776842 :=
  step p1790k48 (by decide +kernel : part f1790 128 48 8=49683650972861)

private theorem p1790k64 : fixed f1790 128 64=243876071727003 :=
  step p1790k56 (by decide +kernel : part f1790 128 56 8=54567136950161)

private theorem p1790k72 : fixed f1790 128 72=306747628664748 :=
  step p1790k64 (by decide +kernel : part f1790 128 64 8=62871556937745)

private theorem p1790k80 : fixed f1790 128 80=340397771533168 :=
  step p1790k72 (by decide +kernel : part f1790 128 72 8=33650142868420)

private theorem p1790k88 : fixed f1790 128 88=349927304417468 :=
  step p1790k80 (by decide +kernel : part f1790 128 80 8=9529532884300)

private theorem p1790k96 : fixed f1790 128 96=358623670733008 :=
  step p1790k88 (by decide +kernel : part f1790 128 88 8=8696366315540)

private theorem p1790k98 : fixed f1790 128 98=361605618057118 :=
  step p1790k96 (by decide +kernel : part f1790 128 96 2=2981947324110)

theorem n1790 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)) 128 98=361605618057118 := f1790_eq ▸ p1790k98

private def f1830 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (15369912520704) 152587890625), (Rat.mk' (6349235823) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1361989) 2000000)⟩

private theorem f1830_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8751/10000)=f1830 := by decide +kernel

private theorem p1830k8 : fixed f1830 64 8=357244876708 :=
  step (rfl : fixed f1830 64 0=0) (by decide +kernel : part f1830 64 0 8=357244876708)

private theorem p1830k16 : fixed f1830 64 16=3739148627676 :=
  step p1830k8 (by decide +kernel : part f1830 64 8 8=3381903750968)

private theorem p1830k24 : fixed f1830 64 24=10297344926657 :=
  step p1830k16 (by decide +kernel : part f1830 64 16 8=6558196298981)

private theorem p1830k32 : fixed f1830 64 32=16545067526717 :=
  step p1830k24 (by decide +kernel : part f1830 64 24 8=6247722600060)

private theorem p1830k40 : fixed f1830 64 40=19795572108247 :=
  step p1830k32 (by decide +kernel : part f1830 64 32 8=3250504581530)

private theorem p1830k48 : fixed f1830 64 48=20174670391185 :=
  step p1830k40 (by decide +kernel : part f1830 64 40 8=379098282938)

private theorem p1830k50 : fixed f1830 64 50=20309527973245 :=
  step p1830k48 (by decide +kernel : part f1830 64 48 2=134857582060)

theorem n1830 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8751/10000)) 64 50=20309527973245 := f1830_eq ▸ p1830k50

private def f1831 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (2721101067) 25000000), (Rat.mk' (357035) 2048), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1831_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8619/10000)=f1831 := by decide +kernel

private theorem p1831k8 : fixed f1831 64 8=353345521294 :=
  step (rfl : fixed f1831 64 0=0) (by decide +kernel : part f1831 64 0 8=353345521294)

private theorem p1831k16 : fixed f1831 64 16=3585665392822 :=
  step p1831k8 (by decide +kernel : part f1831 64 8 8=3232319871528)

private theorem p1831k24 : fixed f1831 64 24=9526592120886 :=
  step p1831k16 (by decide +kernel : part f1831 64 16 8=5940926728064)

private theorem p1831k32 : fixed f1831 64 32=14885672762084 :=
  step p1831k24 (by decide +kernel : part f1831 64 24 8=5359080641198)

private theorem p1831k40 : fixed f1831 64 40=17460911986443 :=
  step p1831k32 (by decide +kernel : part f1831 64 32 8=2575239224359)

private theorem p1831k48 : fixed f1831 64 48=17710292371345 :=
  step p1831k40 (by decide +kernel : part f1831 64 40 8=249380384902)

private theorem p1831k51 : fixed f1831 64 51=17844766083287 :=
  step p1831k48 (by decide +kernel : part f1831 64 48 3=134473711942)

theorem n1831 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8619/10000)) 64 51=17844766083287 := f1831_eq ▸ p1831k51

private def f1832 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (38535168) 390625), (Rat.mk' (357035) 2048), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1832_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4217/5000)=f1832 := by decide +kernel

private theorem p1832k8 : fixed f1832 64 8=345384210265 :=
  step (rfl : fixed f1832 64 0=0) (by decide +kernel : part f1832 64 0 8=345384210265)

private theorem p1832k16 : fixed f1832 64 16=3318691089103 :=
  step p1832k8 (by decide +kernel : part f1832 64 8 8=2973306878838)

private theorem p1832k24 : fixed f1832 64 24=8507563083447 :=
  step p1832k16 (by decide +kernel : part f1832 64 16 8=5188871994344)

private theorem p1832k32 : fixed f1832 64 32=13546296364719 :=
  step p1832k24 (by decide +kernel : part f1832 64 24 8=5038733281272)

private theorem p1832k40 : fixed f1832 64 40=16911783382233 :=
  step p1832k32 (by decide +kernel : part f1832 64 32 8=3365487017514)

private theorem p1832k48 : fixed f1832 64 48=17405751419195 :=
  step p1832k40 (by decide +kernel : part f1832 64 40 8=493968036962)

private theorem p1832k51 : fixed f1832 64 51=17733617147556 :=
  step p1832k48 (by decide +kernel : part f1832 64 48 3=327865728361)

theorem n1832 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4217/5000)) 64 51=17733617147556 := f1832_eq ▸ p1832k51

private def f1833 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (38535168) 390625), (Rat.mk' (357035) 2048), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1833_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2029/2500)=f1833 := by decide +kernel

private theorem p1833k8 : fixed f1833 64 8=332861357159 :=
  step (rfl : fixed f1833 64 0=0) (by decide +kernel : part f1833 64 0 8=332861357159)

private theorem p1833k16 : fixed f1833 64 16=2914805990087 :=
  step p1833k8 (by decide +kernel : part f1833 64 8 8=2581944632928)

private theorem p1833k24 : fixed f1833 64 24=6978226681732 :=
  step p1833k16 (by decide +kernel : part f1833 64 16 8=4063420691645)

private theorem p1833k32 : fixed f1833 64 32=11555915505216 :=
  step p1833k24 (by decide +kernel : part f1833 64 24 8=4577688823484)

private theorem p1833k40 : fixed f1833 64 40=15389416612589 :=
  step p1833k32 (by decide +kernel : part f1833 64 32 8=3833501107373)

private theorem p1833k48 : fixed f1833 64 48=15883384649551 :=
  step p1833k40 (by decide +kernel : part f1833 64 40 8=493968036962)

private theorem p1833k51 : fixed f1833 64 51=16211250377912 :=
  step p1833k48 (by decide +kernel : part f1833 64 48 3=327865728361)

theorem n1833 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2029/2500)) 64 51=16211250377912 := f1833_eq ▸ p1833k51

private def f1892 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (18611200783) 200000000), (Rat.mk' (741309529) 5000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1892_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8999/10000)=f1892 := by decide +kernel

private theorem p1892k8 : fixed f1892 128 8=396603842622 :=
  step (rfl : fixed f1892 128 0=0) (by decide +kernel : part f1892 128 0 8=396603842622)

private theorem p1892k16 : fixed f1892 128 16=5697545158018 :=
  step p1892k8 (by decide +kernel : part f1892 128 8 8=5300941315396)

private theorem p1892k24 : fixed f1892 128 24=24166106098995 :=
  step p1892k16 (by decide +kernel : part f1892 128 16 8=18468560940977)

private theorem p1892k32 : fixed f1892 128 32=60285939998201 :=
  step p1892k24 (by decide +kernel : part f1892 128 24 8=36119833899206)

private theorem p1892k40 : fixed f1892 128 40=110814297400882 :=
  step p1892k32 (by decide +kernel : part f1892 128 32 8=50528357402681)

private theorem p1892k48 : fixed f1892 128 48=167328071228184 :=
  step p1892k40 (by decide +kernel : part f1892 128 40 8=56513773827302)

private theorem p1892k56 : fixed f1892 128 56=221293792560753 :=
  step p1892k48 (by decide +kernel : part f1892 128 48 8=53965721332569)

private theorem p1892k64 : fixed f1892 128 64=267192042270814 :=
  step p1892k56 (by decide +kernel : part f1892 128 56 8=45898249710061)

private theorem p1892k72 : fixed f1892 128 72=302749318110630 :=
  step p1892k64 (by decide +kernel : part f1892 128 64 8=35557275839816)

private theorem p1892k80 : fixed f1892 128 80=319594289034168 :=
  step p1892k72 (by decide +kernel : part f1892 128 72 8=16844970923538)

private theorem p1892k88 : fixed f1892 128 88=323079277884891 :=
  step p1892k80 (by decide +kernel : part f1892 128 80 8=3484988850723)

private theorem p1892k96 : fixed f1892 128 96=325827725678120 :=
  step p1892k88 (by decide +kernel : part f1892 128 88 8=2748447793229)

private theorem p1892k104 : fixed f1892 128 104=328804135761660 :=
  step p1892k96 (by decide +kernel : part f1892 128 96 8=2976410083540)

private theorem p1892k112 : fixed f1892 128 112=329624766150953 :=
  step p1892k104 (by decide +kernel : part f1892 128 104 8=820630389293)

private theorem p1892k120 : fixed f1892 128 120=329744940552591 :=
  step p1892k112 (by decide +kernel : part f1892 128 112 8=120174401638)

private theorem p1892k128 : fixed f1892 128 128=329753003651394 :=
  step p1892k120 (by decide +kernel : part f1892 128 120 8=8063098803)

theorem n1892 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8999/10000)) 128 128=329753003651394 := f1892_eq ▸ p1892k128

private def f1893 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (5189166703) 50000000), (Rat.mk' (12845056) 78125), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1893_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4439/5000)=f1893 := by decide +kernel

private theorem p1893k8 : fixed f1893 64 8=355532182081 :=
  step (rfl : fixed f1893 64 0=0) (by decide +kernel : part f1893 64 0 8=355532182081)

private theorem p1893k16 : fixed f1893 64 16=3664063465149 :=
  step p1893k8 (by decide +kernel : part f1893 64 8 8=3308531283068)

private theorem p1893k24 : fixed f1893 64 24=9849059152493 :=
  step p1893k16 (by decide +kernel : part f1893 64 16 8=6184995687344)

private theorem p1893k32 : fixed f1893 64 32=15373777625833 :=
  step p1893k24 (by decide +kernel : part f1893 64 24 8=5524718473340)

private theorem p1893k40 : fixed f1893 64 40=18068144847094 :=
  step p1893k32 (by decide +kernel : part f1893 64 32 8=2694367221261)

private theorem p1893k48 : fixed f1893 64 48=18338612672002 :=
  step p1893k40 (by decide +kernel : part f1893 64 40 8=270467824908)

private theorem p1893k56 : fixed f1893 64 56=18519404055855 :=
  step p1893k48 (by decide +kernel : part f1893 64 48 8=180791383853)

private theorem p1893k64 : fixed f1893 64 64=18524260884921 :=
  step p1893k56 (by decide +kernel : part f1893 64 56 8=4856829066)

theorem n1893 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4439/5000)) 64 64=18524260884921 := f1893_eq ▸ p1893k64

private def f1894 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (18611200783) 200000000), (Rat.mk' (12845056) 78125), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (127020861) 156250000)⟩

private theorem f1894_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8711/10000)=f1894 := by decide +kernel

private theorem p1894k8 : fixed f1894 64 8=348501129960 :=
  step (rfl : fixed f1894 64 0=0) (by decide +kernel : part f1894 64 0 8=348501129960)

private theorem p1894k16 : fixed f1894 64 16=3424879476448 :=
  step p1894k8 (by decide +kernel : part f1894 64 8 8=3076378346488)

private theorem p1894k24 : fixed f1894 64 24=8941353192723 :=
  step p1894k16 (by decide +kernel : part f1894 64 16 8=5516473716275)

private theorem p1894k32 : fixed f1894 64 32=14264679027692 :=
  step p1894k24 (by decide +kernel : part f1894 64 24 8=5323325834969)

private theorem p1894k40 : fixed f1894 64 40=17839556014687 :=
  step p1894k32 (by decide +kernel : part f1894 64 32 8=3574876986995)

private theorem p1894k48 : fixed f1894 64 48=18406565143313 :=
  step p1894k40 (by decide +kernel : part f1894 64 40 8=567009128626)

private theorem p1894k56 : fixed f1894 64 56=19326218894772 :=
  step p1894k48 (by decide +kernel : part f1894 64 48 8=919653751459)

private theorem p1894k64 : fixed f1894 64 64=19433173985306 :=
  step p1894k56 (by decide +kernel : part f1894 64 56 8=106955090534)

theorem n1894 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8711/10000)) 64 64=19433173985306 := f1894_eq ▸ p1894k64

private def f1896 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (18611200783) 200000000), (Rat.mk' (2408448) 15625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1896_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)=f1896 := by decide +kernel

private theorem p1896k8 : fixed f1896 64 8=336656575052 :=
  step (rfl : fixed f1896 64 0=0) (by decide +kernel : part f1896 64 0 8=336656575052)

private theorem p1896k16 : fixed f1896 64 16=3041150892461 :=
  step p1896k8 (by decide +kernel : part f1896 64 8 8=2704494317409)

private theorem p1896k24 : fixed f1896 64 24=7534725950045 :=
  step p1896k16 (by decide +kernel : part f1896 64 16 8=4493575057584)

private theorem p1896k32 : fixed f1896 64 32=12448933119572 :=
  step p1896k24 (by decide +kernel : part f1896 64 24 8=4914207169527)

private theorem p1896k40 : fixed f1896 64 40=16534373826492 :=
  step p1896k32 (by decide +kernel : part f1896 64 32 8=4085440706920)

private theorem p1896k48 : fixed f1896 64 48=17101382955118 :=
  step p1896k40 (by decide +kernel : part f1896 64 40 8=567009128626)

private theorem p1896k52 : fixed f1896 64 52=17652756506171 :=
  step p1896k48 (by decide +kernel : part f1896 64 48 4=551373551053)

theorem n1896 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)) 64 52=17652756506171 := f1896_eq ▸ p1896k52

private def f1897 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (7976228907) 80000000), (Rat.mk' (12845056) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1897_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)=f1897 := by decide +kernel

private theorem p1897k8 : fixed f1897 128 8=387962997914 :=
  step (rfl : fixed f1897 128 0=0) (by decide +kernel : part f1897 128 0 8=387962997914)

private theorem p1897k16 : fixed f1897 128 16=5198951342209 :=
  step p1897k8 (by decide +kernel : part f1897 128 8 8=4810988344295)

private theorem p1897k24 : fixed f1897 128 24=19916576635290 :=
  step p1897k16 (by decide +kernel : part f1897 128 16 8=14717625293081)

private theorem p1897k32 : fixed f1897 128 32=44360536244624 :=
  step p1897k24 (by decide +kernel : part f1897 128 24 8=24443959609334)

private theorem p1897k40 : fixed f1897 128 40=73500410322247 :=
  step p1897k32 (by decide +kernel : part f1897 128 32 8=29139874077623)

private theorem p1897k48 : fixed f1897 128 48=102771341371694 :=
  step p1897k40 (by decide +kernel : part f1897 128 40 8=29270931049447)

private theorem p1897k56 : fixed f1897 128 56=130729952505625 :=
  step p1897k48 (by decide +kernel : part f1897 128 48 8=27958611133931)

private theorem p1897k64 : fixed f1897 128 64=158703012316710 :=
  step p1897k56 (by decide +kernel : part f1897 128 56 8=27973059811085)

private theorem p1897k72 : fixed f1897 128 72=188810587338655 :=
  step p1897k64 (by decide +kernel : part f1897 128 64 8=30107575021945)

private theorem p1897k80 : fixed f1897 128 80=201693785246118 :=
  step p1897k72 (by decide +kernel : part f1897 128 72 8=12883197907463)

private theorem p1897k88 : fixed f1897 128 88=204125263692801 :=
  step p1897k80 (by decide +kernel : part f1897 128 80 8=2431478446683)

private theorem p1897k96 : fixed f1897 128 96=206067914458107 :=
  step p1897k88 (by decide +kernel : part f1897 128 88 8=1942650765306)

private theorem p1897k104 : fixed f1897 128 104=210135422058358 :=
  step p1897k96 (by decide +kernel : part f1897 128 96 8=4067507600251)

private theorem p1897k112 : fixed f1897 128 112=227094236514754 :=
  step p1897k104 (by decide +kernel : part f1897 128 104 8=16958814456396)

private theorem p1897k120 : fixed f1897 128 120=266270403489533 :=
  step p1897k112 (by decide +kernel : part f1897 128 112 8=39176166974779)

private theorem p1897k127 : fixed f1897 128 127=274544947272828 :=
  step p1897k120 (by decide +kernel : part f1897 128 120 7=8274543783295)

theorem n1897 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)) 128 127=274544947272828 := f1897_eq ▸ p1897k127

private def f1914 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (44957696) 390625), (Rat.mk' (51005) 256), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1914_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8619/10000)=f1914 := by decide +kernel

private theorem p1914k8 : fixed f1914 64 8=350246447564 :=
  step (rfl : fixed f1914 64 0=0) (by decide +kernel : part f1914 64 0 8=350246447564)

private theorem p1914k16 : fixed f1914 64 16=3464112585888 :=
  step p1914k8 (by decide +kernel : part f1914 64 8 8=3113866138324)

private theorem p1914k24 : fixed f1914 64 24=8908321029208 :=
  step p1914k16 (by decide +kernel : part f1914 64 16 8=5444208443320)

private theorem p1914k32 : fixed f1914 64 32=13508030666171 :=
  step p1914k24 (by decide +kernel : part f1914 64 24 8=4599709636963)

private theorem p1914k40 : fixed f1914 64 40=15554705912027 :=
  step p1914k32 (by decide +kernel : part f1914 64 32 8=2046675245856)

private theorem p1914k48 : fixed f1914 64 48=15718885363012 :=
  step p1914k40 (by decide +kernel : part f1914 64 40 8=164179450985)

private theorem p1914k56 : fixed f1914 64 56=15851041689987 :=
  step p1914k48 (by decide +kernel : part f1914 64 48 8=132156326975)

private theorem p1914k64 : fixed f1914 64 64=15854040412068 :=
  step p1914k56 (by decide +kernel : part f1914 64 56 8=2998722081)

theorem n1914 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8619/10000)) 64 64=15854040412068 := f1914_eq ▸ p1914k64

private def f1915 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (44957696) 390625), (Rat.mk' (51005) 256), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1915_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4217/5000)=f1915 := by decide +kernel

private theorem p1915k8 : fixed f1915 32 8=200512562653 :=
  step (rfl : fixed f1915 32 0=0) (by decide +kernel : part f1915 32 0 8=200512562653)

private theorem p1915k16 : fixed f1915 32 16=754746959965 :=
  step p1915k8 (by decide +kernel : part f1915 32 8 8=554234397312)

private theorem p1915k24 : fixed f1915 32 24=934016926568 :=
  step p1915k16 (by decide +kernel : part f1915 32 16 8=179269966603)

private theorem p1915k32 : fixed f1915 32 32=979143536272 :=
  step p1915k24 (by decide +kernel : part f1915 32 24 8=45126609704)

theorem n1915 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4217/5000)) 32 32=979143536272 := f1915_eq ▸ p1915k32

private def f1926 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (44957696) 390625), (Rat.mk' (51005) 256), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1926_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2029/2500)=f1926 := by decide +kernel

private theorem p1926k8 : fixed f1926 64 8=321353404161 :=
  step (rfl : fixed f1926 64 0=0) (by decide +kernel : part f1926 64 0 8=321353404161)

private theorem p1926k16 : fixed f1926 64 16=2560205694867 :=
  step p1926k8 (by decide +kernel : part f1926 64 8 8=2238852290706)

private theorem p1926k24 : fixed f1926 64 24=5526991158954 :=
  step p1926k16 (by decide +kernel : part f1926 64 16 8=2966785464087)

private theorem p1926k32 : fixed f1926 64 32=8366230487747 :=
  step p1926k24 (by decide +kernel : part f1926 64 24 8=2839239328793)

private theorem p1926k40 : fixed f1926 64 40=10462558058934 :=
  step p1926k32 (by decide +kernel : part f1926 64 32 8=2096327571187)

private theorem p1926k48 : fixed f1926 64 48=10626737509919 :=
  step p1926k40 (by decide +kernel : part f1926 64 40 8=164179450985)

private theorem p1926k56 : fixed f1926 64 56=11622382816376 :=
  step p1926k48 (by decide +kernel : part f1926 64 48 8=995645306457)

private theorem p1926k64 : fixed f1926 64 64=14827604334010 :=
  step p1926k56 (by decide +kernel : part f1926 64 56 8=3205221517634)

theorem n1926 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2029/2500)) 64 64=14827604334010 := f1926_eq ▸ p1926k64

private def f1966 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (28415507761) 256000000), (Rat.mk' (14244523947) 80000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2871419) 4000000)⟩

private theorem f1966_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1669/2000)=f1966 := by decide +kernel

private theorem p1966k8 : fixed f1966 64 8=352622498896 :=
  step (rfl : fixed f1966 64 0=0) (by decide +kernel : part f1966 64 0 8=352622498896)

private theorem p1966k16 : fixed f1966 64 16=3566917775289 :=
  step p1966k8 (by decide +kernel : part f1966 64 8 8=3214295276393)

private theorem p1966k24 : fixed f1966 64 24=9519804338284 :=
  step p1966k16 (by decide +kernel : part f1966 64 16 8=5952886562995)

private theorem p1966k32 : fixed f1966 64 32=15127604227437 :=
  step p1966k24 (by decide +kernel : part f1966 64 24 8=5607799889153)

private theorem p1966k40 : fixed f1966 64 40=17884265109998 :=
  step p1966k32 (by decide +kernel : part f1966 64 32 8=2756660882561)

private theorem p1966k48 : fixed f1966 64 48=18165148594002 :=
  step p1966k40 (by decide +kernel : part f1966 64 40 8=280883484004)

private theorem p1966k52 : fixed f1966 64 52=18380900461114 :=
  step p1966k48 (by decide +kernel : part f1966 64 48 4=215751867112)

theorem n1966 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1669/2000)) 64 52=18380900461114 := f1966_eq ▸ p1966k52

private def f1967 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (27069791841) 256000000), (Rat.mk' (14244523947) 80000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (4363374531) 5000000000)⟩

private theorem f1967_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1629/2000)=f1967 := by decide +kernel

private theorem p1967k8 : fixed f1967 64 8=341404678774 :=
  step (rfl : fixed f1967 64 0=0) (by decide +kernel : part f1967 64 0 8=341404678774)

private theorem p1967k16 : fixed f1967 64 16=3185583293558 :=
  step p1967k8 (by decide +kernel : part f1967 64 8 8=2844178614784)

private theorem p1967k24 : fixed f1967 64 24=7961711486661 :=
  step p1967k16 (by decide +kernel : part f1967 64 16 8=4776128193103)

private theorem p1967k32 : fixed f1967 64 32=12584681779216 :=
  step p1967k24 (by decide +kernel : part f1967 64 24 8=4622970292555)

private theorem p1967k40 : fixed f1967 64 40=15566415548341 :=
  step p1967k32 (by decide +kernel : part f1967 64 32 8=2981733769125)

private theorem p1967k48 : fixed f1967 64 48=15962075384101 :=
  step p1967k40 (by decide +kernel : part f1967 64 40 8=395659835760)

private theorem p1967k52 : fixed f1967 64 52=16392625547365 :=
  step p1967k48 (by decide +kernel : part f1967 64 48 4=430550163264)

theorem n1967 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1629/2000)) 64 52=16392625547365 := f1967_eq ▸ p1967k52

private def f1968 : Frame := ⟨(Rat.mk' (68907) 100000), (Rat.mk' (621743289049) 6400000000), (Rat.mk' (14244523947) 80000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1968_eq : frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7807/10000)=f1968 := by decide +kernel

private theorem p1968k8 : fixed f1968 64 8=334163902811 :=
  step (rfl : fixed f1968 64 0=0) (by decide +kernel : part f1968 64 0 8=334163902811)

private theorem p1968k16 : fixed f1968 64 16=2957055066917 :=
  step p1968k8 (by decide +kernel : part f1968 64 8 8=2622891164106)

private theorem p1968k24 : fixed f1968 64 24=7167004944978 :=
  step p1968k16 (by decide +kernel : part f1968 64 16 8=4209949878061)

private theorem p1968k32 : fixed f1968 64 32=12037694185262 :=
  step p1968k24 (by decide +kernel : part f1968 64 24 8=4870689240284)

private theorem p1968k40 : fixed f1968 64 40=16516098720613 :=
  step p1968k32 (by decide +kernel : part f1968 64 32 8=4478404535351)

private theorem p1968k48 : fixed f1968 64 48=17209386485549 :=
  step p1968k40 (by decide +kernel : part f1968 64 40 8=693287764936)

private theorem p1968k52 : fixed f1968 64 52=17949815895391 :=
  step p1968k48 (by decide +kernel : part f1968 64 48 4=740429409842)

theorem n1968 : fixed (frame ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (7807/10000)) 64 52=17949815895391 := f1968_eq ▸ p1968k52

private def f2001 : Frame := ⟨(Rat.mk' (2334) 3125), (Rat.mk' (77152904692789689) 625000000000000), (Rat.mk' (16342668) 78125), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (92803) 125000)⟩

private theorem f2001_eq : frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4031/5000)=f2001 := by decide +kernel

private theorem p2001k8 : fixed f2001 64 8=346862503669 :=
  step (rfl : fixed f2001 64 0=0) (by decide +kernel : part f2001 64 0 8=346862503669)

private theorem p2001k16 : fixed f2001 64 16=3355888478656 :=
  step p2001k8 (by decide +kernel : part f2001 64 8 8=3009025974987)

private theorem p2001k24 : fixed f2001 64 24=8549622446724 :=
  step p2001k16 (by decide +kernel : part f2001 64 16 8=5193733968068)

private theorem p2001k32 : fixed f2001 64 32=13189421608235 :=
  step p2001k24 (by decide +kernel : part f2001 64 24 8=4639799161511)

private theorem p2001k40 : fixed f2001 64 40=15225550665962 :=
  step p2001k32 (by decide +kernel : part f2001 64 32 8=2036129057727)

private theorem p2001k48 : fixed f2001 64 48=15390401792275 :=
  step p2001k40 (by decide +kernel : part f2001 64 40 8=164851126313)

private theorem p2001k53 : fixed f2001 64 53=15565163625919 :=
  step p2001k48 (by decide +kernel : part f2001 64 48 5=174761833644)

theorem n2001 : fixed (frame ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4031/5000)) 64 53=15565163625919 := f2001_eq ▸ p2001k53

end Borcea.HighDrift.Light.Medium400
