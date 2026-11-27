import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f87 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (323817) 8000), (Rat.mk' (55917182397) 1000000000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f87_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f87 := by decide +kernel

private theorem p87k8 : fixed f87 32 8=250049923571 :=
  step (rfl : fixed f87 32 0=0) (by decide +kernel : part f87 32 0 8=250049923571)

private theorem p87k16 : fixed f87 32 16=1294340237188 :=
  step p87k8 (by decide +kernel : part f87 32 8 8=1044290313617)

private theorem p87k24 : fixed f87 32 24=3074475171728 :=
  step p87k16 (by decide +kernel : part f87 32 16 8=1780134934540)

theorem n87 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(2/5),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 24=3074475171728 := f87_eq ▸ p87k24

private def f89 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (10287989907) 250000000), (Rat.mk' (18186739) 320000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f89_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ : Slab).box) 0=f89 := by decide +kernel

private theorem p89k8 : fixed f89 128 8=397393320852 :=
  step (rfl : fixed f89 128 0=0) (by decide +kernel : part f89 128 0 8=397393320852)

private theorem p89k16 : fixed f89 128 16=5746217884937 :=
  step p89k8 (by decide +kernel : part f89 128 8 8=5348824564085)

private theorem p89k24 : fixed f89 128 24=24632903205993 :=
  step p89k16 (by decide +kernel : part f89 128 16 8=18886685321056)

private theorem p89k32 : fixed f89 128 32=62332657340761 :=
  step p89k24 (by decide +kernel : part f89 128 24 8=37699754134768)

private theorem p89k40 : fixed f89 128 40=116586539209508 :=
  step p89k32 (by decide +kernel : part f89 128 32 8=54253881868747)

private theorem p89k48 : fixed f89 128 48=179670914083251 :=
  step p89k40 (by decide +kernel : part f89 128 40 8=63084374873743)

private theorem p89k56 : fixed f89 128 56=243440508601994 :=
  step p89k48 (by decide +kernel : part f89 128 48 8=63769594518743)

private theorem p89k64 : fixed f89 128 64=302998598603344 :=
  step p89k56 (by decide +kernel : part f89 128 56 8=59558090001350)

private theorem p89k72 : fixed f89 128 72=357637778161841 :=
  step p89k64 (by decide +kernel : part f89 128 64 8=54639179558497)

private theorem p89k80 : fixed f89 128 80=410437663306453 :=
  step p89k72 (by decide +kernel : part f89 128 72 8=52799885144612)

private theorem p89k88 : fixed f89 128 88=469012147025685 :=
  step p89k80 (by decide +kernel : part f89 128 80 8=58574483719232)

private theorem p89k96 : fixed f89 128 96=552423672248283 :=
  step p89k88 (by decide +kernel : part f89 128 88 8=83411525222598)

private theorem p89k102 : fixed f89 128 102=661323943511739 :=
  step p89k96 (by decide +kernel : part f89 128 96 6=108900271263456)

theorem n89 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),(3/4)⟩⟩,1,0⟩ : Slab).box) 0) 128 102=661323943511739 := f89_eq ▸ p89k102

private def f94 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (10287989907) 250000000), (Rat.mk' (24288767487) 500000000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f94_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(48047/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f94 := by decide +kernel

private theorem p94k8 : fixed f94 64 8=363864684582 :=
  step (rfl : fixed f94 64 0=0) (by decide +kernel : part f94 64 0 8=363864684582)

private theorem p94k16 : fixed f94 64 16=4052167241883 :=
  step p94k8 (by decide +kernel : part f94 64 8 8=3688302557301)

private theorem p94k24 : fixed f94 64 24=12473879350912 :=
  step p94k16 (by decide +kernel : part f94 64 16 8=8421712109029)

private theorem p94k32 : fixed f94 64 32=23883009384294 :=
  step p94k24 (by decide +kernel : part f94 64 24 8=11409130033382)

private theorem p94k40 : fixed f94 64 40=40321749999062 :=
  step p94k32 (by decide +kernel : part f94 64 32 8=16438740614768)

private theorem p94k48 : fixed f94 64 48=54041479199140 :=
  step p94k40 (by decide +kernel : part f94 64 40 8=13719729200078)

private theorem p94k49 : fixed f94 64 49=56255410136300 :=
  step p94k48 (by decide +kernel : part f94 64 48 1=2213930937160)

theorem n94 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(48047/50000)⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 49=56255410136300 := f94_eq ▸ p94k49

private def f96 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (5186145133) 125000000), (Rat.mk' (7545369) 160000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f96_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f96 := by decide +kernel

private theorem p96k8 : fixed f96 128 8=397302663476 :=
  step (rfl : fixed f96 128 0=0) (by decide +kernel : part f96 128 0 8=397302663476)

private theorem p96k16 : fixed f96 128 16=5745868707824 :=
  step p96k8 (by decide +kernel : part f96 128 8 8=5348566044348)

private theorem p96k24 : fixed f96 128 24=24708440701292 :=
  step p96k16 (by decide +kernel : part f96 128 16 8=18962571993468)

private theorem p96k32 : fixed f96 128 32=63127001771734 :=
  step p96k24 (by decide +kernel : part f96 128 24 8=38418561070442)

private theorem p96k40 : fixed f96 128 40=120421594120593 :=
  step p96k32 (by decide +kernel : part f96 128 32 8=57294592348859)

private theorem p96k48 : fixed f96 128 48=191773101245612 :=
  step p96k40 (by decide +kernel : part f96 128 40 8=71351507125019)

private theorem p96k56 : fixed f96 128 56=272687176253506 :=
  step p96k48 (by decide +kernel : part f96 128 48 8=80914075007894)

private theorem p96k64 : fixed f96 128 64=362654331162312 :=
  step p96k56 (by decide +kernel : part f96 128 56 8=89967154908806)

private theorem p96k72 : fixed f96 128 72=468033356895363 :=
  step p96k64 (by decide +kernel : part f96 128 64 8=105379025733051)

private theorem p96k80 : fixed f96 128 80=604483334631284 :=
  step p96k72 (by decide +kernel : part f96 128 72 8=136449977735921)

private theorem p96k88 : fixed f96 128 88=701293353051681 :=
  step p96k80 (by decide +kernel : part f96 128 80 8=96810018420397)

private theorem p96k96 : fixed f96 128 96=793107127765824 :=
  step p96k88 (by decide +kernel : part f96 128 88 8=91813774714143)

private theorem p96k103 : fixed f96 128 103=917886512175099 :=
  step p96k96 (by decide +kernel : part f96 128 96 7=124779384409275)

theorem n96 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 128 103=917886512175099 := f96_eq ▸ p96k103

private def f97 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (676453713) 15625000), (Rat.mk' (15671151) 320000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f97_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f97 := by decide +kernel

private theorem p97k8 : fixed f97 64 8=361563387351 :=
  step (rfl : fixed f97 64 0=0) (by decide +kernel : part f97 64 0 8=361563387351)

private theorem p97k16 : fixed f97 64 16=3952134472750 :=
  step p97k8 (by decide +kernel : part f97 64 8 8=3590571085399)

private theorem p97k24 : fixed f97 64 24=11876285560102 :=
  step p97k16 (by decide +kernel : part f97 64 16 8=7924151087352)

private theorem p97k32 : fixed f97 64 32=22210286829276 :=
  step p97k24 (by decide +kernel : part f97 64 24 8=10334001269174)

private theorem p97k40 : fixed f97 64 40=36752885375021 :=
  step p97k32 (by decide +kernel : part f97 64 32 8=14542598545745)

private theorem p97k48 : fixed f97 64 48=48380667249183 :=
  step p97k40 (by decide +kernel : part f97 64 40 8=11627781874162)

private theorem p97k52 : fixed f97 64 52=57842632736462 :=
  step p97k48 (by decide +kernel : part f97 64 48 4=9461965487279)

theorem n97 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(48047/50000),(31/32)⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 52=57842632736462 := f97_eq ▸ p97k52

private def f98 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (10287989907) 250000000), (Rat.mk' (15671151) 320000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f98_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f98 := by decide +kernel

private theorem p98k8 : fixed f98 64 8=357463866625 :=
  step (rfl : fixed f98 64 0=0) (by decide +kernel : part f98 64 0 8=357463866625)

private theorem p98k16 : fixed f98 64 16=3765313113839 :=
  step p98k8 (by decide +kernel : part f98 64 8 8=3407849247214)

private theorem p98k24 : fixed f98 64 24=10672470069346 :=
  step p98k16 (by decide +kernel : part f98 64 16 8=6907156955507)

private theorem p98k32 : fixed f98 64 32=18443758507979 :=
  step p98k24 (by decide +kernel : part f98 64 24 8=7771288438633)

private theorem p98k40 : fixed f98 64 40=27202311907210 :=
  step p98k32 (by decide +kernel : part f98 64 32 8=8758553399231)

private theorem p98k48 : fixed f98 64 48=39918276813288 :=
  step p98k40 (by decide +kernel : part f98 64 40 8=12715964906078)

private theorem p98k50 : fixed f98 64 50=44660230396168 :=
  step p98k48 (by decide +kernel : part f98 64 48 2=4741953582880)

theorem n98 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 50=44660230396168 := f98_eq ▸ p98k50

private def f99 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (2787047433) 62500000), (Rat.mk' (67521379) 1280000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f99_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f99 := by decide +kernel

private theorem p99k8 : fixed f99 64 8=360173043233 :=
  step (rfl : fixed f99 64 0=0) (by decide +kernel : part f99 64 0 8=360173043233)

private theorem p99k16 : fixed f99 64 16=3892799385237 :=
  step p99k8 (by decide +kernel : part f99 64 8 8=3532626342004)

private theorem p99k24 : fixed f99 64 24=11529845617158 :=
  step p99k16 (by decide +kernel : part f99 64 16 8=7637046231921)

private theorem p99k32 : fixed f99 64 32=21261771037330 :=
  step p99k24 (by decide +kernel : part f99 64 24 8=9731925420172)

private theorem p99k40 : fixed f99 64 40=34761876273824 :=
  step p99k32 (by decide +kernel : part f99 64 32 8=13500105236494)

private theorem p99k48 : fixed f99 64 48=45279637736318 :=
  step p99k40 (by decide +kernel : part f99 64 40 8=10517761462494)

private theorem p99k52 : fixed f99 64 52=53842377747252 :=
  step p99k48 (by decide +kernel : part f99 64 48 4=8562740010934)

theorem n99 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 52=53842377747252 := f99_eq ▸ p99k52

private def f101 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (177859681467) 4000000000), (Rat.mk' (4220991) 80000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f101_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f101 := by decide +kernel

private theorem p101k8 : fixed f101 128 8=396421063063 :=
  step (rfl : fixed f101 128 0=0) (by decide +kernel : part f101 128 0 8=396421063063)

private theorem p101k16 : fixed f101 128 16=5691585948387 :=
  step p101k8 (by decide +kernel : part f101 128 8 8=5295164885324)

private theorem p101k24 : fixed f101 128 24=24194935307443 :=
  step p101k16 (by decide +kernel : part f101 128 16 8=18503349359056)

private theorem p101k32 : fixed f101 128 32=60920286278636 :=
  step p101k24 (by decide +kernel : part f101 128 24 8=36725350971193)

private theorem p101k40 : fixed f101 128 40=114330773456116 :=
  step p101k32 (by decide +kernel : part f101 128 32 8=53410487177480)

private theorem p101k48 : fixed f101 128 48=179034538463813 :=
  step p101k40 (by decide +kernel : part f101 128 40 8=64703765007697)

private theorem p101k56 : fixed f101 128 56=250427340547266 :=
  step p101k48 (by decide +kernel : part f101 128 48 8=71392802083453)

private theorem p101k64 : fixed f101 128 64=327932973084935 :=
  step p101k56 (by decide +kernel : part f101 128 56 8=77505632537669)

private theorem p101k72 : fixed f101 128 72=417231868341660 :=
  step p101k64 (by decide +kernel : part f101 128 64 8=89298895256725)

private theorem p101k80 : fixed f101 128 80=532561924673950 :=
  step p101k72 (by decide +kernel : part f101 128 72 8=115330056332290)

private theorem p101k88 : fixed f101 128 88=612305135383482 :=
  step p101k80 (by decide +kernel : part f101 128 80 8=79743210709532)

private theorem p101k96 : fixed f101 128 96=687261475210496 :=
  step p101k88 (by decide +kernel : part f101 128 88 8=74956339827014)

private theorem p101k104 : fixed f101 128 104=810712754510751 :=
  step p101k96 (by decide +kernel : part f101 128 96 8=123451279300255)

theorem n101 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 128 104=810712754510751 := f101_eq ▸ p101k104

private def f102 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (48182723073) 1000000000), (Rat.mk' (18186739) 320000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f102_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0=f102 := by decide +kernel

private theorem p102k8 : fixed f102 64 8=356430838865 :=
  step (rfl : fixed f102 64 0=0) (by decide +kernel : part f102 64 0 8=356430838865)

private theorem p102k16 : fixed f102 64 16=3736563007371 :=
  step p102k8 (by decide +kernel : part f102 64 8 8=3380132168506)

private theorem p102k24 : fixed f102 64 24=10646803730844 :=
  step p102k16 (by decide +kernel : part f102 64 16 8=6910240723473)

private theorem p102k32 : fixed f102 64 32=18920660093069 :=
  step p102k24 (by decide +kernel : part f102 64 24 8=8273856362225)

private theorem p102k40 : fixed f102 64 40=30001765103754 :=
  step p102k32 (by decide +kernel : part f102 64 32 8=11081105010685)

private theorem p102k48 : fixed f102 64 48=38313155393946 :=
  step p102k40 (by decide +kernel : part f102 64 40 8=8311390290192)

private theorem p102k51 : fixed f102 64 51=42986891996922 :=
  step p102k48 (by decide +kernel : part f102 64 48 3=4673736602976)

theorem n102 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,1,0⟩ : Slab).box) 0) 64 51=42986891996922 := f102_eq ▸ p102k51

private def f103 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (377967) 8000), (Rat.mk' (10370089) 160000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f103_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f103 := by decide +kernel

private theorem p103k8 : fixed f103 128 8=395582323793 :=
  step (rfl : fixed f103 128 0=0) (by decide +kernel : part f103 128 0 8=395582323793)

private theorem p103k16 : fixed f103 128 16=5640536436124 :=
  step p103k8 (by decide +kernel : part f103 128 8 8=5244954112331)

private theorem p103k24 : fixed f103 128 24=23718170197844 :=
  step p103k16 (by decide +kernel : part f103 128 16 8=18077633761720)

private theorem p103k32 : fixed f103 128 32=58904468531901 :=
  step p103k24 (by decide +kernel : part f103 128 24 8=35186298334057)

private theorem p103k40 : fixed f103 128 40=108866777623991 :=
  step p103k32 (by decide +kernel : part f103 128 32 8=49962309092090)

private theorem p103k48 : fixed f103 128 48=167817277102438 :=
  step p103k40 (by decide +kernel : part f103 128 40 8=58950499478447)

private theorem p103k56 : fixed f103 128 56=231170470762712 :=
  step p103k48 (by decide +kernel : part f103 128 48 8=63353193660274)

private theorem p103k64 : fixed f103 128 64=298366303578051 :=
  step p103k56 (by decide +kernel : part f103 128 56 8=67195832815339)

private theorem p103k72 : fixed f103 128 72=374517777004169 :=
  step p103k64 (by decide +kernel : part f103 128 64 8=76151473426118)

private theorem p103k80 : fixed f103 128 80=472188280868151 :=
  step p103k72 (by decide +kernel : part f103 128 72 8=97670503863982)

private theorem p103k88 : fixed f103 128 88=536997370315230 :=
  step p103k80 (by decide +kernel : part f103 128 80 8=64809089447079)

private theorem p103k96 : fixed f103 128 96=596318155565985 :=
  step p103k88 (by decide +kernel : part f103 128 88 8=59320785250755)

private theorem p103k104 : fixed f103 128 104=695264428503423 :=
  step p103k96 (by decide +kernel : part f103 128 96 8=98946272937438)

theorem n103 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 128 104=695264428503423 := f103_eq ▸ p103k104

private def f104 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (323817) 8000), (Rat.mk' (10370089) 160000), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f104_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f104 := by decide +kernel

private theorem p104k8 : fixed f104 64 8=352159519733 :=
  step (rfl : fixed f104 64 0=0) (by decide +kernel : part f104 64 0 8=352159519733)

private theorem p104k16 : fixed f104 64 16=3539674354042 :=
  step p104k8 (by decide +kernel : part f104 64 8 8=3187514834309)

private theorem p104k24 : fixed f104 64 24=9371158448424 :=
  step p104k16 (by decide +kernel : part f104 64 16 8=5831484094382)

private theorem p104k32 : fixed f104 64 32=14939058423318 :=
  step p104k24 (by decide +kernel : part f104 64 24 8=5567899974894)

private theorem p104k40 : fixed f104 64 40=19879177305905 :=
  step p104k32 (by decide +kernel : part f104 64 32 8=4940118882587)

private theorem p104k48 : fixed f104 64 48=27415611604714 :=
  step p104k40 (by decide +kernel : part f104 64 40 8=7536434298809)

private theorem p104k51 : fixed f104 64 51=33860633922141 :=
  step p104k48 (by decide +kernel : part f104 64 48 3=6445022317427)

theorem n104 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 51=33860633922141 := f104_eq ▸ p104k51

private def f108 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (1507857) 32000), (Rat.mk' (4024972677) 62500000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f108_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f108 := by decide +kernel

private theorem p108k8 : fixed f108 64 8=357677985597 :=
  step (rfl : fixed f108 64 0=0) (by decide +kernel : part f108 64 0 8=357677985597)

private theorem p108k16 : fixed f108 64 16=3787554397125 :=
  step p108k8 (by decide +kernel : part f108 64 8 8=3429876411528)

private theorem p108k24 : fixed f108 64 24=10932405972963 :=
  step p108k16 (by decide +kernel : part f108 64 16 8=7144851575838)

private theorem p108k32 : fixed f108 64 32=19679062105535 :=
  step p108k24 (by decide +kernel : part f108 64 24 8=8746656132572)

private theorem p108k40 : fixed f108 64 40=31643373043156 :=
  step p108k32 (by decide +kernel : part f108 64 32 8=11964310937621)

private theorem p108k48 : fixed f108 64 48=41411135892017 :=
  step p108k40 (by decide +kernel : part f108 64 40 8=9767762848861)

private theorem p108k49 : fixed f108 64 49=43012672093547 :=
  step p108k48 (by decide +kernel : part f108 64 48 1=1601536201530)

theorem n108 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 49=43012672093547 := f108_eq ▸ p108k49

private def f110 : Frame := ⟨(Rat.mk' (17) 40), (Rat.mk' (47906124747) 1000000000), (Rat.mk' (3126691) 51200), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f110_eq : frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f110 := by decide +kernel

private theorem p110k8 : fixed f110 128 8=395400929399 :=
  step (rfl : fixed f110 128 0=0) (by decide +kernel : part f110 128 0 8=395400929399)

private theorem p110k16 : fixed f110 128 16=5629411493466 :=
  step p110k8 (by decide +kernel : part f110 128 8 8=5234010564067)

private theorem p110k24 : fixed f110 128 24=23615024576002 :=
  step p110k16 (by decide +kernel : part f110 128 16 8=17985613082536)

private theorem p110k32 : fixed f110 128 32=58473053814475 :=
  step p110k24 (by decide +kernel : part f110 128 24 8=34858029238473)

private theorem p110k40 : fixed f110 128 40=107713291926156 :=
  step p110k32 (by decide +kernel : part f110 128 32 8=49240238111681)

private theorem p110k48 : fixed f110 128 48=165486320893813 :=
  step p110k40 (by decide +kernel : part f110 128 40 8=57773028967657)

private theorem p110k56 : fixed f110 128 56=227236459479139 :=
  step p110k48 (by decide +kernel : part f110 128 48 8=61750138585326)

private theorem p110k64 : fixed f110 128 64=292435372802259 :=
  step p110k56 (by decide +kernel : part f110 128 56 8=65198913323120)

private theorem p110k72 : fixed f110 128 72=366122465530595 :=
  step p110k64 (by decide +kernel : part f110 128 64 8=73687092728336)

private theorem p110k80 : fixed f110 128 80=460982745634505 :=
  step p110k72 (by decide +kernel : part f110 128 72 8=94860280103910)

private theorem p110k88 : fixed f110 128 88=524625765867206 :=
  step p110k80 (by decide +kernel : part f110 128 80 8=63643020232701)

private theorem p110k96 : fixed f110 128 96=583767694164029 :=
  step p110k88 (by decide +kernel : part f110 128 88 8=59141928296823)

private theorem p110k104 : fixed f110 128 104=682734506419270 :=
  step p110k96 (by decide +kernel : part f110 128 96 8=98966812255241)

private theorem p110k105 : fixed f110 128 105=701014347553451 :=
  step p110k104 (by decide +kernel : part f110 128 104 1=18279841134181)

theorem n110 : fixed (frame ((⟨⟨⟨(41/100),(17/40)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 128 105=701014347553451 := f110_eq ▸ p110k105

private def f111 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (8236091643) 160000000), (Rat.mk' (1309099) 20000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f111_eq : frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f111 := by decide +kernel

private theorem p111k8 : fixed f111 64 8=353103998433 :=
  step (rfl : fixed f111 64 0=0) (by decide +kernel : part f111 64 0 8=353103998433)

private theorem p111k16 : fixed f111 64 16=3602088519296 :=
  step p111k8 (by decide +kernel : part f111 64 8 8=3248984520863)

private theorem p111k24 : fixed f111 64 24=9920033218427 :=
  step p111k16 (by decide +kernel : part f111 64 16 8=6317944699131)

private theorem p111k32 : fixed f111 64 32=17076797258094 :=
  step p111k24 (by decide +kernel : part f111 64 24 8=7156764039667)

private theorem p111k40 : fixed f111 64 40=26407689284235 :=
  step p111k32 (by decide +kernel : part f111 64 32 8=9330892026141)

private theorem p111k48 : fixed f111 64 48=33447966851408 :=
  step p111k40 (by decide +kernel : part f111 64 40 8=7040277567173)

private theorem p111k53 : fixed f111 64 53=41733496795155 :=
  step p111k48 (by decide +kernel : part f111 64 48 5=8285529943747)

theorem n111 : fixed (frame ((⟨⟨⟨(17/40),(11/25)⟩,⟨(95313/100000),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 53=41733496795155 := f111_eq ▸ p111k53

private def f112 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (1760007) 32000), (Rat.mk' (746449) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f112_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f112 := by decide +kernel

private theorem p112k8 : fixed f112 64 8=349450260184 :=
  step (rfl : fixed f112 64 0=0) (by decide +kernel : part f112 64 0 8=349450260184)

private theorem p112k16 : fixed f112 64 16=3459704035813 :=
  step p112k8 (by decide +kernel : part f112 64 8 8=3110253775629)

private theorem p112k24 : fixed f112 64 24=9181368224170 :=
  step p112k16 (by decide +kernel : part f112 64 16 8=5721664188357)

private theorem p112k32 : fixed f112 64 32=15267616618908 :=
  step p112k24 (by decide +kernel : part f112 64 24 8=6086248394738)

private theorem p112k40 : fixed f112 64 40=22898529396398 :=
  step p112k32 (by decide +kernel : part f112 64 32 8=7630912777490)

private theorem p112k48 : fixed f112 64 48=28302521430779 :=
  step p112k40 (by decide +kernel : part f112 64 40 8=5403992034381)

private theorem p112k52 : fixed f112 64 52=32868610238651 :=
  step p112k48 (by decide +kernel : part f112 64 48 4=4566088807872)

theorem n112 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 52=32868610238651 := f112_eq ▸ p112k52

private def f113 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (1507857) 32000), (Rat.mk' (746449) 10000), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f113_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f113 := by decide +kernel

private theorem p113k8 : fixed f113 32 8=214299417967 :=
  step (rfl : fixed f113 32 0=0) (by decide +kernel : part f113 32 0 8=214299417967)

private theorem p113k16 : fixed f113 32 16=795226998044 :=
  step p113k8 (by decide +kernel : part f113 32 8 8=580927580077)

private theorem p113k24 : fixed f113 32 24=1326179354607 :=
  step p113k16 (by decide +kernel : part f113 32 16 8=530952356563)

private theorem p113k26 : fixed f113 32 26=1799499790814 :=
  step p113k24 (by decide +kernel : part f113 32 24 2=473320436207)

theorem n113 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(15/16),(31/32)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 26=1799499790814 := f113_eq ▸ p113k26

end Borcea.HighDrift.Light.Ninety299
