import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1463 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (5518913643) 80000000), (Rat.mk' (4715980929) 50000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1463_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (8991/10000)=f1463 := by decide +kernel

private theorem p1463k8 : fixed f1463 128 8=391845187522 :=
  step (rfl : fixed f1463 128 0=0) (by decide +kernel : part f1463 128 0 8=391845187522)

private theorem p1463k16 : fixed f1463 128 16=5419443837712 :=
  step p1463k8 (by decide +kernel : part f1463 128 8 8=5027598650190)

private theorem p1463k24 : fixed f1463 128 24=21751171061714 :=
  step p1463k16 (by decide +kernel : part f1463 128 16 8=16331727224002)

private theorem p1463k32 : fixed f1463 128 32=51056847128504 :=
  step p1463k24 (by decide +kernel : part f1463 128 24 8=29305676066790)

private theorem p1463k40 : fixed f1463 128 40=88916971707985 :=
  step p1463k32 (by decide +kernel : part f1463 128 32 8=37860124579481)

private theorem p1463k48 : fixed f1463 128 48=129474273987492 :=
  step p1463k40 (by decide +kernel : part f1463 128 40 8=40557302279507)

private theorem p1463k56 : fixed f1463 128 56=169334895299652 :=
  step p1463k48 (by decide +kernel : part f1463 128 48 8=39860621312160)

private theorem p1463k64 : fixed f1463 128 64=208326125072671 :=
  step p1463k56 (by decide +kernel : part f1463 128 56 8=38991229773019)

private theorem p1463k72 : fixed f1463 128 72=248719596712511 :=
  step p1463k64 (by decide +kernel : part f1463 128 64 8=40393471639840)

private theorem p1463k80 : fixed f1463 128 80=288532287231980 :=
  step p1463k72 (by decide +kernel : part f1463 128 72 8=39812690519469)

private theorem p1463k88 : fixed f1463 128 88=303253504423201 :=
  step p1463k80 (by decide +kernel : part f1463 128 80 8=14721217191221)

private theorem p1463k96 : fixed f1463 128 96=315176988184992 :=
  step p1463k88 (by decide +kernel : part f1463 128 88 8=11923483761791)

private theorem p1463k104 : fixed f1463 128 104=337112480432503 :=
  step p1463k96 (by decide +kernel : part f1463 128 96 8=21935492247511)

private theorem p1463k112 : fixed f1463 128 112=400738520185769 :=
  step p1463k104 (by decide +kernel : part f1463 128 104 8=63626039753266)

private theorem p1463k120 : fixed f1463 128 120=473272408410349 :=
  step p1463k112 (by decide +kernel : part f1463 128 112 8=72533888224580)

private theorem p1463k123 : fixed f1463 128 123=489690706240173 :=
  step p1463k120 (by decide +kernel : part f1463 128 120 3=16418297829824)

theorem n1463 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (8991/10000)) 128 123=489690706240173 := f1463_eq ▸ p1463k123

private def f1464 : Frame := ⟨(Rat.mk' (22891) 50000), (Rat.mk' (49670222787) 640000000), (Rat.mk' (523997881) 5000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1464_eq : frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (8991/10000)=f1464 := by decide +kernel

private theorem p1464k8 : fixed f1464 64 8=337154681961 :=
  step (rfl : fixed f1464 64 0=0) (by decide +kernel : part f1464 64 0 8=337154681961)

private theorem p1464k16 : fixed f1464 64 16=3033783913623 :=
  step p1464k8 (by decide +kernel : part f1464 64 8 8=2696629231662)

private theorem p1464k24 : fixed f1464 64 24=7299421168233 :=
  step p1464k16 (by decide +kernel : part f1464 64 16 8=4265637254610)

private theorem p1464k32 : fixed f1464 64 32=11264904921339 :=
  step p1464k24 (by decide +kernel : part f1464 64 24 8=3965483753106)

private theorem p1464k40 : fixed f1464 64 40=15074442149341 :=
  step p1464k32 (by decide +kernel : part f1464 64 32 8=3809537228002)

private theorem p1464k48 : fixed f1464 64 48=16145247214478 :=
  step p1464k40 (by decide +kernel : part f1464 64 40 8=1070805065137)

private theorem p1464k56 : fixed f1464 64 56=20099410973061 :=
  step p1464k48 (by decide +kernel : part f1464 64 48 8=3954163758583)

private theorem p1464k62 : fixed f1464 64 62=24632287602184 :=
  step p1464k56 (by decide +kernel : part f1464 64 56 6=4532876629123)

theorem n1464 : fixed (frame ⟨⟨(42891/100000),(22891/50000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (8991/10000)) 64 62=24632287602184 := f1464_eq ▸ p1464k62

private def f1646 : Frame := ⟨(Rat.mk' (48673) 100000), (Rat.mk' (3667985167) 50000000), (Rat.mk' (63964645083) 640000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2527441) 4000000)⟩

private theorem f1646_eq : frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4611/5000)=f1646 := by decide +kernel

private theorem p1646k8 : fixed f1646 128 8=399378972845 :=
  step (rfl : fixed f1646 128 0=0) (by decide +kernel : part f1646 128 0 8=399378972845)

private theorem p1646k16 : fixed f1646 128 16=5870127271512 :=
  step p1646k8 (by decide +kernel : part f1646 128 8 8=5470748298667)

private theorem p1646k24 : fixed f1646 128 24=25823373829785 :=
  step p1646k16 (by decide +kernel : part f1646 128 16 8=19953246558273)

private theorem p1646k32 : fixed f1646 128 32=67492593608795 :=
  step p1646k24 (by decide +kernel : part f1646 128 24 8=41669219779010)

private theorem p1646k40 : fixed f1646 128 40=130726963796226 :=
  step p1646k32 (by decide +kernel : part f1646 128 32 8=63234370187431)

private theorem p1646k48 : fixed f1646 128 48=208251840092533 :=
  step p1646k40 (by decide +kernel : part f1646 128 40 8=77524876296307)

private theorem p1646k56 : fixed f1646 128 56=289764508723173 :=
  step p1646k48 (by decide +kernel : part f1646 128 48 8=81512668630640)

private theorem p1646k64 : fixed f1646 128 64=366062399406878 :=
  step p1646k56 (by decide +kernel : part f1646 128 56 8=76297890683705)

private theorem p1646k72 : fixed f1646 128 72=430955280497542 :=
  step p1646k64 (by decide +kernel : part f1646 128 64 8=64892881090664)

private theorem p1646k80 : fixed f1646 128 80=470728803089264 :=
  step p1646k72 (by decide +kernel : part f1646 128 72 8=39773522591722)

private theorem p1646k88 : fixed f1646 128 88=482358922173037 :=
  step p1646k80 (by decide +kernel : part f1646 128 80 8=11630119083773)

private theorem p1646k96 : fixed f1646 128 96=491936467655801 :=
  step p1646k88 (by decide +kernel : part f1646 128 88 8=9577545482764)

private theorem p1646k99 : fixed f1646 128 99=496439481085101 :=
  step p1646k96 (by decide +kernel : part f1646 128 96 3=4503013429300)

theorem n1646 : fixed (frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4611/5000)) 128 99=496439481085101 := f1646_eq ▸ p1646k99

private def f1647 : Frame := ⟨(Rat.mk' (48673) 100000), (Rat.mk' (1571993643) 20000000), (Rat.mk' (21321548361) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2527441) 4000000)⟩

private theorem f1647_eq : frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4611/5000)=f1647 := by decide +kernel

private theorem p1647k8 : fixed f1647 64 8=367964472812 :=
  step (rfl : fixed f1647 64 0=0) (by decide +kernel : part f1647 64 0 8=367964472812)

private theorem p1647k16 : fixed f1647 64 16=4189393297747 :=
  step p1647k8 (by decide +kernel : part f1647 64 8 8=3821428824935)

private theorem p1647k24 : fixed f1647 64 24=12734719930525 :=
  step p1647k16 (by decide +kernel : part f1647 64 16 8=8545326632778)

private theorem p1647k32 : fixed f1647 64 32=22074516424189 :=
  step p1647k24 (by decide +kernel : part f1647 64 24 8=9339796493664)

private theorem p1647k40 : fixed f1647 64 40=28012236738440 :=
  step p1647k32 (by decide +kernel : part f1647 64 32 8=5937720314251)

private theorem p1647k48 : fixed f1647 64 48=29123685124107 :=
  step p1647k40 (by decide +kernel : part f1647 64 40 8=1111448385667)

private theorem p1647k56 : fixed f1647 64 56=29795492304397 :=
  step p1647k48 (by decide +kernel : part f1647 64 48 8=671807180290)

private theorem p1647k64 : fixed f1647 64 64=29830390667603 :=
  step p1647k56 (by decide +kernel : part f1647 64 56 8=34898363206)

theorem n1647 : fixed (frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4611/5000)) 64 64=29830390667603 := f1647_eq ▸ p1647k64

private def f1648 : Frame := ⟨(Rat.mk' (48673) 100000), (Rat.mk' (33011866503) 400000000), (Rat.mk' (2369060929) 20000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2527441) 4000000)⟩

private theorem f1648_eq : frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (4611/5000)=f1648 := by decide +kernel

private theorem p1648k8 : fixed f1648 64 8=365906783519 :=
  step (rfl : fixed f1648 64 0=0) (by decide +kernel : part f1648 64 0 8=365906783519)

private theorem p1648k16 : fixed f1648 64 16=4095582649311 :=
  step p1648k8 (by decide +kernel : part f1648 64 8 8=3729675865792)

private theorem p1648k24 : fixed f1648 64 24=12159121012064 :=
  step p1648k16 (by decide +kernel : part f1648 64 16 8=8063538362753)

private theorem p1648k32 : fixed f1648 64 32=20570993844267 :=
  step p1648k24 (by decide +kernel : part f1648 64 24 8=8411872832203)

private theorem p1648k40 : fixed f1648 64 40=25616439836715 :=
  step p1648k32 (by decide +kernel : part f1648 64 32 8=5045445992448)

private theorem p1648k48 : fixed f1648 64 48=26452616416938 :=
  step p1648k40 (by decide +kernel : part f1648 64 40 8=836176580223)

private theorem p1648k56 : fixed f1648 64 56=26936106934891 :=
  step p1648k48 (by decide +kernel : part f1648 64 48 8=483490517953)

private theorem p1648k64 : fixed f1648 64 64=26957609943279 :=
  step p1648k56 (by decide +kernel : part f1648 64 56 8=21503008388)

theorem n1648 : fixed (frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (4611/5000)) 64 64=26957609943279 := f1648_eq ▸ p1648k64

private def f1650 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (16583426503) 200000000), (Rat.mk' (23928686721) 200000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1650_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4557/5000)=f1650 := by decide +kernel

private theorem p1650k8 : fixed f1650 128 8=398029376973 :=
  step (rfl : fixed f1650 128 0=0) (by decide +kernel : part f1650 128 0 8=398029376973)

private theorem p1650k16 : fixed f1650 128 16=5785660331906 :=
  step p1650k8 (by decide +kernel : part f1650 128 8 8=5387630954933)

private theorem p1650k24 : fixed f1650 128 24=25002812437563 :=
  step p1650k16 (by decide +kernel : part f1650 128 16 8=19217152105657)

private theorem p1650k32 : fixed f1650 128 32=63871417351360 :=
  step p1650k24 (by decide +kernel : part f1650 128 24 8=38868604913797)

private theorem p1650k40 : fixed f1650 128 40=120552703500579 :=
  step p1650k32 (by decide +kernel : part f1650 128 32 8=56681286149219)

private theorem p1650k48 : fixed f1650 128 48=186975196705093 :=
  step p1650k40 (by decide +kernel : part f1650 128 40 8=66422493204514)

private theorem p1650k56 : fixed f1650 128 56=253560450823834 :=
  step p1650k48 (by decide +kernel : part f1650 128 48 8=66585254118741)

private theorem p1650k64 : fixed f1650 128 64=312969498215602 :=
  step p1650k56 (by decide +kernel : part f1650 128 56 8=59409047391768)

private theorem p1650k72 : fixed f1650 128 72=361169235794832 :=
  step p1650k64 (by decide +kernel : part f1650 128 64 8=48199737579230)

private theorem p1650k80 : fixed f1650 128 80=387337039724588 :=
  step p1650k72 (by decide +kernel : part f1650 128 72 8=26167803929756)

private theorem p1650k88 : fixed f1650 128 88=393779806611608 :=
  step p1650k80 (by decide +kernel : part f1650 128 80 8=6442766887020)

private theorem p1650k96 : fixed f1650 128 96=398961642188364 :=
  step p1650k88 (by decide +kernel : part f1650 128 88 8=5181835576756)

private theorem p1650k104 : fixed f1650 128 104=404316669311674 :=
  step p1650k96 (by decide +kernel : part f1650 128 96 8=5355027123310)

private theorem p1650k112 : fixed f1650 128 112=405955049177165 :=
  step p1650k104 (by decide +kernel : part f1650 128 104 8=1638379865491)

private theorem p1650k120 : fixed f1650 128 120=406245915905920 :=
  step p1650k112 (by decide +kernel : part f1650 128 112 8=290866728755)

private theorem p1650k128 : fixed f1650 128 128=406271583124101 :=
  step p1650k120 (by decide +kernel : part f1650 128 120 8=25667218181)

theorem n1650 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,450⟩,⟨0,1⟩⟩ (4557/5000)) 128 128=406271583124101 := f1650_eq ▸ p1650k128

private def f1651 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (149250838527) 1600000000), (Rat.mk' (2658742969) 20000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1651_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (4557/5000)=f1651 := by decide +kernel

private theorem p1651k8 : fixed f1651 64 8=360519372671 :=
  step (rfl : fixed f1651 64 0=0) (by decide +kernel : part f1651 64 0 8=360519372671)

private theorem p1651k16 : fixed f1651 64 16=3863016600666 :=
  step p1651k8 (by decide +kernel : part f1651 64 8 8=3502497227995)

private theorem p1651k24 : fixed f1651 64 24=10847036185696 :=
  step p1651k16 (by decide +kernel : part f1651 64 16 8=6984019585030)

private theorem p1651k32 : fixed f1651 64 32=17454190731368 :=
  step p1651k24 (by decide +kernel : part f1651 64 24 8=6607154545672)

private theorem p1651k40 : fixed f1651 64 40=20944121759449 :=
  step p1651k32 (by decide +kernel : part f1651 64 32 8=3489931028081)

private theorem p1651k48 : fixed f1651 64 48=21380602330660 :=
  step p1651k40 (by decide +kernel : part f1651 64 40 8=436480571211)

private theorem p1651k56 : fixed f1651 64 56=21632889799414 :=
  step p1651k48 (by decide +kernel : part f1651 64 48 8=252287468754)

private theorem p1651k64 : fixed f1651 64 64=21641004225830 :=
  step p1651k56 (by decide +kernel : part f1651 64 56 8=8114426416)

theorem n1651 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨450,500⟩,⟨0,1⟩⟩ (4557/5000)) 64 64=21641004225830 := f1651_eq ▸ p1651k64

private def f1654 : Frame := ⟨(Rat.mk' (48673) 100000), (Rat.mk' (3667985167) 50000000), (Rat.mk' (21321548361) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3840669609) 5000000000)⟩

private theorem f1654_eq : frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (2273/2500)=f1654 := by decide +kernel

private theorem p1654k8 : fixed f1654 64 8=360519039154 :=
  step (rfl : fixed f1654 64 0=0) (by decide +kernel : part f1654 64 0 8=360519039154)

private theorem p1654k16 : fixed f1654 64 16=3893876696082 :=
  step p1654k8 (by decide +kernel : part f1654 64 8 8=3533357656928)

private theorem p1654k24 : fixed f1654 64 24=11318756220590 :=
  step p1654k16 (by decide +kernel : part f1654 64 16 8=7424879524508)

private theorem p1654k32 : fixed f1654 64 32=19598806289233 :=
  step p1654k24 (by decide +kernel : part f1654 64 24 8=8280050068643)

private theorem p1654k40 : fixed f1654 64 40=26127367770782 :=
  step p1654k32 (by decide +kernel : part f1654 64 32 8=6528561481549)

private theorem p1654k48 : fixed f1654 64 48=27752967682393 :=
  step p1654k40 (by decide +kernel : part f1654 64 40 8=1625599911611)

private theorem p1654k56 : fixed f1654 64 56=29870011283186 :=
  step p1654k48 (by decide +kernel : part f1654 64 48 8=2117043600793)

private theorem p1654k64 : fixed f1654 64 64=30191504993057 :=
  step p1654k56 (by decide +kernel : part f1654 64 56 8=321493709871)

theorem n1654 : fixed (frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,450⟩,⟨0,1⟩⟩ (2273/2500)) 64 64=30191504993057 := f1654_eq ▸ p1654k64

private def f1655 : Frame := ⟨(Rat.mk' (48673) 100000), (Rat.mk' (33011866503) 400000000), (Rat.mk' (2369060929) 20000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3840669609) 5000000000)⟩

private theorem f1655_eq : frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ (2273/2500)=f1655 := by decide +kernel

private theorem p1655k8 : fixed f1655 64 8=354619376023 :=
  step (rfl : fixed f1655 64 0=0) (by decide +kernel : part f1655 64 0 8=354619376023)

private theorem p1655k16 : fixed f1655 64 16=3649269529532 :=
  step p1655k8 (by decide +kernel : part f1655 64 8 8=3294650153509)

private theorem p1655k24 : fixed f1655 64 24=9964357943846 :=
  step p1655k16 (by decide +kernel : part f1655 64 16 8=6315088414314)

private theorem p1655k32 : fixed f1655 64 32=16238927931571 :=
  step p1655k24 (by decide +kernel : part f1655 64 24 8=6274569987725)

private theorem p1655k40 : fixed f1655 64 40=20610927745420 :=
  step p1655k32 (by decide +kernel : part f1655 64 32 8=4371999813849)

private theorem p1655k48 : fixed f1655 64 48=21447104325643 :=
  step p1655k40 (by decide +kernel : part f1655 64 40 8=836176580223)

private theorem p1655k56 : fixed f1655 64 56=22491826383574 :=
  step p1655k48 (by decide +kernel : part f1655 64 48 8=1044722057931)

private theorem p1655k64 : fixed f1655 64 64=22615033249389 :=
  step p1655k56 (by decide +kernel : part f1655 64 56 8=123206865815)

theorem n1655 : fixed (frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨450,500⟩,⟨0,1⟩⟩ (2273/2500)) 64 64=22615033249389 := f1655_eq ▸ p1655k64

private def f1656 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (16583426503) 200000000), (Rat.mk' (2658742969) 20000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1656_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8971/10000)=f1656 := by decide +kernel

private theorem p1656k8 : fixed f1656 64 8=354543067621 :=
  step (rfl : fixed f1656 64 0=0) (by decide +kernel : part f1656 64 0 8=354543067621)

private theorem p1656k16 : fixed f1656 64 16=3651022433594 :=
  step p1656k8 (by decide +kernel : part f1656 64 8 8=3296479365973)

private theorem p1656k24 : fixed f1656 64 24=10019245804224 :=
  step p1656k16 (by decide +kernel : part f1656 64 16 8=6368223370630)

private theorem p1656k32 : fixed f1656 64 32=16516458974779 :=
  step p1656k24 (by decide +kernel : part f1656 64 24 8=6497213170555)

private theorem p1656k40 : fixed f1656 64 40=21182054222723 :=
  step p1656k32 (by decide +kernel : part f1656 64 32 8=4665595247944)

private theorem p1656k48 : fixed f1656 64 48=22094865453855 :=
  step p1656k40 (by decide +kernel : part f1656 64 40 8=912811231132)

private theorem p1656k56 : fixed f1656 64 56=23343607642915 :=
  step p1656k48 (by decide +kernel : part f1656 64 48 8=1248742189060)

private theorem p1656k64 : fixed f1656 64 64=23501930415624 :=
  step p1656k56 (by decide +kernel : part f1656 64 56 8=158322772709)

theorem n1656 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8971/10000)) 64 64=23501930415624 := f1656_eq ▸ p1656k64

private def f1658 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (3667985167) 50000000), (Rat.mk' (7976228907) 64000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1658_eq : frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2179/2500)=f1658 := by decide +kernel

private theorem p1658k8 : fixed f1658 128 8=393662693155 :=
  step (rfl : fixed f1658 128 0=0) (by decide +kernel : part f1658 128 0 8=393662693155)

private theorem p1658k16 : fixed f1658 128 16=5528172364246 :=
  step p1658k8 (by decide +kernel : part f1658 128 8 8=5134509671091)

private theorem p1658k24 : fixed f1658 128 24=22733397358650 :=
  step p1658k16 (by decide +kernel : part f1658 128 16 8=17205224994404)

private theorem p1658k32 : fixed f1658 128 32=55082103685956 :=
  step p1658k24 (by decide +kernel : part f1658 128 24 8=32348706327306)

private theorem p1658k40 : fixed f1658 128 40=99560478334263 :=
  step p1658k32 (by decide +kernel : part f1658 128 32 8=44478374648307)

private theorem p1658k48 : fixed f1658 128 48=151021886004745 :=
  step p1658k40 (by decide +kernel : part f1658 128 40 8=51461407670482)

private theorem p1658k56 : fixed f1658 128 56=206342192632694 :=
  step p1658k48 (by decide +kernel : part f1658 128 48 8=55320306627949)

private theorem p1658k64 : fixed f1658 128 64=266020309855912 :=
  step p1658k56 (by decide +kernel : part f1658 128 56 8=59678117223218)

private theorem p1658k72 : fixed f1658 128 72=333877264089233 :=
  step p1658k64 (by decide +kernel : part f1658 128 64 8=67856954233321)

private theorem p1658k80 : fixed f1658 128 80=375978955095713 :=
  step p1658k72 (by decide +kernel : part f1658 128 72 8=42101691006480)

private theorem p1658k88 : fixed f1658 128 88=388596011704356 :=
  step p1658k80 (by decide +kernel : part f1658 128 80 8=12617056608643)

private theorem p1658k96 : fixed f1658 128 96=399525302349028 :=
  step p1658k88 (by decide +kernel : part f1658 128 88 8=10929290644672)

private theorem p1658k100 : fixed f1658 128 100=407653556317947 :=
  step p1658k96 (by decide +kernel : part f1658 128 96 4=8128253968919)

theorem n1658 : fixed (frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2179/2500)) 128 100=407653556317947 := f1658_eq ▸ p1658k100

private def f1660 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (1571993643) 20000000), (Rat.mk' (2658742969) 20000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (0) 1), (Rat.mk' (4610091771) 5000000000)⟩

private theorem f1660_eq : frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8839/10000)=f1660 := by decide +kernel

private theorem p1660k8 : fixed f1660 128 8=392490854782 :=
  step (rfl : fixed f1660 128 0=0) (by decide +kernel : part f1660 128 0 8=392490854782)

private theorem p1660k16 : fixed f1660 128 16=5456496564009 :=
  step p1660k8 (by decide +kernel : part f1660 128 8 8=5064005709227)

private theorem p1660k24 : fixed f1660 128 24=22057772032499 :=
  step p1660k16 (by decide +kernel : part f1660 128 16 8=16601275468490)

private theorem p1660k32 : fixed f1660 128 32=52176141905818 :=
  step p1660k24 (by decide +kernel : part f1660 128 24 8=30118369873319)

private theorem p1660k40 : fixed f1660 128 40=91464573939469 :=
  step p1660k32 (by decide +kernel : part f1660 128 32 8=39288432033651)

private theorem p1660k48 : fixed f1660 128 48=133710323295850 :=
  step p1660k40 (by decide +kernel : part f1660 128 40 8=42245749356381)

private theorem p1660k56 : fixed f1660 128 56=174892263115114 :=
  step p1660k48 (by decide +kernel : part f1660 128 48 8=41181939819264)

private theorem p1660k64 : fixed f1660 128 64=214059601101483 :=
  step p1660k56 (by decide +kernel : part f1660 128 56 8=39167337986369)

private theorem p1660k72 : fixed f1660 128 72=252330761308466 :=
  step p1660k64 (by decide +kernel : part f1660 128 64 8=38271160206983)

private theorem p1660k80 : fixed f1660 128 80=282590117656635 :=
  step p1660k72 (by decide +kernel : part f1660 128 72 8=30259356348169)

private theorem p1660k88 : fixed f1660 128 88=291314734391964 :=
  step p1660k80 (by decide +kernel : part f1660 128 80 8=8724616735329)

private theorem p1660k96 : fixed f1660 128 96=298573537527959 :=
  step p1660k88 (by decide +kernel : part f1660 128 88 8=7258803135995)

private theorem p1660k104 : fixed f1660 128 104=312483448941825 :=
  step p1660k96 (by decide +kernel : part f1660 128 96 8=13909911413866)

private theorem p1660k112 : fixed f1660 128 112=337996218026387 :=
  step p1660k104 (by decide +kernel : part f1660 128 104 8=25512769084562)

private theorem p1660k120 : fixed f1660 128 120=350340644746030 :=
  step p1660k112 (by decide +kernel : part f1660 128 112 8=12344426719643)

private theorem p1660k128 : fixed f1660 128 128=353233666567999 :=
  step p1660k120 (by decide +kernel : part f1660 128 120 8=2893021821969)

theorem n1660 : fixed (frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8839/10000)) 128 128=353233666567999 := f1660_eq ▸ p1660k128

private def f1662 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (1571993643) 20000000), (Rat.mk' (2658742969) 20000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1662_eq : frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2179/2500)=f1662 := by decide +kernel

private theorem p1662k8 : fixed f1662 16 8=36906278378 :=
  step (rfl : fixed f1662 16 0=0) (by decide +kernel : part f1662 16 0 8=36906278378)

private theorem p1662k15 : fixed f1662 16 15=50427100277 :=
  step p1662k8 (by decide +kernel : part f1662 16 8 7=13520821899)

theorem n1662 : fixed (frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (2179/2500)) 16 15=50427100277 := f1662_eq ▸ p1662k15

private def f1664 : Frame := ⟨(Rat.mk' (48673) 100000), (Rat.mk' (1571993643) 20000000), (Rat.mk' (2369060929) 20000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1664_eq : frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1107/1250)=f1664 := by decide +kernel

private theorem p1664k8 : fixed f1664 64 8=336421450326 :=
  step (rfl : fixed f1664 64 0=0) (by decide +kernel : part f1664 64 0 8=336421450326)

private theorem p1664k16 : fixed f1664 64 16=3008687957366 :=
  step p1664k8 (by decide +kernel : part f1664 64 8 8=2672266507040)

private theorem p1664k24 : fixed f1664 64 24=7191956907569 :=
  step p1664k16 (by decide +kernel : part f1664 64 16 8=4183268950203)

private theorem p1664k32 : fixed f1664 64 32=11203556808861 :=
  step p1664k24 (by decide +kernel : part f1664 64 24 8=4011599901292)

private theorem p1664k40 : fixed f1664 64 40=15237055447761 :=
  step p1664k32 (by decide +kernel : part f1664 64 32 8=4033498638900)

private theorem p1664k48 : fixed f1664 64 48=16348503833428 :=
  step p1664k40 (by decide +kernel : part f1664 64 40 8=1111448385667)

private theorem p1664k56 : fixed f1664 64 56=20633008358985 :=
  step p1664k48 (by decide +kernel : part f1664 64 48 8=4284504525557)

private theorem p1664k61 : fixed f1664 64 61=25601426363296 :=
  step p1664k56 (by decide +kernel : part f1664 64 56 5=4968418004311)

theorem n1664 : fixed (frame ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1107/1250)) 64 61=25601426363296 := f1664_eq ▸ p1664k61

private def f1665 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (7107182787) 80000000), (Rat.mk' (2658742969) 20000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1665_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1665 := by decide +kernel

private theorem p1665k8 : fixed f1665 64 8=327909513697 :=
  step (rfl : fixed f1665 64 0=0) (by decide +kernel : part f1665 64 0 8=327909513697)

private theorem p1665k16 : fixed f1665 64 16=2733022847114 :=
  step p1665k8 (by decide +kernel : part f1665 64 8 8=2405113333417)

private theorem p1665k24 : fixed f1665 64 24=6035385571394 :=
  step p1665k16 (by decide +kernel : part f1665 64 16 8=3302362724280)

private theorem p1665k32 : fixed f1665 64 32=8822615060998 :=
  step p1665k24 (by decide +kernel : part f1665 64 24 8=2787229489604)

private theorem p1665k40 : fixed f1665 64 40=11572344796616 :=
  step p1665k32 (by decide +kernel : part f1665 64 32 8=2749729735618)

private theorem p1665k48 : fixed f1665 64 48=12170922767667 :=
  step p1665k40 (by decide +kernel : part f1665 64 40 8=598577971051)

private theorem p1665k56 : fixed f1665 64 56=14764027196889 :=
  step p1665k48 (by decide +kernel : part f1665 64 48 8=2593104429222)

private theorem p1665k63 : fixed f1665 64 63=18623724271610 :=
  step p1665k56 (by decide +kernel : part f1665 64 56 7=3859697074721)

theorem n1665 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2179/2500)) 64 63=18623724271610 := f1665_eq ▸ p1665k63

private def f1686 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (188540080917752529) 2500000000000000), (Rat.mk' (9633792) 78125), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1686_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)=f1686 := by decide +kernel

private theorem p1686k8 : fixed f1686 128 8=393275478854 :=
  step (rfl : fixed f1686 128 0=0) (by decide +kernel : part f1686 128 0 8=393275478854)

private theorem p1686k16 : fixed f1686 128 16=5505303946533 :=
  step p1686k8 (by decide +kernel : part f1686 128 8 8=5112028467679)

private theorem p1686k24 : fixed f1686 128 24=22551447725992 :=
  step p1686k16 (by decide +kernel : part f1686 128 16 8=17046143779459)

private theorem p1686k32 : fixed f1686 128 32=54475081964344 :=
  step p1686k24 (by decide +kernel : part f1686 128 24 8=31923634238352)

private theorem p1686k40 : fixed f1686 128 40=98374446560261 :=
  step p1686k32 (by decide +kernel : part f1686 128 32 8=43899364595917)

private theorem p1686k48 : fixed f1686 128 48=149623028035243 :=
  step p1686k40 (by decide +kernel : part f1686 128 40 8=51248581474982)

private theorem p1686k56 : fixed f1686 128 56=205949230395622 :=
  step p1686k48 (by decide +kernel : part f1686 128 48 8=56326202360379)

private theorem p1686k64 : fixed f1686 128 64=269079192374063 :=
  step p1686k56 (by decide +kernel : part f1686 128 56 8=63129961978441)

private theorem p1686k72 : fixed f1686 128 72=342907062239810 :=
  step p1686k64 (by decide +kernel : part f1686 128 64 8=73827869865747)

private theorem p1686k80 : fixed f1686 128 80=384454930910523 :=
  step p1686k72 (by decide +kernel : part f1686 128 72 8=41547868670713)

private theorem p1686k88 : fixed f1686 128 88=397310067212821 :=
  step p1686k80 (by decide +kernel : part f1686 128 80 8=12855136302298)

private theorem p1686k96 : fixed f1686 128 96=409370063437896 :=
  step p1686k88 (by decide +kernel : part f1686 128 88 8=12059996225075)

private theorem p1686k98 : fixed f1686 128 98=413480285893451 :=
  step p1686k96 (by decide +kernel : part f1686 128 96 2=4110222455555)

theorem n1686 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8421/10000)) 128 98=413480285893451 := f1686_eq ▸ p1686k98

private def f1721 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (14909730361344) 152587890625), (Rat.mk' (153015) 1024), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1721_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8619/10000)=f1721 := by decide +kernel

private theorem p1721k8 : fixed f1721 128 8=396044807827 :=
  step (rfl : fixed f1721 128 0=0) (by decide +kernel : part f1721 128 0 8=396044807827)

private theorem p1721k16 : fixed f1721 128 16=5664080855127 :=
  step p1721k8 (by decide +kernel : part f1721 128 8 8=5268036047300)

private theorem p1721k24 : fixed f1721 128 24=23873202603461 :=
  step p1721k16 (by decide +kernel : part f1721 128 16 8=18209121748334)

private theorem p1721k32 : fixed f1721 128 32=59182607474823 :=
  step p1721k24 (by decide +kernel : part f1721 128 24 8=35309404871362)

private theorem p1721k40 : fixed f1721 128 40=108327668331402 :=
  step p1721k32 (by decide +kernel : part f1721 128 32 8=49145060856579)

private theorem p1721k48 : fixed f1721 128 48=163491564882303 :=
  step p1721k40 (by decide +kernel : part f1721 128 40 8=55163896550901)

private theorem p1721k56 : fixed f1721 128 56=217104946500391 :=
  step p1721k48 (by decide +kernel : part f1721 128 48 8=53613381618088)

private theorem p1721k64 : fixed f1721 128 64=264366507057837 :=
  step p1721k56 (by decide +kernel : part f1721 128 56 8=47261560557446)

private theorem p1721k72 : fixed f1721 128 72=302627014308328 :=
  step p1721k64 (by decide +kernel : part f1721 128 64 8=38260507250491)

private theorem p1721k80 : fixed f1721 128 80=318341465170324 :=
  step p1721k72 (by decide +kernel : part f1721 128 72 8=15714450861996)

private theorem p1721k88 : fixed f1721 128 88=321729211416916 :=
  step p1721k80 (by decide +kernel : part f1721 128 80 8=3387746246592)

private theorem p1721k96 : fixed f1721 128 96=324788846406564 :=
  step p1721k88 (by decide +kernel : part f1721 128 88 8=3059634989648)

private theorem p1721k101 : fixed f1721 128 101=327643914031512 :=
  step p1721k96 (by decide +kernel : part f1721 128 96 5=2855067624948)

theorem n1721 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8619/10000)) 128 101=327643914031512 := f1721_eq ▸ p1721k101

private def f1722 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (14276548378624) 152587890625), (Rat.mk' (153015) 1024), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (6742413) 8000000)⟩

private theorem f1722_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4217/5000)=f1722 := by decide +kernel

private theorem p1722k8 : fixed f1722 64 8=348531470006 :=
  step (rfl : fixed f1722 64 0=0) (by decide +kernel : part f1722 64 0 8=348531470006)

private theorem p1722k16 : fixed f1722 64 16=3436180742847 :=
  step p1722k8 (by decide +kernel : part f1722 64 8 8=3087649272841)

private theorem p1722k24 : fixed f1722 64 24=9088869540078 :=
  step p1722k16 (by decide +kernel : part f1722 64 16 8=5652688797231)

private theorem p1722k32 : fixed f1722 64 32=14894733625481 :=
  step p1722k24 (by decide +kernel : part f1722 64 24 8=5805864085403)

private theorem p1722k40 : fixed f1722 64 40=18997941318726 :=
  step p1722k32 (by decide +kernel : part f1722 64 32 8=4103207693245)

private theorem p1722k48 : fixed f1722 64 48=19693152770038 :=
  step p1722k40 (by decide +kernel : part f1722 64 40 8=695211451312)

private theorem p1722k51 : fixed f1722 64 51=20152964123407 :=
  step p1722k48 (by decide +kernel : part f1722 64 48 3=459811353369)

theorem n1722 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (4217/5000)) 64 51=20152964123407 := f1722_eq ▸ p1722k51

private def f1723 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (13220263297024) 152587890625), (Rat.mk' (153015) 1024), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f1723_eq : frame ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2029/2500)=f1723 := by decide +kernel

private theorem p1723k8 : fixed f1723 128 8=390876328995 :=
  step (rfl : fixed f1723 128 0=0) (by decide +kernel : part f1723 128 0 8=390876328995)

private theorem p1723k16 : fixed f1723 128 16=5364622419746 :=
  step p1723k8 (by decide +kernel : part f1723 128 8 8=4973746090751)

private theorem p1723k24 : fixed f1723 128 24=21315814535385 :=
  step p1723k16 (by decide +kernel : part f1723 128 16 8=15951192115639)

private theorem p1723k32 : fixed f1723 128 32=49644196760158 :=
  step p1723k24 (by decide +kernel : part f1723 128 24 8=28328382224773)

private theorem p1723k40 : fixed f1723 128 40=86383905529412 :=
  step p1723k32 (by decide +kernel : part f1723 128 32 8=36739708769254)

private theorem p1723k48 : fixed f1723 128 48=127163722629887 :=
  step p1723k40 (by decide +kernel : part f1723 128 40 8=40779817100475)

private theorem p1723k56 : fixed f1723 128 56=171198203269009 :=
  step p1723k48 (by decide +kernel : part f1723 128 48 8=44034480639122)

private theorem p1723k64 : fixed f1723 128 64=221171001378305 :=
  step p1723k56 (by decide +kernel : part f1723 128 56 8=49972798109296)

private theorem p1723k72 : fixed f1723 128 72=278512447863952 :=
  step p1723k64 (by decide +kernel : part f1723 128 64 8=57341446485647)

private theorem p1723k80 : fixed f1723 128 80=305056928776322 :=
  step p1723k72 (by decide +kernel : part f1723 128 72 8=26544480912370)

private theorem p1723k88 : fixed f1723 128 88=312171576633080 :=
  step p1723k80 (by decide +kernel : part f1723 128 80 8=7114647856758)

private theorem p1723k96 : fixed f1723 128 96=318999949622475 :=
  step p1723k88 (by decide +kernel : part f1723 128 88 8=6828372989395)

private theorem p1723k101 : fixed f1723 128 101=325940234769446 :=
  step p1723k96 (by decide +kernel : part f1723 128 96 5=6940285146971)

theorem n1723 : fixed (frame ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (2029/2500)) 128 101=325940234769446 := f1723_eq ▸ p1723k101

private def f1785 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (215310325774300969) 2500000000000000), (Rat.mk' (5189166703) 40000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1312859) 2000000)⟩

private theorem f1785_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8999/10000)=f1785 := by decide +kernel

private theorem p1785k8 : fixed f1785 128 8=397603397770 :=
  step (rfl : fixed f1785 128 0=0) (by decide +kernel : part f1785 128 0 8=397603397770)

private theorem p1785k16 : fixed f1785 128 16=5759300427599 :=
  step p1785k8 (by decide +kernel : part f1785 128 8 8=5361697029829)

private theorem p1785k24 : fixed f1785 128 24=24755414088138 :=
  step p1785k16 (by decide +kernel : part f1785 128 16 8=18996113660539)

private theorem p1785k32 : fixed f1785 128 32=62831901616741 :=
  step p1785k24 (by decide +kernel : part f1785 128 24 8=38076487528603)

private theorem p1785k40 : fixed f1785 128 40=117810768334332 :=
  step p1785k32 (by decide +kernel : part f1785 128 32 8=54978866717591)

private theorem p1785k48 : fixed f1785 128 48=181661380088660 :=
  step p1785k40 (by decide +kernel : part f1785 128 40 8=63850611754328)

private theorem p1785k56 : fixed f1785 128 56=245275860616869 :=
  step p1785k48 (by decide +kernel : part f1785 128 48 8=63614480528209)

private theorem p1785k64 : fixed f1785 128 64=301937271385398 :=
  step p1785k56 (by decide +kernel : part f1785 128 56 8=56661410768529)

private theorem p1785k72 : fixed f1785 128 72=348063153221660 :=
  step p1785k64 (by decide +kernel : part f1785 128 64 8=46125881836262)

private theorem p1785k80 : fixed f1785 128 80=371643610528821 :=
  step p1785k72 (by decide +kernel : part f1785 128 72 8=23580457307161)

private theorem p1785k88 : fixed f1785 128 88=377273906746967 :=
  step p1785k80 (by decide +kernel : part f1785 128 80 8=5630296218146)

private theorem p1785k96 : fixed f1785 128 96=381946746888809 :=
  step p1785k88 (by decide +kernel : part f1785 128 88 8=4672840141842)

theorem n1785 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ (8999/10000)) 128 96=381946746888809 := f1785_eq ▸ p1785k96

end Borcea.HighDrift.Light.Medium400
