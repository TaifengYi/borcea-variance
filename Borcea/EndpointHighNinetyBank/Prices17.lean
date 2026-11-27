import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f532 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (24738404561) 500000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f532_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f532 := by decide +kernel

private theorem p532k8 : fixed f532 64 8=340433930679 :=
  step (rfl : fixed f532 64 0=0) (by decide +kernel : part f532 64 0 8=340433930679)

private theorem p532k16 : fixed f532 64 16=3102752133330 :=
  step p532k8 (by decide +kernel : part f532 64 8 8=2762318202651)

private theorem p532k24 : fixed f532 64 24=7286447681572 :=
  step p532k16 (by decide +kernel : part f532 64 16 8=4183695548242)

private theorem p532k32 : fixed f532 64 32=10443688072562 :=
  step p532k24 (by decide +kernel : part f532 64 24 8=3157240390990)

private theorem p532k40 : fixed f532 64 40=12720133415937 :=
  step p532k32 (by decide +kernel : part f532 64 32 8=2276445343375)

private theorem p532k48 : fixed f532 64 48=16012659233372 :=
  step p532k40 (by decide +kernel : part f532 64 40 8=3292525817435)

private theorem p532k55 : fixed f532 64 55=31263011006859 :=
  step p532k48 (by decide +kernel : part f532 64 48 7=15250351773487)

theorem n532 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 55=31263011006859 := f532_eq ▸ p532k55

private def f535 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f535_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ : Slab).box) 0=f535 := by decide +kernel

private theorem p535k8 : fixed f535 16 8=61506967578 :=
  step (rfl : fixed f535 16 0=0) (by decide +kernel : part f535 16 0 8=61506967578)

private theorem p535k14 : fixed f535 16 14=121846649120 :=
  step p535k8 (by decide +kernel : part f535 16 8 6=60339681542)

theorem n535 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,4,8⟩ : Slab).box) 0) 16 14=121846649120 := f535_eq ▸ p535k14

private def f536 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (5312649641) 125000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f536_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,8,0⟩ : Slab).box) 0=f536 := by decide +kernel

private theorem p536k8 : fixed f536 32 8=224327967729 :=
  step (rfl : fixed f536 32 0=0) (by decide +kernel : part f536 32 0 8=224327967729)

private theorem p536k16 : fixed f536 32 16=811289015611 :=
  step p536k8 (by decide +kernel : part f536 32 8 8=586961047882)

private theorem p536k24 : fixed f536 32 24=1049070765220 :=
  step p536k16 (by decide +kernel : part f536 32 16 8=237781749609)

private theorem p536k29 : fixed f536 32 29=1904821672528 :=
  step p536k24 (by decide +kernel : part f536 32 24 5=855750907308)

theorem n536 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),(3/4)⟩⟩,8,0⟩ : Slab).box) 0) 32 29=1904821672528 := f536_eq ▸ p536k29

private def f540 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (586669) 10000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f540_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f540 := by decide +kernel

private theorem p540k8 : fixed f540 64 8=349454869419 :=
  step (rfl : fixed f540 64 0=0) (by decide +kernel : part f540 64 0 8=349454869419)

private theorem p540k16 : fixed f540 64 16=3434472442652 :=
  step p540k8 (by decide +kernel : part f540 64 8 8=3085017573233)

private theorem p540k24 : fixed f540 64 24=8840138512159 :=
  step p540k16 (by decide +kernel : part f540 64 16 8=5405666069507)

private theorem p540k32 : fixed f540 64 32=13731791381127 :=
  step p540k24 (by decide +kernel : part f540 64 24 8=4891652868968)

private theorem p540k40 : fixed f540 64 40=17870363823963 :=
  step p540k32 (by decide +kernel : part f540 64 32 8=4138572442836)

private theorem p540k48 : fixed f540 64 48=24098911326725 :=
  step p540k40 (by decide +kernel : part f540 64 40 8=6228547502762)

private theorem p540k54 : fixed f540 64 54=41420037579633 :=
  step p540k48 (by decide +kernel : part f540 64 48 6=17321126252908)

theorem n540 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 64 54=41420037579633 := f540_eq ▸ p540k54

private def f541 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (6201052591) 125000000), (Rat.mk' (334519) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f541_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f541 := by decide +kernel

private theorem p541k8 : fixed f541 32 8=206993483199 :=
  step (rfl : fixed f541 32 0=0) (by decide +kernel : part f541 32 0 8=206993483199)

private theorem p541k16 : fixed f541 32 16=721897152978 :=
  step p541k8 (by decide +kernel : part f541 32 8 8=514903669779)

private theorem p541k24 : fixed f541 32 24=1142412687029 :=
  step p541k16 (by decide +kernel : part f541 32 16 8=420515534051)

private theorem p541k27 : fixed f541 32 27=1998826918758 :=
  step p541k24 (by decide +kernel : part f541 32 24 3=856414231729)

theorem n541 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 32 27=1998826918758 := f541_eq ▸ p541k27

private def f542 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (24738404561) 500000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f542_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0=f542 := by decide +kernel

private theorem p542k8 : fixed f542 64 8=340433930679 :=
  step (rfl : fixed f542 64 0=0) (by decide +kernel : part f542 64 0 8=340433930679)

private theorem p542k16 : fixed f542 64 16=3102752133330 :=
  step p542k8 (by decide +kernel : part f542 64 8 8=2762318202651)

private theorem p542k24 : fixed f542 64 24=7286447681572 :=
  step p542k16 (by decide +kernel : part f542 64 16 8=4183695548242)

private theorem p542k32 : fixed f542 64 32=10443688072562 :=
  step p542k24 (by decide +kernel : part f542 64 24 8=3157240390990)

private theorem p542k40 : fixed f542 64 40=12720133415937 :=
  step p542k32 (by decide +kernel : part f542 64 32 8=2276445343375)

private theorem p542k48 : fixed f542 64 48=16012659233372 :=
  step p542k40 (by decide +kernel : part f542 64 40 8=3292525817435)

private theorem p542k55 : fixed f542 64 55=31263011006859 :=
  step p542k48 (by decide +kernel : part f542 64 48 7=15250351773487)

theorem n542 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,4,8⟩ : Slab).box) 0) 64 55=31263011006859 := f542_eq ▸ p542k55

private def f546 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (586669) 10000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f546_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f546 := by decide +kernel

private theorem p546k8 : fixed f546 64 8=349454869419 :=
  step (rfl : fixed f546 64 0=0) (by decide +kernel : part f546 64 0 8=349454869419)

private theorem p546k16 : fixed f546 64 16=3434472442652 :=
  step p546k8 (by decide +kernel : part f546 64 8 8=3085017573233)

private theorem p546k24 : fixed f546 64 24=8840138512159 :=
  step p546k16 (by decide +kernel : part f546 64 16 8=5405666069507)

private theorem p546k32 : fixed f546 64 32=13731791381127 :=
  step p546k24 (by decide +kernel : part f546 64 24 8=4891652868968)

private theorem p546k40 : fixed f546 64 40=17870363823963 :=
  step p546k32 (by decide +kernel : part f546 64 32 8=4138572442836)

private theorem p546k48 : fixed f546 64 48=24098911326725 :=
  step p546k40 (by decide +kernel : part f546 64 40 8=6228547502762)

private theorem p546k54 : fixed f546 64 54=41420037579633 :=
  step p546k48 (by decide +kernel : part f546 64 48 6=17321126252908)

theorem n546 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 64 54=41420037579633 := f546_eq ▸ p546k54

private def f547 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (6201052591) 125000000), (Rat.mk' (334519) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f547_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f547 := by decide +kernel

private theorem p547k8 : fixed f547 32 8=206993483199 :=
  step (rfl : fixed f547 32 0=0) (by decide +kernel : part f547 32 0 8=206993483199)

private theorem p547k16 : fixed f547 32 16=721897152978 :=
  step p547k8 (by decide +kernel : part f547 32 8 8=514903669779)

private theorem p547k24 : fixed f547 32 24=1142412687029 :=
  step p547k16 (by decide +kernel : part f547 32 16 8=420515534051)

private theorem p547k27 : fixed f547 32 27=1998826918758 :=
  step p547k24 (by decide +kernel : part f547 32 24 3=856414231729)

theorem n547 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 32 27=1998826918758 := f547_eq ▸ p547k27

private def f550 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (586669) 10000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f550_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f550 := by decide +kernel

private theorem p550k8 : fixed f550 64 8=349454869419 :=
  step (rfl : fixed f550 64 0=0) (by decide +kernel : part f550 64 0 8=349454869419)

private theorem p550k16 : fixed f550 64 16=3434472442652 :=
  step p550k8 (by decide +kernel : part f550 64 8 8=3085017573233)

private theorem p550k24 : fixed f550 64 24=8840138512159 :=
  step p550k16 (by decide +kernel : part f550 64 16 8=5405666069507)

private theorem p550k32 : fixed f550 64 32=13731791381127 :=
  step p550k24 (by decide +kernel : part f550 64 24 8=4891652868968)

private theorem p550k40 : fixed f550 64 40=17870363823963 :=
  step p550k32 (by decide +kernel : part f550 64 32 8=4138572442836)

private theorem p550k48 : fixed f550 64 48=24098911326725 :=
  step p550k40 (by decide +kernel : part f550 64 40 8=6228547502762)

private theorem p550k54 : fixed f550 64 54=41420037579633 :=
  step p550k48 (by decide +kernel : part f550 64 48 6=17321126252908)

theorem n550 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 64 54=41420037579633 := f550_eq ▸ p550k54

private def f551 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5312649641) 125000000), (Rat.mk' (586669) 10000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f551_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0=f551 := by decide +kernel

private theorem p551k8 : fixed f551 128 8=393344051104 :=
  step (rfl : fixed f551 128 0=0) (by decide +kernel : part f551 128 0 8=393344051104)

private theorem p551k16 : fixed f551 128 16=5503315772311 :=
  step p551k8 (by decide +kernel : part f551 128 8 8=5109971721207)

private theorem p551k24 : fixed f551 128 24=22424377530400 :=
  step p551k16 (by decide +kernel : part f551 128 16 8=16921061758089)

private theorem p551k32 : fixed f551 128 32=53362332967247 :=
  step p551k24 (by decide +kernel : part f551 128 24 8=30937955436847)

private theorem p551k40 : fixed f551 128 40=93596719737950 :=
  step p551k32 (by decide +kernel : part f551 128 32 8=40234386770703)

private theorem p551k48 : fixed f551 128 48=135834469579812 :=
  step p551k40 (by decide +kernel : part f551 128 40 8=42237749841862)

private theorem p551k56 : fixed f551 128 56=174886746606503 :=
  step p551k48 (by decide +kernel : part f551 128 48 8=39052277026691)

private theorem p551k64 : fixed f551 128 64=209149084514801 :=
  step p551k56 (by decide +kernel : part f551 128 56 8=34262337908298)

private theorem p551k72 : fixed f551 128 72=239817708950955 :=
  step p551k64 (by decide +kernel : part f551 128 64 8=30668624436154)

private theorem p551k80 : fixed f551 128 80=270019159030993 :=
  step p551k72 (by decide +kernel : part f551 128 72 8=30201450080038)

private theorem p551k88 : fixed f551 128 88=305504345254293 :=
  step p551k80 (by decide +kernel : part f551 128 80 8=35485186223300)

private theorem p551k96 : fixed f551 128 96=359864008446342 :=
  step p551k88 (by decide +kernel : part f551 128 88 8=54359663192049)

private theorem p551k104 : fixed f551 128 104=479575177743839 :=
  step p551k96 (by decide +kernel : part f551 128 96 8=119711169297497)

private theorem p551k109 : fixed f551 128 109=642672954126202 :=
  step p551k104 (by decide +kernel : part f551 128 104 5=163097776382363)

theorem n551 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0) 128 109=642672954126202 := f551_eq ▸ p551k109

private def f552 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (6201052591) 125000000), (Rat.mk' (334519) 5000), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f552_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0=f552 := by decide +kernel

private theorem p552k8 : fixed f552 128 8=390616845387 :=
  step (rfl : fixed f552 128 0=0) (by decide +kernel : part f552 128 0 8=390616845387)

private theorem p552k16 : fixed f552 128 16=5343072818136 :=
  step p552k8 (by decide +kernel : part f552 128 8 8=4952455972749)

private theorem p552k24 : fixed f552 128 24=21013308568460 :=
  step p552k16 (by decide +kernel : part f552 128 16 8=15670235750324)

private theorem p552k32 : fixed f552 128 32=47845383156062 :=
  step p552k24 (by decide +kernel : part f552 128 24 8=26832074587602)

private theorem p552k40 : fixed f552 128 40=79984847157610 :=
  step p552k32 (by decide +kernel : part f552 128 32 8=32139464001548)

private theorem p552k48 : fixed f552 128 48=110695760460742 :=
  step p552k40 (by decide +kernel : part f552 128 40 8=30710913303132)

private theorem p552k56 : fixed f552 128 56=136397449319476 :=
  step p552k48 (by decide +kernel : part f552 128 48 8=25701688858734)

private theorem p552k64 : fixed f552 128 64=156849501309967 :=
  step p552k56 (by decide +kernel : part f552 128 56 8=20452051990491)

private theorem p552k72 : fixed f552 128 72=173639876424171 :=
  step p552k64 (by decide +kernel : part f552 128 64 8=16790375114204)

private theorem p552k80 : fixed f552 128 80=189140433972432 :=
  step p552k72 (by decide +kernel : part f552 128 72 8=15500557548261)

private theorem p552k88 : fixed f552 128 88=206812096107747 :=
  step p552k80 (by decide +kernel : part f552 128 80 8=17671662135315)

private theorem p552k96 : fixed f552 128 96=234397901270623 :=
  step p552k88 (by decide +kernel : part f552 128 88 8=27585805162876)

private theorem p552k104 : fixed f552 128 104=300505689265618 :=
  step p552k96 (by decide +kernel : part f552 128 96 8=66107787994995)

private theorem p552k111 : fixed f552 128 111=460656102592991 :=
  step p552k104 (by decide +kernel : part f552 128 104 7=160150413327373)

theorem n552 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0) 128 111=460656102592991 := f552_eq ▸ p552k111

private def f554 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (24738404561) 500000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f554_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0=f554 := by decide +kernel

private theorem p554k8 : fixed f554 64 8=340433930679 :=
  step (rfl : fixed f554 64 0=0) (by decide +kernel : part f554 64 0 8=340433930679)

private theorem p554k16 : fixed f554 64 16=3102752133330 :=
  step p554k8 (by decide +kernel : part f554 64 8 8=2762318202651)

private theorem p554k24 : fixed f554 64 24=7286447681572 :=
  step p554k16 (by decide +kernel : part f554 64 16 8=4183695548242)

private theorem p554k32 : fixed f554 64 32=10443688072562 :=
  step p554k24 (by decide +kernel : part f554 64 24 8=3157240390990)

private theorem p554k40 : fixed f554 64 40=12720133415937 :=
  step p554k32 (by decide +kernel : part f554 64 32 8=2276445343375)

private theorem p554k48 : fixed f554 64 48=16012659233372 :=
  step p554k40 (by decide +kernel : part f554 64 40 8=3292525817435)

private theorem p554k55 : fixed f554 64 55=31263011006859 :=
  step p554k48 (by decide +kernel : part f554 64 48 7=15250351773487)

theorem n554 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(3/4),1⟩⟩,8,16⟩ : Slab).box) 0) 64 55=31263011006859 := f554_eq ▸ p554k55

private def f556 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (24738404561) 500000000), (Rat.mk' (42229) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f556_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0=f556 := by decide +kernel

private theorem p556k8 : fixed f556 128 8=390702076422 :=
  step (rfl : fixed f556 128 0=0) (by decide +kernel : part f556 128 0 8=390702076422)

private theorem p556k16 : fixed f556 128 16=5347744475537 :=
  step p556k8 (by decide +kernel : part f556 128 8 8=4957042399115)

private theorem p556k24 : fixed f556 128 24=21053291920162 :=
  step p556k16 (by decide +kernel : part f556 128 16 8=15705547444625)

private theorem p556k32 : fixed f556 128 32=47997973879535 :=
  step p556k24 (by decide +kernel : part f556 128 24 8=26944681959373)

private theorem p556k40 : fixed f556 128 40=80353414870547 :=
  step p556k32 (by decide +kernel : part f556 128 32 8=32355440991012)

private theorem p556k48 : fixed f556 128 48=111364045731984 :=
  step p556k40 (by decide +kernel : part f556 128 40 8=31010630861437)

private theorem p556k56 : fixed f556 128 56=137406109403078 :=
  step p556k48 (by decide +kernel : part f556 128 48 8=26042063671094)

private theorem p556k64 : fixed f556 128 64=158207353051213 :=
  step p556k56 (by decide +kernel : part f556 128 56 8=20801243648135)

private theorem p556k72 : fixed f556 128 72=175352633293964 :=
  step p556k64 (by decide +kernel : part f556 128 64 8=17145280242751)

private theorem p556k80 : fixed f556 128 80=191245676218483 :=
  step p556k72 (by decide +kernel : part f556 128 72 8=15893042924519)

private theorem p556k88 : fixed f556 128 88=209438451368960 :=
  step p556k80 (by decide +kernel : part f556 128 80 8=18192775150477)

private theorem p556k96 : fixed f556 128 96=237948545093560 :=
  step p556k88 (by decide +kernel : part f556 128 88 8=28510093724600)

private theorem p556k104 : fixed f556 128 104=306518729204448 :=
  step p556k96 (by decide +kernel : part f556 128 96 8=68570184110888)

private theorem p556k111 : fixed f556 128 111=484258206971494 :=
  step p556k104 (by decide +kernel : part f556 128 104 7=177739477767046)

theorem n556 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,349⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0) 128 111=484258206971494 := f556_eq ▸ p556k111

private def f557 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (28875261511) 500000000), (Rat.mk' (48158) 625), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f557_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0=f557 := by decide +kernel

private theorem p557k8 : fixed f557 64 8=329942801295 :=
  step (rfl : fixed f557 64 0=0) (by decide +kernel : part f557 64 0 8=329942801295)

private theorem p557k16 : fixed f557 64 16=2753106821218 :=
  step p557k8 (by decide +kernel : part f557 64 8 8=2423164019923)

private theorem p557k24 : fixed f557 64 24=5839348088512 :=
  step p557k16 (by decide +kernel : part f557 64 16 8=3086241267294)

private theorem p557k32 : fixed f557 64 32=7710778220198 :=
  step p557k24 (by decide +kernel : part f557 64 24 8=1871430131686)

private theorem p557k40 : fixed f557 64 40=8818405818740 :=
  step p557k32 (by decide +kernel : part f557 64 32 8=1107627598542)

private theorem p557k48 : fixed f557 64 48=10331003865585 :=
  step p557k40 (by decide +kernel : part f557 64 40 8=1512598046845)

private theorem p557k56 : fixed f557 64 56=22517393374235 :=
  step p557k48 (by decide +kernel : part f557 64 48 8=12186389508650)

theorem n557 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨349,398⟩,⟨(3/4),1⟩⟩,16,0⟩ : Slab).box) 0) 64 56=22517393374235 := f557_eq ▸ p557k56

private def f559 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f559_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f559 := by decide +kernel

private theorem p559k8 : fixed f559 64 8=331133246853 :=
  step (rfl : fixed f559 64 0=0) (by decide +kernel : part f559 64 0 8=331133246853)

private theorem p559k16 : fixed f559 64 16=2790265937441 :=
  step p559k8 (by decide +kernel : part f559 64 8 8=2459132690588)

private theorem p559k24 : fixed f559 64 24=5984985195779 :=
  step p559k16 (by decide +kernel : part f559 64 16 8=3194719258338)

private theorem p559k32 : fixed f559 64 32=7974572293116 :=
  step p559k24 (by decide +kernel : part f559 64 24 8=1989587097337)

private theorem p559k40 : fixed f559 64 40=9186238618910 :=
  step p559k32 (by decide +kernel : part f559 64 32 8=1211666325794)

private theorem p559k48 : fixed f559 64 48=10877163834167 :=
  step p559k40 (by decide +kernel : part f559 64 40 8=1690925215257)

private theorem p559k56 : fixed f559 64 56=25794269847216 :=
  step p559k48 (by decide +kernel : part f559 64 48 8=14917106013049)

theorem n559 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 56=25794269847216 := f559_eq ▸ p559k56

private def f561 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1780694201) 31250000), (Rat.mk' (199) 2), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f561_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f561 := by decide +kernel

private theorem p561k8 : fixed f561 64 8=331133246853 :=
  step (rfl : fixed f561 64 0=0) (by decide +kernel : part f561 64 0 8=331133246853)

private theorem p561k16 : fixed f561 64 16=2790265937441 :=
  step p561k8 (by decide +kernel : part f561 64 8 8=2459132690588)

private theorem p561k24 : fixed f561 64 24=5984985195779 :=
  step p561k16 (by decide +kernel : part f561 64 16 8=3194719258338)

private theorem p561k32 : fixed f561 64 32=7974572293116 :=
  step p561k24 (by decide +kernel : part f561 64 24 8=1989587097337)

private theorem p561k40 : fixed f561 64 40=9186238618910 :=
  step p561k32 (by decide +kernel : part f561 64 32 8=1211666325794)

private theorem p561k48 : fixed f561 64 48=10877163834167 :=
  step p561k40 (by decide +kernel : part f561 64 40 8=1690925215257)

private theorem p561k56 : fixed f561 64 56=25794269847216 :=
  step p561k48 (by decide +kernel : part f561 64 48 8=14917106013049)

theorem n561 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 56=25794269847216 := f561_eq ▸ p561k56

end Borcea.HighDrift.Light.Ninety299
