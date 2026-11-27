import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1758 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (189894866766623317) 2500000000000000), (Rat.mk' (39337984) 390625), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1758_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4439/5000)=f1758 := by decide +kernel

private theorem p1758k8 : fixed f1758 64 8=364326257630 :=
  step (rfl : fixed f1758 64 0=0) (by decide +kernel : part f1758 64 0 8=364326257630)

private theorem p1758k16 : fixed f1758 64 16=4034493291822 :=
  step p1758k8 (by decide +kernel : part f1758 64 8 8=3670167034192)

private theorem p1758k24 : fixed f1758 64 24=12055517904910 :=
  step p1758k16 (by decide +kernel : part f1758 64 16 8=8021024613088)

private theorem p1758k32 : fixed f1758 64 32=21063601795919 :=
  step p1758k24 (by decide +kernel : part f1758 64 24 8=9008083891009)

private theorem p1758k40 : fixed f1758 64 40=27737756514866 :=
  step p1758k32 (by decide +kernel : part f1758 64 32 8=6674154718947)

private theorem p1758k48 : fixed f1758 64 48=29592241309338 :=
  step p1758k40 (by decide +kernel : part f1758 64 40 8=1854484794472)

private theorem p1758k49 : fixed f1758 64 49=29900483281953 :=
  step p1758k48 (by decide +kernel : part f1758 64 48 1=308241972615)

theorem n1758 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ (4439/5000)) 64 49=29900483281953 := f1758_eq ▸ p1758k49

private def f1759 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (102251082105104863) 1250000000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (83589) 125000)⟩

private theorem f1759_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4439/5000)=f1759 := by decide +kernel

private theorem p1759k8 : fixed f1759 128 8=398266384911 :=
  step (rfl : fixed f1759 128 0=0) (by decide +kernel : part f1759 128 0 8=398266384911)

private theorem p1759k16 : fixed f1759 128 16=5800705238098 :=
  step p1759k8 (by decide +kernel : part f1759 128 8 8=5402438853187)

private theorem p1759k24 : fixed f1759 128 24=25162004576002 :=
  step p1759k16 (by decide +kernel : part f1759 128 16 8=19361299337904)

private theorem p1759k32 : fixed f1759 128 32=64663806047072 :=
  step p1759k24 (by decide +kernel : part f1759 128 24 8=39501801471070)

private theorem p1759k40 : fixed f1759 128 40=123113089309731 :=
  step p1759k32 (by decide +kernel : part f1759 128 32 8=58449283262659)

private theorem p1759k48 : fixed f1759 128 48=193189156176684 :=
  step p1759k40 (by decide +kernel : part f1759 128 40 8=70076066866953)

private theorem p1759k56 : fixed f1759 128 56=265836331576535 :=
  step p1759k48 (by decide +kernel : part f1759 128 48 8=72647175399851)

private theorem p1759k64 : fixed f1759 128 64=333728610115982 :=
  step p1759k56 (by decide +kernel : part f1759 128 56 8=67892278539447)

private theorem p1759k72 : fixed f1759 128 72=392212007464245 :=
  step p1759k64 (by decide +kernel : part f1759 128 64 8=58483397348263)

private theorem p1759k80 : fixed f1759 128 80=422699734963142 :=
  step p1759k72 (by decide +kernel : part f1759 128 72 8=30487727498897)

private theorem p1759k88 : fixed f1759 128 88=430982616565402 :=
  step p1759k80 (by decide +kernel : part f1759 128 80 8=8282881602260)

private theorem p1759k96 : fixed f1759 128 96=438442707620281 :=
  step p1759k88 (by decide +kernel : part f1759 128 88 8=7460091054879)

private theorem p1759k98 : fixed f1759 128 98=441008086735476 :=
  step p1759k96 (by decide +kernel : part f1759 128 96 2=2565379115195)

theorem n1759 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4439/5000)) 128 98=441008086735476 := f1759_eq ▸ p1759k98

private def f1762 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (16819256683101769091) 250000000000000000), (Rat.mk' (39337984) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1762_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (8711/10000)=f1762 := by decide +kernel

private theorem p1762k8 : fixed f1762 32 8=259352066394 :=
  step (rfl : fixed f1762 32 0=0) (by decide +kernel : part f1762 32 0 8=259352066394)

private theorem p1762k16 : fixed f1762 32 16=1168912762901 :=
  step p1762k8 (by decide +kernel : part f1762 32 8 8=909560696507)

private theorem p1762k24 : fixed f1762 32 24=1702415226374 :=
  step p1762k16 (by decide +kernel : part f1762 32 16 8=533502463473)

private theorem p1762k25 : fixed f1762 32 25=1824120254784 :=
  step p1762k24 (by decide +kernel : part f1762 32 24 1=121705028410)

theorem n1762 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (8711/10000)) 32 25=1824120254784 := f1762_eq ▸ p1762k25

private def f1764 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (16819256683101769091) 250000000000000000), (Rat.mk' (36528128) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (127020861) 156250000)⟩

private theorem f1764_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (8711/10000)=f1764 := by decide +kernel

private theorem p1764k8 : fixed f1764 128 8=397708294943 :=
  step (rfl : fixed f1764 128 0=0) (by decide +kernel : part f1764 128 0 8=397708294943)

private theorem p1764k16 : fixed f1764 128 16=5769447728060 :=
  step p1764k8 (by decide +kernel : part f1764 128 8 8=5371739433117)

private theorem p1764k24 : fixed f1764 128 24=24916548906361 :=
  step p1764k16 (by decide +kernel : part f1764 128 16 8=19147101178301)

private theorem p1764k32 : fixed f1764 128 32=63931041968652 :=
  step p1764k24 (by decide +kernel : part f1764 128 24 8=39014493062291)

private theorem p1764k40 : fixed f1764 128 40=122292890766213 :=
  step p1764k32 (by decide +kernel : part f1764 128 32 8=58361848797561)

private theorem p1764k48 : fixed f1764 128 48=194636342882799 :=
  step p1764k40 (by decide +kernel : part f1764 128 40 8=72343452116586)

private theorem p1764k56 : fixed f1764 128 56=274867613362443 :=
  step p1764k48 (by decide +kernel : part f1764 128 48 8=80231270479644)

private theorem p1764k64 : fixed f1764 128 64=358874494193016 :=
  step p1764k56 (by decide +kernel : part f1764 128 56 8=84006880830573)

private theorem p1764k72 : fixed f1764 128 72=444758697387393 :=
  step p1764k64 (by decide +kernel : part f1764 128 64 8=85884203194377)

private theorem p1764k80 : fixed f1764 128 80=506320884829819 :=
  step p1764k72 (by decide +kernel : part f1764 128 72 8=61562187442426)

private theorem p1764k88 : fixed f1764 128 88=528874422353316 :=
  step p1764k80 (by decide +kernel : part f1764 128 80 8=22553537523497)

private theorem p1764k96 : fixed f1764 128 96=551128298782155 :=
  step p1764k88 (by decide +kernel : part f1764 128 88 8=22253876428839)

private theorem p1764k98 : fixed f1764 128 98=558626636978305 :=
  step p1764k96 (by decide +kernel : part f1764 128 96 2=7498338196150)

theorem n1764 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (8711/10000)) 128 98=558626636978305 := f1764_eq ▸ p1764k98

private def f1765 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (731272029700076917) 10000000000000000), (Rat.mk' (39337984) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (127020861) 156250000)⟩

private theorem f1765_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (8711/10000)=f1765 := by decide +kernel

private theorem p1765k8 : fixed f1765 64 8=361174822918 :=
  step (rfl : fixed f1765 64 0=0) (by decide +kernel : part f1765 64 0 8=361174822918)

private theorem p1765k16 : fixed f1765 64 16=3935736115097 :=
  step p1765k8 (by decide +kernel : part f1765 64 8 8=3574561292179)

private theorem p1765k24 : fixed f1765 64 24=11710232340788 :=
  step p1765k16 (by decide +kernel : part f1765 64 16 8=7774496225691)

private theorem p1765k32 : fixed f1765 64 32=21172126873197 :=
  step p1765k24 (by decide +kernel : part f1765 64 24 8=9461894532409)

private theorem p1765k40 : fixed f1765 64 40=29267070568054 :=
  step p1765k32 (by decide +kernel : part f1765 64 32 8=8094943694857)

private theorem p1765k48 : fixed f1765 64 48=31524852439919 :=
  step p1765k40 (by decide +kernel : part f1765 64 40 8=2257781871865)

private theorem p1765k49 : fixed f1765 64 49=31912722185409 :=
  step p1765k48 (by decide +kernel : part f1765 64 48 1=387869745490)

theorem n1765 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (8711/10000)) 64 49=31912722185409 := f1765_eq ▸ p1765k49

private def f1766 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (393761862146195263) 5000000000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (127020861) 156250000)⟩

private theorem f1766_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8711/10000)=f1766 := by decide +kernel

private theorem p1766k8 : fixed f1766 64 8=357545223983 :=
  step (rfl : fixed f1766 64 0=0) (by decide +kernel : part f1766 64 0 8=357545223983)

private theorem p1766k16 : fixed f1766 64 16=3783080586455 :=
  step p1766k8 (by decide +kernel : part f1766 64 8 8=3425535362472)

private theorem p1766k24 : fixed f1766 64 24=10836724056778 :=
  step p1766k16 (by decide +kernel : part f1766 64 16 8=7053643470323)

private theorem p1766k32 : fixed f1766 64 32=18876720427982 :=
  step p1766k24 (by decide +kernel : part f1766 64 24 8=8039996371204)

private theorem p1766k40 : fixed f1766 64 40=25294904220228 :=
  step p1766k32 (by decide +kernel : part f1766 64 32 8=6418183792246)

private theorem p1766k48 : fixed f1766 64 48=26822231433929 :=
  step p1766k40 (by decide +kernel : part f1766 64 40 8=1527327213701)

private theorem p1766k49 : fixed f1766 64 49=27082958707809 :=
  step p1766k48 (by decide +kernel : part f1766 64 48 1=260727273880)

theorem n1766 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8711/10000)) 64 49=27082958707809 := f1766_eq ▸ p1766k49

private def f1768 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (2384892443193) 40000000000), (Rat.mk' (44957696) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1768_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)=f1768 := by decide +kernel

private theorem p1768k8 : fixed f1768 32 8=250135501096 :=
  step (rfl : fixed f1768 32 0=0) (by decide +kernel : part f1768 32 0 8=250135501096)

private theorem p1768k16 : fixed f1768 32 16=1032978152036 :=
  step p1768k8 (by decide +kernel : part f1768 32 8 8=782842650940)

private theorem p1768k24 : fixed f1768 32 24=1345161224750 :=
  step p1768k16 (by decide +kernel : part f1768 32 16 8=312183072714)

private theorem p1768k25 : fixed f1768 32 25=1390469011001 :=
  step p1768k24 (by decide +kernel : part f1768 32 24 1=45307786251)

theorem n1768 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)) 32 25=1390469011001 := f1768_eq ▸ p1768k25

private def f1773 : Frame := ⟨(Rat.mk' (53009) 100000), (Rat.mk' (61156942464134979371) 1000000000000000000), (Rat.mk' (137687749969) 1600000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4654074753) 5000000000)⟩

private theorem f1773_eq : frame ⟨⟨(51563/100000),(53009/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8771/10000)=f1773 := by decide +kernel

private theorem p1773k8 : fixed f1773 64 8=360325318755 :=
  step (rfl : fixed f1773 64 0=0) (by decide +kernel : part f1773 64 0 8=360325318755)

private theorem p1773k16 : fixed f1773 64 16=3916000332478 :=
  step p1773k8 (by decide +kernel : part f1773 64 8 8=3555675013723)

private theorem p1773k24 : fixed f1773 64 24=11766308347348 :=
  step p1773k16 (by decide +kernel : part f1773 64 16 8=7850308014870)

private theorem p1773k32 : fixed f1773 64 32=22055738208954 :=
  step p1773k24 (by decide +kernel : part f1773 64 24 8=10289429861606)

private theorem p1773k40 : fixed f1773 64 40=33304649007912 :=
  step p1773k32 (by decide +kernel : part f1773 64 32 8=11248910798958)

private theorem p1773k48 : fixed f1773 64 48=37846316013431 :=
  step p1773k40 (by decide +kernel : part f1773 64 40 8=4541667005519)

theorem n1773 : fixed (frame ⟨⟨(51563/100000),(53009/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8771/10000)) 64 48=37846316013431 := f1773_eq ▸ p1773k48

private def f1774 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (63607561800154190819) 1000000000000000000), (Rat.mk' (36324166921) 400000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (2349013659) 2500000000)⟩

private theorem f1774_eq : frame ⟨⟨(53009/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8701/10000)=f1774 := by decide +kernel

private theorem p1774k8 : fixed f1774 64 8=358489557548 :=
  step (rfl : fixed f1774 64 0=0) (by decide +kernel : part f1774 64 0 8=358489557548)

private theorem p1774k16 : fixed f1774 64 16=3841408215927 :=
  step p1774k8 (by decide +kernel : part f1774 64 8 8=3482918658379)

private theorem p1774k24 : fixed f1774 64 24=11360553599117 :=
  step p1774k16 (by decide +kernel : part f1774 64 16 8=7519145383190)

private theorem p1774k32 : fixed f1774 64 32=21051160037387 :=
  step p1774k24 (by decide +kernel : part f1774 64 24 8=9690606438270)

private theorem p1774k40 : fixed f1774 64 40=31489617167952 :=
  step p1774k32 (by decide +kernel : part f1774 64 32 8=10438457130565)

private theorem p1774k48 : fixed f1774 64 48=35485001103787 :=
  step p1774k40 (by decide +kernel : part f1774 64 40 8=3995383935835)

theorem n1774 : fixed (frame ⟨⟨(53009/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8701/10000)) 64 48=35485001103787 := f1774_eq ▸ p1774k48

private def f1775 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (2384892443193) 40000000000), (Rat.mk' (36324166921) 400000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1775_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)=f1775 := by decide +kernel

private theorem p1775k8 : fixed f1775 64 8=353339436801 :=
  step (rfl : fixed f1775 64 0=0) (by decide +kernel : part f1775 64 0 8=353339436801)

private theorem p1775k16 : fixed f1775 64 16=3627784230023 :=
  step p1775k8 (by decide +kernel : part f1775 64 8 8=3274444793222)

private theorem p1775k24 : fixed f1775 64 24=10227658599022 :=
  step p1775k16 (by decide +kernel : part f1775 64 16 8=6599874368999)

private theorem p1775k32 : fixed f1775 64 32=18611550234028 :=
  step p1775k24 (by decide +kernel : part f1775 64 24 8=8383891635006)

private theorem p1775k40 : fixed f1775 64 40=29948564462590 :=
  step p1775k32 (by decide +kernel : part f1775 64 32 8=11337014228562)

private theorem p1775k48 : fixed f1775 64 48=35247037719216 :=
  step p1775k40 (by decide +kernel : part f1775 64 40 8=5298473256626)

theorem n1775 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (857/1000)) 64 48=35247037719216 := f1775_eq ▸ p1775k48

private def f1777 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (664954647513) 10000000000), (Rat.mk' (39337984) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (149560389) 156250000)⟩

private theorem f1777_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (107/125)=f1777 := by decide +kernel

private theorem p1777k8 : fixed f1777 128 8=395239739687 :=
  step (rfl : fixed f1777 128 0=0) (by decide +kernel : part f1777 128 0 8=395239739687)

private theorem p1777k16 : fixed f1777 128 16=5620898772378 :=
  step p1777k8 (by decide +kernel : part f1777 128 8 8=5225659032691)

private theorem p1777k24 : fixed f1777 128 24=23559505902059 :=
  step p1777k16 (by decide +kernel : part f1777 128 16 8=17938607129681)

private theorem p1777k32 : fixed f1777 128 32=58376802151461 :=
  step p1777k24 (by decide +kernel : part f1777 128 24 8=34817296249402)

private theorem p1777k40 : fixed f1777 128 40=107913068617236 :=
  step p1777k32 (by decide +kernel : part f1777 128 32 8=49536266465775)

private theorem p1777k48 : fixed f1777 128 48=166946503269483 :=
  step p1777k40 (by decide +kernel : part f1777 128 40 8=59033434652247)

private theorem p1777k56 : fixed f1777 128 56=231473020369780 :=
  step p1777k48 (by decide +kernel : part f1777 128 48 8=64526517100297)

private theorem p1777k64 : fixed f1777 128 64=300714774418532 :=
  step p1777k56 (by decide +kernel : part f1777 128 56 8=69241754048752)

private theorem p1777k72 : fixed f1777 128 72=377069256085387 :=
  step p1777k64 (by decide +kernel : part f1777 128 64 8=76354481666855)

private theorem p1777k80 : fixed f1777 128 80=440109541140765 :=
  step p1777k72 (by decide +kernel : part f1777 128 72 8=63040285055378)

private theorem p1777k88 : fixed f1777 128 88=463916574275171 :=
  step p1777k80 (by decide +kernel : part f1777 128 80 8=23807033134406)

private theorem p1777k96 : fixed f1777 128 96=487519378655862 :=
  step p1777k88 (by decide +kernel : part f1777 128 88 8=23602804380691)

private theorem p1777k98 : fixed f1777 128 98=495463547659232 :=
  step p1777k96 (by decide +kernel : part f1777 128 96 2=7944169003370)

theorem n1777 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (107/125)) 128 98=495463547659232 := f1777_eq ▸ p1777k98

private def f1778 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (664954647513) 10000000000), (Rat.mk' (39337984) 390625), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1778_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1778 := by decide +kernel

private theorem p1778k8 : fixed f1778 64 8=347305497816 :=
  step (rfl : fixed f1778 64 0=0) (by decide +kernel : part f1778 64 0 8=347305497816)

private theorem p1778k16 : fixed f1778 64 16=3394869203185 :=
  step p1778k8 (by decide +kernel : part f1778 64 8 8=3047563705369)

private theorem p1778k24 : fixed f1778 64 24=9016717354767 :=
  step p1778k16 (by decide +kernel : part f1778 64 16 8=5621848151582)

private theorem p1778k32 : fixed f1778 64 32=15533602738939 :=
  step p1778k24 (by decide +kernel : part f1778 64 24 8=6516885384172)

private theorem p1778k40 : fixed f1778 64 40=24068653651680 :=
  step p1778k32 (by decide +kernel : part f1778 64 32 8=8535050912741)

private theorem p1778k48 : fixed f1778 64 48=27651010943559 :=
  step p1778k40 (by decide +kernel : part f1778 64 40 8=3582357291879)

private theorem p1778k49 : fixed f1778 64 49=28270645770829 :=
  step p1778k48 (by decide +kernel : part f1778 64 48 1=619634827270)

theorem n1778 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 49=28270645770829 := f1778_eq ▸ p1778k49

private def f1780 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (55833602349) 800000000), (Rat.mk' (5189166703) 50000000), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1780_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (857/1000)=f1780 := by decide +kernel

private theorem p1780k8 : fixed f1780 128 8=394483104361 :=
  step (rfl : fixed f1780 128 0=0) (by decide +kernel : part f1780 128 0 8=394483104361)

private theorem p1780k16 : fixed f1780 128 16=5577399201463 :=
  step p1780k8 (by decide +kernel : part f1780 128 8 8=5182916097102)

private theorem p1780k24 : fixed f1780 128 24=23190361512198 :=
  step p1780k16 (by decide +kernel : part f1780 128 16 8=17612962310735)

private theorem p1780k32 : fixed f1780 128 32=57002519046030 :=
  step p1780k24 (by decide +kernel : part f1780 128 24 8=33812157533832)

private theorem p1780k40 : fixed f1780 128 40=104783935503914 :=
  step p1780k32 (by decide +kernel : part f1780 128 32 8=47781416457884)

private theorem p1780k48 : fixed f1780 128 48=161944808457614 :=
  step p1780k40 (by decide +kernel : part f1780 128 40 8=57160872953700)

private theorem p1780k56 : fixed f1780 128 56=225798049616033 :=
  step p1780k48 (by decide +kernel : part f1780 128 48 8=63853241158419)

private theorem p1780k64 : fixed f1780 128 64=297617173927354 :=
  step p1780k56 (by decide +kernel : part f1780 128 56 8=71819124311321)

private theorem p1780k72 : fixed f1780 128 72=382090241423398 :=
  step p1780k64 (by decide +kernel : part f1780 128 64 8=84473067496044)

private theorem p1780k80 : fixed f1780 128 80=434480078497780 :=
  step p1780k72 (by decide +kernel : part f1780 128 72 8=52389837074382)

private theorem p1780k88 : fixed f1780 128 88=452025505855549 :=
  step p1780k80 (by decide +kernel : part f1780 128 80 8=17545427357769)

private theorem p1780k96 : fixed f1780 128 96=468360959965498 :=
  step p1780k88 (by decide +kernel : part f1780 128 88 8=16335454109949)

theorem n1780 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (857/1000)) 128 96=468360959965498 := f1780_eq ▸ p1780k96

private def f1781 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (15567500109) 200000000), (Rat.mk' (44957696) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1781_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1781 := by decide +kernel

private theorem p1781k8 : fixed f1781 64 8=347879808839 :=
  step (rfl : fixed f1781 64 0=0) (by decide +kernel : part f1781 64 0 8=347879808839)

private theorem p1781k16 : fixed f1781 64 16=3441321572330 :=
  step p1781k8 (by decide +kernel : part f1781 64 8 8=3093441763491)

private theorem p1781k24 : fixed f1781 64 24=9476466028815 :=
  step p1781k16 (by decide +kernel : part f1781 64 16 8=6035144456485)

private theorem p1781k32 : fixed f1781 64 32=17221809706866 :=
  step p1781k24 (by decide +kernel : part f1781 64 24 8=7745343678051)

private theorem p1781k40 : fixed f1781 64 40=24628455105484 :=
  step p1781k32 (by decide +kernel : part f1781 64 32 8=7406645398618)

private theorem p1781k48 : fixed f1781 64 48=26255956115854 :=
  step p1781k40 (by decide +kernel : part f1781 64 40 8=1627501010370)

private theorem p1781k49 : fixed f1781 64 49=26534078504009 :=
  step p1781k48 (by decide +kernel : part f1781 64 48 1=278122388155)

theorem n1781 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 49=26534078504009 := f1781_eq ▸ p1781k49

private def f1798 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (293561628482304) 3814697265625), (Rat.mk' (82540065699) 800000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (759429043) 1250000000)⟩

private theorem f1798_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8847/10000)=f1798 := by decide +kernel

private theorem p1798k8 : fixed f1798 128 8=398988125413 :=
  step (rfl : fixed f1798 128 0=0) (by decide +kernel : part f1798 128 0 8=398988125413)

private theorem p1798k16 : fixed f1798 128 16=5843691861759 :=
  step p1798k8 (by decide +kernel : part f1798 128 8 8=5444703736346)

private theorem p1798k24 : fixed f1798 128 24=25571152566931 :=
  step p1798k16 (by decide +kernel : part f1798 128 16 8=19727460705172)

private theorem p1798k32 : fixed f1798 128 32=66421709292743 :=
  step p1798k24 (by decide +kernel : part f1798 128 24 8=40850556725812)

private theorem p1798k40 : fixed f1798 128 40=127813114795283 :=
  step p1798k32 (by decide +kernel : part f1798 128 32 8=61391405502540)

private theorem p1798k48 : fixed f1798 128 48=202424832391894 :=
  step p1798k40 (by decide +kernel : part f1798 128 40 8=74611717596611)

private theorem p1798k56 : fixed f1798 128 56=280432753699754 :=
  step p1798k48 (by decide +kernel : part f1798 128 48 8=78007921307860)

private theorem p1798k64 : fixed f1798 128 64=353366119766155 :=
  step p1798k56 (by decide +kernel : part f1798 128 56 8=72933366066401)

private theorem p1798k72 : fixed f1798 128 72=415593494426281 :=
  step p1798k64 (by decide +kernel : part f1798 128 64 8=62227374660126)

private theorem p1798k80 : fixed f1798 128 80=455013168716595 :=
  step p1798k72 (by decide +kernel : part f1798 128 72 8=39419674290314)

private theorem p1798k88 : fixed f1798 128 88=467558573639568 :=
  step p1798k80 (by decide +kernel : part f1798 128 80 8=12545404922973)

private theorem p1798k96 : fixed f1798 128 96=479699500900322 :=
  step p1798k88 (by decide +kernel : part f1798 128 88 8=12140927260754)

private theorem p1798k100 : fixed f1798 128 100=485316129943648 :=
  step p1798k96 (by decide +kernel : part f1798 128 96 4=5616629043326)

theorem n1798 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ (8847/10000)) 128 100=485316129943648 := f1798_eq ▸ p1798k100

private def f1799 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (12763549064448) 152587890625), (Rat.mk' (44444650761) 400000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (0) 1), (Rat.mk' (759429043) 1250000000)⟩

private theorem f1799_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8847/10000)=f1799 := by decide +kernel

private theorem p1799k8 : fixed f1799 64 8=365740861811 :=
  step (rfl : fixed f1799 64 0=0) (by decide +kernel : part f1799 64 0 8=365740861811)

private theorem p1799k16 : fixed f1799 64 16=4080283902281 :=
  step p1799k8 (by decide +kernel : part f1799 64 8 8=3714543040470)

private theorem p1799k24 : fixed f1799 64 24=12173178274400 :=
  step p1799k16 (by decide +kernel : part f1799 64 16 8=8092894372119)

private theorem p1799k32 : fixed f1799 64 32=20820061842320 :=
  step p1799k24 (by decide +kernel : part f1799 64 24 8=8646883567920)

private theorem p1799k40 : fixed f1799 64 40=26310061616292 :=
  step p1799k32 (by decide +kernel : part f1799 64 32 8=5489999773972)

private theorem p1799k48 : fixed f1799 64 48=27525047041357 :=
  step p1799k40 (by decide +kernel : part f1799 64 40 8=1214985425065)

private theorem p1799k50 : fixed f1799 64 50=27795475325989 :=
  step p1799k48 (by decide +kernel : part f1799 64 48 2=270428284632)

theorem n1799 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ (8847/10000)) 64 50=27795475325989 := f1799_eq ▸ p1799k50

private def f1800 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (287225240230656) 3814697265625), (Rat.mk' (44444650761) 400000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1361989) 2000000)⟩

private theorem f1800_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8751/10000)=f1800 := by decide +kernel

private theorem p1800k8 : fixed f1800 128 8=397740109596 :=
  step (rfl : fixed f1800 128 0=0) (by decide +kernel : part f1800 128 0 8=397740109596)

private theorem p1800k16 : fixed f1800 128 16=5767815923217 :=
  step p1800k8 (by decide +kernel : part f1800 128 8 8=5370075813621)

private theorem p1800k24 : fixed f1800 128 24=24866928109503 :=
  step p1800k16 (by decide +kernel : part f1800 128 16 8=19099112186286)

private theorem p1800k32 : fixed f1800 128 32=63504162813666 :=
  step p1800k24 (by decide +kernel : part f1800 128 24 8=38637234704163)

private theorem p1800k40 : fixed f1800 128 40=120269054610487 :=
  step p1800k32 (by decide +kernel : part f1800 128 32 8=56764891796821)

private theorem p1800k48 : fixed f1800 128 48=188228653254606 :=
  step p1800k40 (by decide +kernel : part f1800 128 40 8=67959598644119)

private theorem p1800k56 : fixed f1800 128 56=259310570110810 :=
  step p1800k48 (by decide +kernel : part f1800 128 48 8=71081916856204)

private theorem p1800k64 : fixed f1800 128 64=327354485594024 :=
  step p1800k56 (by decide +kernel : part f1800 128 56 8=68043915483214)

private theorem p1800k72 : fixed f1800 128 72=388585126265100 :=
  step p1800k64 (by decide +kernel : part f1800 128 64 8=61230640671076)

private theorem p1800k80 : fixed f1800 128 80=430775881150960 :=
  step p1800k72 (by decide +kernel : part f1800 128 72 8=42190754885860)

private theorem p1800k88 : fixed f1800 128 88=444825805721024 :=
  step p1800k80 (by decide +kernel : part f1800 128 80 8=14049924570064)

private theorem p1800k96 : fixed f1800 128 96=458606419975793 :=
  step p1800k88 (by decide +kernel : part f1800 128 88 8=13780614254769)

private theorem p1800k100 : fixed f1800 128 100=467435593100773 :=
  step p1800k96 (by decide +kernel : part f1800 128 96 4=8829173124980)

theorem n1800 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (8751/10000)) 128 100=467435593100773 := f1800_eq ▸ p1800k100

private def f1802 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (720125952) 9765625), (Rat.mk' (44444650761) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1802_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (4287/5000)=f1802 := by decide +kernel

private theorem p1802k8 : fixed f1802 32 8=248378841246 :=
  step (rfl : fixed f1802 32 0=0) (by decide +kernel : part f1802 32 0 8=248378841246)

private theorem p1802k16 : fixed f1802 32 16=1020650491975 :=
  step p1802k8 (by decide +kernel : part f1802 32 8 8=772271650729)

private theorem p1802k24 : fixed f1802 32 24=1420141145180 :=
  step p1802k16 (by decide +kernel : part f1802 32 16 8=399490653205)

private theorem p1802k25 : fixed f1802 32 25=1510249674698 :=
  step p1802k24 (by decide +kernel : part f1802 32 24 1=90108529518)

theorem n1802 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (4287/5000)) 32 25=1510249674698 := f1802_eq ▸ p1802k25

private def f1804 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (720125952) 9765625), (Rat.mk' (82540065699) 800000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (2069662461) 2500000000)⟩

private theorem f1804_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (4287/5000)=f1804 := by decide +kernel

private theorem p1804k8 : fixed f1804 128 8=396560194800 :=
  step (rfl : fixed f1804 128 0=0) (by decide +kernel : part f1804 128 0 8=396560194800)

private theorem p1804k16 : fixed f1804 128 16=5698939372032 :=
  step p1804k8 (by decide +kernel : part f1804 128 8 8=5302379177232)

private theorem p1804k24 : fixed f1804 128 24=24253835847061 :=
  step p1804k16 (by decide +kernel : part f1804 128 16 8=18554896475029)

private theorem p1804k32 : fixed f1804 128 32=61114302893406 :=
  step p1804k24 (by decide +kernel : part f1804 128 24 8=36860467046345)

private theorem p1804k40 : fixed f1804 128 40=114650098327925 :=
  step p1804k32 (by decide +kernel : part f1804 128 32 8=53535795434519)

private theorem p1804k48 : fixed f1804 128 48=179047958599672 :=
  step p1804k40 (by decide +kernel : part f1804 128 40 8=64397860271747)

private theorem p1804k56 : fixed f1804 128 56=248587487655540 :=
  step p1804k48 (by decide +kernel : part f1804 128 48 8=69539529055868)

private theorem p1804k64 : fixed f1804 128 64=319951778137724 :=
  step p1804k56 (by decide +kernel : part f1804 128 56 8=71364290482184)

private theorem p1804k72 : fixed f1804 128 72=392033677348323 :=
  step p1804k64 (by decide +kernel : part f1804 128 64 8=72081899210599)

private theorem p1804k80 : fixed f1804 128 80=439086219766251 :=
  step p1804k72 (by decide +kernel : part f1804 128 72 8=47052542417928)

private theorem p1804k88 : fixed f1804 128 88=454707164422802 :=
  step p1804k80 (by decide +kernel : part f1804 128 80 8=15620944656551)

private theorem p1804k96 : fixed f1804 128 96=470164236829086 :=
  step p1804k88 (by decide +kernel : part f1804 128 88 8=15457072406284)

private theorem p1804k100 : fixed f1804 128 100=481712543190065 :=
  step p1804k96 (by decide +kernel : part f1804 128 96 4=11548306360979)

theorem n1804 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (4287/5000)) 128 100=481712543190065 := f1804_eq ▸ p1804k100

private def f1805 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (31309824) 390625), (Rat.mk' (44444650761) 400000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (1) 2), (Rat.mk' (2069662461) 2500000000)⟩

private theorem f1805_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (4287/5000)=f1805 := by decide +kernel

private theorem p1805k8 : fixed f1805 64 8=356817837871 :=
  step (rfl : fixed f1805 64 0=0) (by decide +kernel : part f1805 64 0 8=356817837871)

private theorem p1805k16 : fixed f1805 64 16=3757931957245 :=
  step p1805k8 (by decide +kernel : part f1805 64 8 8=3401114119374)

private theorem p1805k24 : fixed f1805 64 24=10746219251752 :=
  step p1805k16 (by decide +kernel : part f1805 64 16 8=6988287294507)

private theorem p1805k32 : fixed f1805 64 32=18822150515809 :=
  step p1805k24 (by decide +kernel : part f1805 64 24 8=8075931264057)

private theorem p1805k40 : fixed f1805 64 40=25311942907388 :=
  step p1805k32 (by decide +kernel : part f1805 64 32 8=6489792391579)

private theorem p1805k48 : fixed f1805 64 48=26854818883480 :=
  step p1805k40 (by decide +kernel : part f1805 64 40 8=1542875976092)

private theorem p1805k50 : fixed f1805 64 50=27445761384248 :=
  step p1805k48 (by decide +kernel : part f1805 64 48 2=590942500768)

theorem n1805 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (4287/5000)) 64 50=27445761384248 := f1805_eq ▸ p1805k50

end Borcea.HighDrift.Light.Remaining299
