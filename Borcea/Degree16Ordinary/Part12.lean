import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree16Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def p1820 : TraceProfile := ⟨⟨11, 7, (48681/65536), (5241/32768), (115/1024), (8877124471/10000000000), ⟨(45/16), (183/64)⟩⟩, 0, 16, 14⟩
private def pos1820 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (27639/32768), false⟩) (.terminal ⟨(487959/131072), (1378337/1048576), (1026813/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1232273/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (178465/131072), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (803377/524288), false⟩))
private def neg1820 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (1237439/1048576), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (313981/262144), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (325817/262144), true⟩)) (.terminal ⟨(2465169/1048576), (28011/32768), (1325711/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (661/512), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (714935/524288), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (383525/262144), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (832765/524288), true⟩))
private theorem checked1820 : OrdinaryEvidence p1820 ⟨(3/8), 45⟩ :=
  .rays pos1820 neg1820 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1821 : TraceProfile := ⟨⟨11, 7, (48681/65536), (10393/65536), (903/8192), (9005541076/10000000000), ⟨(91/32), (185/64)⟩⟩, 0, 16, 14⟩
private def pos1821 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (217709/262144), false⟩) (.split (.terminal ⟨(3942701/1048576), (1388769/1048576), (64239/65536), false⟩) (.terminal ⟨(4780527/1048576), (795407/524288), (1128129/1048576), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1230489/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (178373/131072), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (200799/131072), false⟩))
private def neg1821 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (309791/262144), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (1257503/1048576), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (652267/524288), true⟩)) (.terminal ⟨(2514763/1048576), (458619/524288), (1328573/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1354737/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1430597/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1534577/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (832911/524288), true⟩))
private theorem checked1821 : OrdinaryEvidence p1821 ⟨(3/8), 45⟩ :=
  .rays pos1821 neg1821 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1822 : TraceProfile := ⟨⟨11, 7, (34077/65536), (7091/32768), (115/1024), (9111642179/10000000000), ⟨(45/16), (183/64)⟩⟩, 0, 16, 14⟩
private def pos1822 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (27639/32768), false⟩) (.terminal ⟨(889695/262144), (20021/16384), (958827/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1232273/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (178465/131072), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (803377/524288), false⟩))
private def neg1822 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (636451/524288), true⟩) (.terminal ⟨(403703/131072), (589789/524288), (1350961/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (661/512), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (714935/524288), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (383525/262144), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (832765/524288), true⟩))
private theorem checked1822 : OrdinaryEvidence p1822 ⟨(3/8), 45⟩ :=
  .rays pos1822 neg1822 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1823 : TraceProfile := ⟨⟨11, 7, (34077/65536), (14061/65536), (903/8192), (9234873309/10000000000), ⟨(91/32), (185/64)⟩⟩, 0, 16, 14⟩
private def pos1823 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (217709/262144), false⟩) (.terminal ⟨(224647/65536), (1291773/1048576), (959511/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1230489/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (178373/131072), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (200799/131072), false⟩))
private def neg1823 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (159295/131072), true⟩) (.terminal ⟨(3281747/1048576), (598183/524288), (1353597/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1354737/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1430597/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1534577/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (832911/524288), true⟩))
private theorem checked1823 : OrdinaryEvidence p1823 ⟨(3/8), 45⟩ :=
  .rays pos1823 neg1823 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1824 : TraceProfile := ⟨⟨11, 7, (48681/65536), (10261/65536), (7027/65536), (9195493261/10000000000), ⟨(185/64), (47/16)⟩⟩, 0, 16, 14⟩
private def pos1824 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (423833/524288), false⟩) (.split (.split (.terminal ⟨(4001497/1048576), (1404291/1048576), (1029371/1048576), false⟩) (.terminal ⟨(4049143/1048576), (708351/524288), (259203/262144), false⟩)) (.terminal ⟨(4780527/1048576), (795407/524288), (1123545/1048576), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (613891/524288), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (356469/262144), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1605849/1048576), false⟩))
private def neg1824 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (620863/524288), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (629925/524288), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (1306419/1048576), true⟩)) (.terminal ⟨(2588369/1048576), (29609/32768), (333193/262144), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1356241/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1431683/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1535291/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (833129/524288), true⟩))
private theorem checked1824 : OrdinaryEvidence p1824 ⟨(3/8), 45⟩ :=
  .rays pos1824 neg1824 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1825 : TraceProfile := ⟨⟨11, 7, (48681/65536), (10175/65536), (6899/65536), (9320337911/10000000000), ⟨(187/64), (95/32)⟩⟩, 0, 16, 14⟩
private def pos1825 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (829803/1048576), false⟩) (.split (.terminal ⟨(4040911/1048576), (176821/131072), (257607/262144), false⟩) (.terminal ⟨(4780527/1048576), (795407/524288), (560213/524288), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1225957/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1425135/1048576), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (802743/524288), false⟩))
private def neg1825 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (1243417/1048576), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (1261401/1048576), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (1307667/1048576), true⟩)) (.terminal ⟨(1319219/524288), (483789/524288), (1335561/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1357239/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1432405/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (767883/524288), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1666549/1048576), true⟩))
private theorem checked1825 : OrdinaryEvidence p1825 ⟨(3/8), 45⟩ :=
  .rays pos1825 neg1825 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1826 : TraceProfile := ⟨⟨11, 7, (34077/65536), (121/512), (8941/65536), (7794504390/10000000000), ⟨(5/2), (163/64)⟩⟩, 0, 16, 14⟩
private def pos1826 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1854993/1048576), (299079/524288), (1011605/1048576), true⟩) (.terminal ⟨(200451/65536), (1172277/1048576), (952881/1048576), false⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (122367/131072), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (156165/131072), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (358739/262144), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (805173/524288), false⟩))
private def neg1826 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(741/1024), (-21199/65536), (619713/524288), true⟩) (.terminal ⟨(1855241/1048576), (598299/1048576), (1290181/1048576), true⟩)) (.terminal ⟨(2727279/1048576), (15661/16384), (1323405/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1343383/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (355619/262144), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (764641/524288), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (207825/131072), true⟩))
private theorem checked1826 : OrdinaryEvidence p1826 ⟨(3/8), 45⟩ :=
  .rays pos1826 neg1826 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1827 : TraceProfile := ⟨⟨11, 7, (34077/65536), (15349/65536), (8763/65536), (7933696926/10000000000), ⟨(81/32), (165/64)⟩⟩, 0, 16, 14⟩
private def pos1827 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3241839/1048576), (73971/65536), (476675/524288), false⟩) (.terminal ⟨(3318749/1048576), (604061/524288), (242927/262144), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1247677/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (717121/524288), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1609989/1048576), false⟩))
private def neg1827 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (1259309/1048576), true⟩) (.terminal ⟨(693945/262144), (255197/262144), (1326259/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (168055/131072), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1423225/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (191221/131072), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1662895/1048576), true⟩))
private theorem checked1827 : OrdinaryEvidence p1827 ⟨(3/8), 45⟩ :=
  .rays pos1827 neg1827 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1828 : TraceProfile := ⟨⟨11, 7, (34077/65536), (1893/8192), (1063/8192), (8139233064/10000000000), ⟨(165/64), (21/8)⟩⟩, 0, 16, 14⟩
private def pos1828 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1854993/1048576), (299079/524288), (1025531/1048576), true⟩) (.terminal ⟨(3294591/1048576), (600231/524288), (954259/1048576), false⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (960221/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (311297/262144), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1433167/1048576), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1609453/1048576), false⟩))
private def neg1828 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (315409/262144), true⟩) (.terminal ⟨(2850021/1048576), (1048465/1048576), (1330523/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (673007/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (712173/524288), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1530495/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (207917/131072), true⟩))
private theorem checked1828 : OrdinaryEvidence p1828 ⟨(3/8), 45⟩ :=
  .rays pos1828 neg1828 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1829 : TraceProfile := ⟨⟨11, 7, (48681/65536), (5547/32768), (4169/32768), (8039201036/10000000000), ⟨(167/64), (85/32)⟩⟩, 0, 16, 14⟩
private def pos1829 : OrdinaryRays.Certificate := (.terminal ⟨(913511/262144), (327261/262144), (255193/262144), false⟩)
private def neg1829 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (1225853/1048576), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (1245355/1048576), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (323713/262144), true⟩)) (.terminal ⟨(2137959/1048576), (373513/524288), (1305953/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (673529/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (712545/524288), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1530979/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1663629/1048576), true⟩))
private theorem checked1829 : OrdinaryEvidence p1829 ⟨(3/8), 45⟩ :=
  .rays pos1829 neg1829 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1830 : TraceProfile := ⟨⟨11, 7, (34077/65536), (7505/32768), (4169/32768), (8274034761/10000000000), ⟨(167/64), (85/32)⟩⟩, 0, 16, 14⟩
private def pos1830 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (951573/1048576), false⟩) (.split (.split (.terminal ⟨(3329623/1048576), (1211553/1048576), (954827/1048576), false⟩) (.terminal ⟨(4049143/1048576), (708351/524288), (1076925/1048576), false⟩)) (.terminal ⟨(4780527/1048576), (795407/524288), (1149513/1048576), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (155439/131072), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (11191/8192), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1609095/1048576), false⟩))
private def neg1830 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (1263173/1048576), true⟩) (.terminal ⟨(2899553/1048576), (266633/262144), (666661/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (673529/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (712545/524288), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1530979/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1663629/1048576), true⟩))
private theorem checked1830 : OrdinaryEvidence p1830 ⟨(3/8), 45⟩ :=
  .rays pos1830 neg1830 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1831 : TraceProfile := ⟨⟨11, 7, (48681/65536), (2737/16384), (8097/65536), (8211273559/10000000000), ⟨(85/32), (173/64)⟩⟩, 0, 16, 14⟩
private def pos1831 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (938473/1048576), false⟩) (.split (.split (.terminal ⟨(3708957/1048576), (1324685/1048576), (127717/131072), false⟩) (.terminal ⟨(4049143/1048576), (708351/524288), (133855/131072), false⟩)) (.terminal ⟨(4780527/1048576), (795407/524288), (71589/65536), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (310243/262144), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1431365/1048576), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (402139/262144), false⟩))
private def neg1831 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (614293/524288), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (623921/524288), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (162103/131072), true⟩)) (.terminal ⟨(2214935/1048576), (784115/1048576), (163841/131072), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1348615/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1426201/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (765851/524288), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1664069/1048576), true⟩))
private theorem checked1831 : OrdinaryEvidence p1831 ⟨(3/8), 45⟩ :=
  .rays pos1831 neg1831 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1832 : TraceProfile := ⟨⟨11, 7, (48681/65536), (2713/16384), (7941/65536), (8347791525/10000000000), ⟨(43/16), (175/64)⟩⟩, 0, 16, 14⟩
private def pos1832 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (14517/16384), false⟩) (.split (.terminal ⟨(1873905/524288), (333903/262144), (1022749/1048576), false⟩) (.terminal ⟨(4780527/1048576), (795407/524288), (1142649/1048576), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (619631/524288), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1430641/1048576), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1608197/1048576), false⟩))
private def neg1832 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (1230387/1048576), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (1249483/1048576), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (81133/65536), true⟩)) (.terminal ⟨(17699/8192), (807771/1048576), (656913/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1349647/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (356735/262144), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (191523/131072), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (832181/524288), true⟩))
private theorem checked1832 : OrdinaryEvidence p1832 ⟨(3/8), 45⟩ :=
  .rays pos1832 neg1832 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1833 : TraceProfile := ⟨⟨11, 7, (48681/65536), (10711/65536), (1929/16384), (8549221118/10000000000), ⟨(175/64), (89/32)⟩⟩, 0, 16, 14⟩
private def pos1833 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (913847/1048576), false⟩) (.split (.terminal ⟨(3806203/1048576), (84489/65536), (1024275/1048576), false⟩) (.terminal ⟨(4780527/1048576), (795407/524288), (142301/131072), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1236669/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (714775/524288), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1607657/1048576), false⟩))
private def neg1833 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (308265/262144), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (625961/524288), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (1300069/1048576), true⟩)) (.terminal ⟨(2340575/1048576), (841969/1048576), (659183/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (675593/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1428043/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (191613/131072), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1664801/1048576), true⟩))
private theorem checked1833 : OrdinaryEvidence p1833 ⟨(3/8), 45⟩ :=
  .rays pos1833 neg1833 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1834 : TraceProfile := ⟨⟨11, 7, (48681/65536), (10619/65536), (7571/65536), (8681443924/10000000000), ⟨(177/64), (45/16)⟩⟩, 0, 16, 14⟩
private def pos1834 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (56423/65536), false⟩) (.terminal ⟨(3755/1024), (1362491/1048576), (1025283/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (617461/524288), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (357205/262144), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (12557/8192), false⟩))
private def neg1834 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(98335/262144), (-1028143/1048576), (1234823/1048576), true⟩) (.terminal ⟨(189727/262144), (-84753/262144), (313383/262144), true⟩)) (.terminal ⟨(1855241/1048576), (598299/1048576), (650677/524288), true⟩)) (.terminal ⟨(2390655/1048576), (108021/131072), (660671/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (676103/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1428775/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1533383/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1665093/1048576), true⟩))
private theorem checked1834 : OrdinaryEvidence p1834 ⟨(3/8), 45⟩ :=
  .rays pos1834 neg1834 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1835 : TraceProfile := ⟨⟨11, 7, (34077/65536), (3703/16384), (8097/65536), (8473162635/10000000000), ⟨(85/32), (173/64)⟩⟩, 0, 16, 14⟩
private def pos1835 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (938473/1048576), false⟩) (.terminal ⟨(3382411/1048576), (614023/524288), (955735/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (310243/262144), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1431365/1048576), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (402139/262144), false⟩))
private def neg1835 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (1265459/1048576), true⟩) (.terminal ⟨(2974525/1048576), (273325/262144), (668739/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1348615/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1426201/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (765851/524288), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1664069/1048576), true⟩))
private theorem checked1835 : OrdinaryEvidence p1835 ⟨(3/8), 45⟩ :=
  .rays pos1835 neg1835 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1836 : TraceProfile := ⟨⟨11, 7, (34077/65536), (14683/65536), (7941/65536), (8603915793/10000000000), ⟨(43/16), (175/64)⟩⟩, 0, 16, 14⟩
private def pos1836 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (14517/16384), false⟩) (.split (.split (.terminal ⟨(427201/131072), (1238901/1048576), (956339/1048576), false⟩) (.terminal ⟨(4049143/1048576), (708351/524288), (1066665/1048576), false⟩)) (.terminal ⟨(4780527/1048576), (795407/524288), (1142649/1048576), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (619631/524288), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1430641/1048576), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1608197/1048576), false⟩))
private def neg1836 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (158371/131072), true⟩) (.terminal ⟨(189085/65536), (1111069/1048576), (1340235/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1349647/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (356735/262144), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (191523/131072), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (832181/524288), true⟩))
private theorem checked1836 : OrdinaryEvidence p1836 ⟨(3/8), 45⟩ :=
  .rays pos1836 neg1836 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1837 : TraceProfile := ⟨⟨11, 7, (34077/65536), (3623/16384), (1929/16384), (8797146241/10000000000), ⟨(175/64), (89/32)⟩⟩, 0, 16, 14⟩
private def pos1837 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (913847/1048576), false⟩) (.terminal ⟨(3470499/1048576), (1255005/1048576), (957265/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1236669/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (714775/524288), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1607657/1048576), false⟩))
private def neg1837 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (1269213/1048576), true⟩) (.terminal ⟨(96913/32768), (284259/262144), (1344293/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (675593/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1428043/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (191613/131072), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1664801/1048576), true⟩))
private theorem checked1837 : OrdinaryEvidence p1837 ⟨(3/8), 45⟩ :=
  .rays pos1837 neg1837 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1838 : TraceProfile := ⟨⟨11, 7, (34077/65536), (7183/32768), (7571/65536), (8924109323/10000000000), ⟨(177/64), (45/16)⟩⟩, 0, 16, 14⟩
private def pos1838 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3316771/1048576), (1207497/1048576), (56423/65536), false⟩) (.split (.split (.terminal ⟨(876449/262144), (79101/65536), (14967/16384), false⟩) (.terminal ⟨(4049143/1048576), (708351/524288), (32993/32768), false⟩)) (.terminal ⟨(4780527/1048576), (795407/524288), (141941/131072), false⟩))) (.terminal ⟨(6244283/1048576), (1870905/1048576), (617461/524288), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (357205/262144), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (12557/8192), false⟩))
private def neg1838 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(549/512), (18291/262144), (158837/131072), true⟩) (.terminal ⟨(197009/65536), (1154115/1048576), (673485/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (676103/524288), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1428775/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1533383/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1665093/1048576), true⟩))
private theorem checked1838 : OrdinaryEvidence p1838 ⟨(3/8), 45⟩ :=
  .rays pos1838 neg1838 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1839 : TraceProfile := ⟨⟨11, 7, (34077/65536), (15523/65536), (4493/32768), (7729471501/10000000000), ⟨(5/2), (81/32)⟩⟩, 0, 16, 14⟩
private def pos1839 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3194043/1048576), (583981/524288), (953693/1048576), false⟩) (.terminal ⟨(3318749/1048576), (604061/524288), (982433/1048576), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1250137/1048576), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (89707/65536), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1610525/1048576), false⟩))
private def neg1839 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(741/1024), (-21199/65536), (619713/524288), true⟩) (.terminal ⟨(1855241/1048576), (598299/1048576), (1290181/1048576), true⟩)) (.terminal ⟨(338949/131072), (31133/32768), (661425/524288), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (1343383/1048576), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (355619/262144), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (764641/524288), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (207825/131072), true⟩))
private theorem checked1839 : OrdinaryEvidence p1839 ⟨(3/8), 45⟩ :=
  .rays pos1839 neg1839 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1842 : TraceProfile := ⟨⟨11, 7, (34077/65536), (15453/65536), (139/1024), (7799681973/10000000000), ⟨(161/64), (163/64)⟩⟩, 0, 16, 14⟩
private def pos1842 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1854993/1048576), (299079/524288), (1011605/1048576), true⟩) (.terminal ⟨(3211633/1048576), (146715/131072), (953997/1048576), false⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (122367/131072), false⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (156165/131072), false⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (358739/262144), false⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (805173/524288), false⟩))
private def neg1842 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(741/1024), (-21199/65536), (1240283/1048576), true⟩) (.terminal ⟨(1855241/1048576), (598299/1048576), (1290855/1048576), true⟩)) (.terminal ⟨(683959/262144), (1005589/1048576), (1324285/1048576), true⟩)) (.terminal ⟨(3318749/1048576), (604061/524288), (167989/131072), true⟩)) (.terminal ⟨(6244283/1048576), (1870905/1048576), (1422851/1048576), true⟩)) (.terminal ⟨(6047675/524288), (160261/65536), (1529525/1048576), true⟩)) (.terminal ⟨(23797483/1048576), (3273809/1048576), (1662747/1048576), true⟩))
private theorem checked1842 : OrdinaryEvidence p1842 ⟨(3/8), 45⟩ :=
  .rays pos1842 neg1842 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def rowsPart12 : Nat → Option (OrdinaryRow ⟨(3/8), 45⟩)
  | 1820 => some ⟨p1820, checked1820⟩
  | 1821 => some ⟨p1821, checked1821⟩
  | 1822 => some ⟨p1822, checked1822⟩
  | 1823 => some ⟨p1823, checked1823⟩
  | 1824 => some ⟨p1824, checked1824⟩
  | 1825 => some ⟨p1825, checked1825⟩
  | 1826 => some ⟨p1826, checked1826⟩
  | 1827 => some ⟨p1827, checked1827⟩
  | 1828 => some ⟨p1828, checked1828⟩
  | 1829 => some ⟨p1829, checked1829⟩
  | 1830 => some ⟨p1830, checked1830⟩
  | 1831 => some ⟨p1831, checked1831⟩
  | 1832 => some ⟨p1832, checked1832⟩
  | 1833 => some ⟨p1833, checked1833⟩
  | 1834 => some ⟨p1834, checked1834⟩
  | 1835 => some ⟨p1835, checked1835⟩
  | 1836 => some ⟨p1836, checked1836⟩
  | 1837 => some ⟨p1837, checked1837⟩
  | 1838 => some ⟨p1838, checked1838⟩
  | 1839 => some ⟨p1839, checked1839⟩
  | 1842 => some ⟨p1842, checked1842⟩
  | _ => none

end Borcea.LowDegreeCover.Degree16Ordinary
