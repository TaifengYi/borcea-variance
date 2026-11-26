import Borcea.OrdinaryCache
import Borcea.DeferredOrdinary13

namespace Borcea.LowDegreeCover.CachedOrdinary13
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p1398 : TraceProfile := ⟨⟨11,7,(24687/65536),(21933/65536),(19405/65536),(1282356660/10000000000),⟨(81/64),(83/64)⟩⟩,0,13,11⟩
private theorem valid1398 : (DeferredOrdinary13.table.getRow 1398).map (fun r => r.p) = some p1398 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1401 : TraceProfile := ⟨⟨11,7,(6247/16384),(21867/65536),(9577/32768),(1398340856/10000000000),⟨(41/32),(21/16)⟩⟩,0,13,11⟩
private theorem valid1401 : (DeferredOrdinary13.table.getRow 1401).map (fun r => r.p) = some p1401 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1427 : TraceProfile := ⟨⟨11,7,(24235/65536),(5507/16384),(19789/65536),(1015096219/10000000000),⟨(5/4),(81/64)⟩⟩,0,13,11⟩
private theorem valid1427 : (DeferredOrdinary13.table.getRow 1427).map (fun r => r.p) = some p1427 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1436 : TraceProfile := ⟨⟨11,7,(12569/32768),(21833/65536),(9515/32768),(1365581537/10000000000),⟨(83/64),(21/16)⟩⟩,0,13,11⟩
private theorem valid1436 : (DeferredOrdinary13.table.getRow 1436).map (fun r => r.p) = some p1436 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1451 : TraceProfile := ⟨⟨11,7,(21407/65536),(10659/32768),(17379/65536),(2315669693/10000000000),⟨(45/32),(91/64)⟩⟩,0,13,11⟩
private theorem valid1451 : (DeferredOrdinary13.table.getRow 1451).map (fun r => r.p) = some p1451 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1455 : TraceProfile := ⟨⟨11,7,(5411/16384),(21239/65536),(17157/65536),(2409108658/10000000000),⟨(91/64),(23/16)⟩⟩,0,13,11⟩
private theorem valid1455 : (DeferredOrdinary13.table.getRow 1455).map (fun r => r.p) = some p1455 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1461 : TraceProfile := ⟨⟨41,25,(20951/32768),(19465/65536),(1179/4096),(1009141881/10000000000),⟨(185/128),(187/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1461 : (DeferredOrdinary13.table.getRow 1461).map (fun r => r.p) = some p1461 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1463 : TraceProfile := ⟨⟨11,7,(22117/65536),(21077/65536),(8361/32768),(2594212578/10000000000),⟨(93/64),(47/32)⟩⟩,0,13,11⟩
private theorem valid1463 : (DeferredOrdinary13.table.getRow 1463).map (fun r => r.p) = some p1463 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1466 : TraceProfile := ⟨⟨11,7,(11295/32768),(1307/4096),(4075/16384),(2776667194/10000000000),⟨(95/64),(3/2)⟩⟩,0,13,11⟩
private theorem valid1466 : (DeferredOrdinary13.table.getRow 1466).map (fun r => r.p) = some p1466 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1470 : TraceProfile := ⟨⟨11,7,(11413/32768),(20829/65536),(16093/65536),(2866956198/10000000000),⟨(3/2),(97/64)⟩⟩,0,13,11⟩
private theorem valid1470 : (DeferredOrdinary13.table.getRow 1470).map (fun r => r.p) = some p1470 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1475 : TraceProfile := ⟨⟨11,7,(5825/16384),(5165/16384),(7845/32768),(3045467499/10000000000),⟨(49/32),(99/64)⟩⟩,0,13,11⟩
private theorem valid1475 : (DeferredOrdinary13.table.getRow 1475).map (fun r => r.p) = some p1475 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1479 : TraceProfile := ⟨⟨41,25,(41001/65536),(19613/65536),(4835/16384),(821910995/10000000000),⟨(181/128),(183/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1479 : (DeferredOrdinary13.table.getRow 1479).map (fun r => r.p) = some p1479 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1523 : TraceProfile := ⟨⟨11,7,(9935/32768),(21799/65536),(9453/32768),(1741442258/10000000000),⟨(83/64),(85/64)⟩⟩,0,13,11⟩
private theorem valid1523 : (DeferredOrdinary13.table.getRow 1523).map (fun r => r.p) = some p1523 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1524 : TraceProfile := ⟨⟨11,7,(20343/65536),(10829/32768),(18421/65536),(1935641550/10000000000),⟨(85/64),(87/64)⟩⟩,0,13,11⟩
private theorem valid1524 : (DeferredOrdinary13.table.getRow 1524).map (fun r => r.p) = some p1524 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1525 : TraceProfile := ⟨⟨11,7,(20579/65536),(21585/65536),(2273/8192),(2031756887/10000000000),⟨(43/32),(11/8)⟩⟩,0,13,11⟩
private theorem valid1525 : (DeferredOrdinary13.table.getRow 1525).map (fun r => r.p) = some p1525 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1526 : TraceProfile := ⟨⟨11,7,(5263/16384),(10717/32768),(17719/65536),(2222003072/10000000000),⟨(11/8),(45/32)⟩⟩,0,13,11⟩
private theorem valid1526 : (DeferredOrdinary13.table.getRow 1526).map (fun r => r.p) = some p1526 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1527 : TraceProfile := ⟨⟨11,7,(1301/4096),(10755/32768),(8975/32768),(2127178380/10000000000),⟨(87/64),(89/64)⟩⟩,0,13,11⟩
private theorem valid1527 : (DeferredOrdinary13.table.getRow 1527).map (fun r => r.p) = some p1527 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1529 : TraceProfile := ⟨⟨11,7,(20461/65536),(21621/65536),(9151/32768),(1935089508/10000000000),⟨(43/32),(87/64)⟩⟩,0,13,11⟩
private theorem valid1529 : (DeferredOrdinary13.table.getRow 1529).map (fun r => r.p) = some p1529 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1531 : TraceProfile := ⟨⟨11,7,(10467/32768),(671/2048),(8917/32768),(2126712344/10000000000),⟨(11/8),(89/64)⟩⟩,0,13,11⟩
private theorem valid1531 : (DeferredOrdinary13.table.getRow 1531).map (fun r => r.p) = some p1531 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1535 : TraceProfile := ⟨⟨11,7,(21171/65536),(21395/65536),(17605/65536),(2221521707/10000000000),⟨(89/64),(45/32)⟩⟩,0,13,11⟩
private theorem valid1535 : (DeferredOrdinary13.table.getRow 1535).map (fun r => r.p) = some p1535 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1541 : TraceProfile := ⟨⟨41,25,(9687/16384),(19963/65536),(10295/32768),(341617566/10000000000),⟨(171/128),(173/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1541 : (DeferredOrdinary13.table.getRow 1541).map (fun r => r.p) = some p1541 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1544 : TraceProfile := ⟨⟨41,25,(39199/65536),(19895/65536),(20333/65536),(439123007/10000000000),⟨(173/128),(175/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1544 : (DeferredOrdinary13.table.getRow 1544).map (fun r => r.p) = some p1544 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1547 : TraceProfile := ⟨⟨41,25,(39649/65536),(19827/65536),(1255/4096),(535831572/10000000000),⟨(175/128),(177/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1547 : (DeferredOrdinary13.table.getRow 1547).map (fun r => r.p) = some p1547 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1550 : TraceProfile := ⟨⟨41,25,(10025/16384),(19757/65536),(9915/32768),(631849442/10000000000),⟨(177/128),(179/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1550 : (DeferredOrdinary13.table.getRow 1550).map (fun r => r.p) = some p1550 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1554 : TraceProfile := ⟨⟨11,7,(25439/65536),(5441/16384),(587/2048),(1481913823/10000000000),⟨(21/16),(85/64)⟩⟩,0,13,11⟩
private theorem valid1554 : (DeferredOrdinary13.table.getRow 1554).map (fun r => r.p) = some p1554 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1557 : TraceProfile := ⟨⟨11,7,(20225/65536),(10847/32768),(18541/65536),(1838178689/10000000000),⟨(85/64),(43/32)⟩⟩,0,13,11⟩
private theorem valid1557 : (DeferredOrdinary13.table.getRow 1557).map (fun r => r.p) = some p1557 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1559 : TraceProfile := ⟨⟨41,25,(39875/65536),(1237/4096),(19955/65536),(583880060/10000000000),⟨(11/8),(89/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1559 : (DeferredOrdinary13.table.getRow 1559).map (fun r => r.p) = some p1559 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1563 : TraceProfile := ⟨⟨41,25,(40325/65536),(19721/65536),(9853/32768),(679699820/10000000000),⟨(89/64),(45/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1563 : (DeferredOrdinary13.table.getRow 1563).map (fun r => r.p) = some p1563 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1567 : TraceProfile := ⟨⟨41,25,(37847/65536),(20093/65536),(10557/32768),(144548955/10000000000),⟨(167/128),(169/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1567 : (DeferredOrdinary13.table.getRow 1567).map (fun r => r.p) = some p1567 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1572 : TraceProfile := ⟨⟨41,25,(26925/65536),(5039/16384),(8591/32768),(1133320895/10000000000),⟨(165/128),(167/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1572 : (DeferredOrdinary13.table.getRow 1572).map (fun r => r.p) = some p1572 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1574 : TraceProfile := ⟨⟨41,25,(26277/65536),(20275/65536),(4405/16384),(933167785/10000000000),⟨(161/128),(163/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1574 : (DeferredOrdinary13.table.getRow 1574).map (fun r => r.p) = some p1574 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1577 : TraceProfile := ⟨⟨41,25,(26601/65536),(2527/8192),(17399/65536),(1033675734/10000000000),⟨(163/128),(165/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1577 : (DeferredOrdinary13.table.getRow 1577).map (fun r => r.p) = some p1577 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1590 : TraceProfile := ⟨⟨41,25,(38523/65536),(4999/16384),(1295/4096),(292589439/10000000000),⟨(85/64),(43/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1590 : (DeferredOrdinary13.table.getRow 1590).map (fun r => r.p) = some p1590 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1593 : TraceProfile := ⟨⟨41,25,(38973/65536),(19929/65536),(20461/65536),(390518530/10000000000),⟨(43/32),(87/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1593 : (DeferredOrdinary13.table.getRow 1593).map (fun r => r.p) = some p1593 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1608 : TraceProfile := ⟨⟨41,25,(1693/4096),(5031/16384),(8537/32768),(1182980559/10000000000),⟨(83/64),(21/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1608 : (DeferredOrdinary13.table.getRow 1608).map (fun r => r.p) = some p1608 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1609 : TraceProfile := ⟨⟨41,25,(13625/32768),(20093/65536),(16967/65536),(1232379642/10000000000),⟨(167/128),(169/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1609 : (DeferredOrdinary13.table.getRow 1609).map (fun r => r.p) = some p1609 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1610 : TraceProfile := ⟨⟨41,25,(6853/16384),(20061/65536),(4215/16384),(1281713956/10000000000),⟨(21/16),(85/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1610 : (DeferredOrdinary13.table.getRow 1610).map (fun r => r.p) = some p1610 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1615 : TraceProfile := ⟨⟨41,25,(26439/65536),(10123/32768),(17509/65536),(983492415/10000000000),⟨(81/64),(41/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1615 : (DeferredOrdinary13.table.getRow 1615).map (fun r => r.p) = some p1615 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1627 : TraceProfile := ⟨⟨41,25,(13057/32768),(1269/4096),(17731/65536),(882747007/10000000000),⟨(5/4),(81/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1627 : (DeferredOrdinary13.table.getRow 1627).map (fun r => r.p) = some p1627 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1632 : TraceProfile := ⟨⟨41,25,(3467/8192),(4999/16384),(8325/32768),(1379715925/10000000000),⟨(85/64),(43/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1632 : (DeferredOrdinary13.table.getRow 1632).map (fun r => r.p) = some p1632 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1633 : TraceProfile := ⟨⟨41,25,(27899/65536),(19963/65536),(8273/32768),(1428379977/10000000000),⟨(171/128),(173/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1633 : (DeferredOrdinary13.table.getRow 1633).map (fun r => r.p) = some p1633 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1634 : TraceProfile := ⟨⟨41,25,(28061/65536),(19929/65536),(8221/32768),(1477060491/10000000000),⟨(43/32),(87/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1634 : (DeferredOrdinary13.table.getRow 1634).map (fun r => r.p) = some p1634 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1635 : TraceProfile := ⟨⟨41,25,(28223/65536),(19895/65536),(16339/65536),(1525513176/10000000000),⟨(173/128),(175/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1635 : (DeferredOrdinary13.table.getRow 1635).map (fun r => r.p) = some p1635 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1636 : TraceProfile := ⟨⟨41,25,(3609/8192),(19757/65536),(15935/65536),(1717339087/10000000000),⟨(177/128),(179/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1636 : (DeferredOrdinary13.table.getRow 1636).map (fun r => r.p) = some p1636 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1637 : TraceProfile := ⟨⟨41,25,(14517/32768),(19721/65536),(15835/65536),(1765012866/10000000000),⟨(89/64),(45/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1637 : (DeferredOrdinary13.table.getRow 1637).map (fun r => r.p) = some p1637 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1648 : TraceProfile := ⟨⟨41,25,(42353/65536),(9695/32768),(18631/65536),(1101651752/10000000000),⟨(187/128),(189/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1648 : (DeferredOrdinary13.table.getRow 1648).map (fun r => r.p) = some p1648 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1651 : TraceProfile := ⟨⟨11,7,(22353/65536),(20995/65536),(16509/65536),(2685815351/10000000000),⟨(47/32),(95/64)⟩⟩,0,13,11⟩
private theorem valid1651 : (DeferredOrdinary13.table.getRow 1651).map (fun r => r.p) = some p1651 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1655 : TraceProfile := ⟨⟨41,25,(10363/16384),(4885/16384),(19101/65536),(915747127/10000000000),⟨(183/128),(185/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1655 : (DeferredOrdinary13.table.getRow 1655).map (fun r => r.p) = some p1655 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1659 : TraceProfile := ⟨⟨41,25,(42127/65536),(4857/16384),(4687/16384),(1055428232/10000000000),⟨(93/64),(47/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1659 : (DeferredOrdinary13.table.getRow 1659).map (fun r => r.p) = some p1659 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1663 : TraceProfile := ⟨⟨41,25,(21289/32768),(2419/8192),(4629/16384),(1147710857/10000000000),⟨(47/32),(95/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1663 : (DeferredOrdinary13.table.getRow 1663).map (fun r => r.p) = some p1663 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1667 : TraceProfile := ⟨⟨41,25,(5097/8192),(19649/65536),(9731/32768),(774632772/10000000000),⟨(45/32),(91/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1667 : (DeferredOrdinary13.table.getRow 1667).map (fun r => r.p) = some p1667 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1671 : TraceProfile := ⟨⟨41,25,(20613/32768),(2447/8192),(4805/16384),(869016328/10000000000),⟨(91/64),(23/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1671 : (DeferredOrdinary13.table.getRow 1671).map (fun r => r.p) = some p1671 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1675 : TraceProfile := ⟨⟨41,25,(44155/65536),(9541/32768),(4433/16384),(1465196038/10000000000),⟨(195/128),(197/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1675 : (DeferredOrdinary13.table.getRow 1675).map (fun r => r.p) = some p1675 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1679 : TraceProfile := ⟨⟨41,25,(44605/65536),(19003/65536),(17515/65536),(1554501828/10000000000),⟨(197/128),(199/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1679 : (DeferredOrdinary13.table.getRow 1679).map (fun r => r.p) = some p1679 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1681 : TraceProfile := ⟨⟨11,7,(1471/4096),(10287/32768),(3873/16384),(3133959462/10000000000),⟨(99/64),(25/16)⟩⟩,0,13,11⟩
private theorem valid1681 : (DeferredOrdinary13.table.getRow 1681).map (fun r => r.p) = some p1681 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1685 : TraceProfile := ⟨⟨41,25,(5463/8192),(2395/8192),(561/2048),(1375350653/10000000000),⟨(193/128),(195/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1685 : (DeferredOrdinary13.table.getRow 1685).map (fun r => r.p) = some p1685 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1688 : TraceProfile := ⟨⟨41,25,(21627/32768),(19237/65536),(18175/65536),(1284816371/10000000000),⟨(191/128),(193/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1688 : (DeferredOrdinary13.table.getRow 1688).map (fun r => r.p) = some p1688 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1693 : TraceProfile := ⟨⟨41,25,(10757/16384),(4819/16384),(1143/4096),(1239280209/10000000000),⟨(95/64),(3/2)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1693 : (DeferredOrdinary13.table.getRow 1693).map (fun r => r.p) = some p1693 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1697 : TraceProfile := ⟨⟨41,25,(11095/16384),(19043/65536),(17623/65536),(1509896484/10000000000),⟨(49/32),(99/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1697 : (DeferredOrdinary13.table.getRow 1697).map (fun r => r.p) = some p1697 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1701 : TraceProfile := ⟨⟨41,25,(44831/65536),(4741/16384),(17/64),(1598753144/10000000000),⟨(99/64),(25/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1701 : (DeferredOrdinary13.table.getRow 1701).map (fun r => r.p) = some p1701 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1705 : TraceProfile := ⟨⟨41,25,(43479/65536),(19199/65536),(18063/65536),(1330132860/10000000000),⟨(3/2),(97/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1705 : (DeferredOrdinary13.table.getRow 1705).map (fun r => r.p) = some p1705 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1795 : TraceProfile := ⟨⟨41,25,(45281/65536),(18885/65536),(17195/65536),(1687045694/10000000000),⟨(25/16),(101/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1795 : (DeferredOrdinary13.table.getRow 1795).map (fun r => r.p) = some p1795 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1799 : TraceProfile := ⟨⟨41,25,(11433/16384),(18805/65536),(8493/32768),(1774620174/10000000000),⟨(101/64),(51/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1799 : (DeferredOrdinary13.table.getRow 1799).map (fun r => r.p) = some p1799 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1804 : TraceProfile := ⟨⟨41,25,(46633/65536),(18645/65536),(16577/65536),(1947936834/10000000000),⟨(103/64),(13/8)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1804 : (DeferredOrdinary13.table.getRow 1804).map (fun r => r.p) = some p1804 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart02 : OrdinaryCache.Index DeferredOrdinary13.table.getRow := (.join 1590 (.join 1527 (.join 1466 (.join 1451 (.join 1427 (.join 1401 (.one 1398 p1398 valid1398) (.one 1401 p1401 valid1401)) (.join 1436 (.one 1427 p1427 valid1427) (.one 1436 p1436 valid1436))) (.join 1461 (.join 1455 (.one 1451 p1451 valid1451) (.one 1455 p1455 valid1455)) (.join 1463 (.one 1461 p1461 valid1461) (.one 1463 p1463 valid1463)))) (.join 1523 (.join 1475 (.join 1470 (.one 1466 p1466 valid1466) (.one 1470 p1470 valid1470)) (.join 1479 (.one 1475 p1475 valid1475) (.one 1479 p1479 valid1479))) (.join 1525 (.join 1524 (.one 1523 p1523 valid1523) (.one 1524 p1524 valid1524)) (.join 1526 (.one 1525 p1525 valid1525) (.one 1526 p1526 valid1526))))) (.join 1554 (.join 1541 (.join 1531 (.join 1529 (.one 1527 p1527 valid1527) (.one 1529 p1529 valid1529)) (.join 1535 (.one 1531 p1531 valid1531) (.one 1535 p1535 valid1535))) (.join 1547 (.join 1544 (.one 1541 p1541 valid1541) (.one 1544 p1544 valid1544)) (.join 1550 (.one 1547 p1547 valid1547) (.one 1550 p1550 valid1550)))) (.join 1567 (.join 1559 (.join 1557 (.one 1554 p1554 valid1554) (.one 1557 p1557 valid1557)) (.join 1563 (.one 1559 p1559 valid1559) (.one 1563 p1563 valid1563))) (.join 1574 (.join 1572 (.one 1567 p1567 valid1567) (.one 1572 p1572 valid1572)) (.join 1577 (.one 1574 p1574 valid1574) (.one 1577 p1577 valid1577)))))) (.join 1659 (.join 1633 (.join 1610 (.join 1608 (.join 1593 (.one 1590 p1590 valid1590) (.one 1593 p1593 valid1593)) (.join 1609 (.one 1608 p1608 valid1608) (.one 1609 p1609 valid1609))) (.join 1627 (.join 1615 (.one 1610 p1610 valid1610) (.one 1615 p1615 valid1615)) (.join 1632 (.one 1627 p1627 valid1627) (.one 1632 p1632 valid1632)))) (.join 1637 (.join 1635 (.join 1634 (.one 1633 p1633 valid1633) (.one 1634 p1634 valid1634)) (.join 1636 (.one 1635 p1635 valid1635) (.one 1636 p1636 valid1636))) (.join 1651 (.join 1648 (.one 1637 p1637 valid1637) (.one 1648 p1648 valid1648)) (.join 1655 (.one 1651 p1651 valid1651) (.one 1655 p1655 valid1655))))) (.join 1688 (.join 1675 (.join 1667 (.join 1663 (.one 1659 p1659 valid1659) (.one 1663 p1663 valid1663)) (.join 1671 (.one 1667 p1667 valid1667) (.one 1671 p1671 valid1671))) (.join 1681 (.join 1679 (.one 1675 p1675 valid1675) (.one 1679 p1679 valid1679)) (.join 1685 (.one 1681 p1681 valid1681) (.one 1685 p1685 valid1685)))) (.join 1705 (.join 1697 (.join 1693 (.one 1688 p1688 valid1688) (.one 1693 p1693 valid1693)) (.join 1701 (.one 1697 p1697 valid1697) (.one 1701 p1701 valid1701))) (.join 1799 (.join 1795 (.one 1705 p1705 valid1705) (.one 1795 p1795 valid1795)) (.join 1804 (.one 1799 p1799 valid1799) (.one 1804 p1804 valid1804)))))))

end Borcea.LowDegreeCover.CachedOrdinary13
