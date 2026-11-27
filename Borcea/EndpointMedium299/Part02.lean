import Borcea.EndpointMedium299.Prices02
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part01
import Borcea.EndpointMediumBand299B2
import Borcea.EndpointMedium400.Part02

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r1576 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1577 cell1578 (by decide +kernel) (by decide +kernel)

theorem r1568 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1569 r1576 (by decide +kernel) (by decide +kernel)

theorem r1538 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (48673/100000) r1539 (WindowCover.known r1568) (by decide +kernel) (by decide +kernel)

theorem r1581 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem cell1584 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,128,(4557/5000),(163/250),32⟩ 465401379420309 Borcea.HighDrift.Light.Remaining299.n1584 (by decide +kernel)

theorem r1580 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (48673/100000) r1581 (WindowCover.known cell1584) (by decide +kernel) (by decide +kernel)

theorem r1586 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem cell1587 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,64,(8971/10000),(719/1000),32⟩ 27593982188660 Borcea.HighDrift.Light.Remaining299.n1587 (by decide +kernel)

theorem r1585 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (48673/100000) r1586 (WindowCover.known cell1587) (by decide +kernel) (by decide +kernel)

theorem r1579 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (17/80) r1580 r1585 (by decide +kernel) (by decide +kernel)

theorem r1537 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 350 r1538 r1579 (by decide +kernel) (by decide +kernel)

theorem cell1590 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨64,61,(8839/10000),(39/50),16⟩ 28471921952300 Borcea.HighDrift.Light.Remaining299.n1590 (by decide +kernel)

theorem cell1591 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,30,(2179/2500),(837/1000),12⟩ 1281819240042 Borcea.HighDrift.Light.Remaining299.n1591 (by decide +kernel)

theorem r1589 : Receipt ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1590 cell1591 (by decide +kernel) (by decide +kernel)

theorem r1593 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(48673/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  WindowCover.below _ (by decide +kernel)

theorem cell1629 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ ⟨128,127,(8839/10000),(39/50),16⟩ 579435062103972 Borcea.HighDrift.Light.Remaining299.n1629 (by decide +kernel)

theorem cell1630 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ ⟨64,64,(8839/10000),(39/50),24⟩ 32377146862294 Borcea.HighDrift.Light.Remaining299.n1630 (by decide +kernel)

theorem r1628 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 325 cell1629 cell1630 (by decide +kernel) (by decide +kernel)

theorem cell1631 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,64,(8839/10000),(39/50),24⟩ 25943401596902 Borcea.HighDrift.Light.Remaining299.n1631 (by decide +kernel)

theorem r1627 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r1628 cell1631 (by decide +kernel) (by decide +kernel)

theorem cell1634 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,110,(2179/2500),(103/125),-1⟩ 476899293730336 Borcea.HighDrift.Light.Remaining299.n1634 (by decide +kernel)

theorem cell1636 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(8177/25000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(8177/25000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,126,(1097/1250),(809/1000),16⟩ 495158384323327 Borcea.HighDrift.Light.Remaining299.n1636 (by decide +kernel)

theorem cell1638 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ ⟨128,121,(2179/2500),(837/1000),16⟩ 524264966312205 Borcea.HighDrift.Light.Remaining299.n1638 (by decide +kernel)

theorem cell1639 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ ⟨64,60,(2179/2500),(837/1000),16⟩ 28533482458354 Borcea.HighDrift.Light.Remaining299.n1639 (by decide +kernel)

theorem r1637 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 325 cell1638 cell1639 (by decide +kernel) (by decide +kernel)

theorem r1635 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (8177/25000) cell1636 r1637 (by decide +kernel) (by decide +kernel)

theorem r1633 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .second (31/32) cell1634 r1635 (by decide +kernel) (by decide +kernel)

theorem cell1640 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨128,125,(2179/2500),(837/1000),16⟩ 402219159808068 Borcea.HighDrift.Light.Remaining299.n1640 (by decide +kernel)

theorem r1632 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r1633 cell1640 (by decide +kernel) (by decide +kernel)

theorem r1626 : Receipt ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r1627 r1632 (by decide +kernel) (by decide +kernel)

theorem r1592 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  WindowCover.join _ .radius (48673/100000) r1593 (WindowCover.known r1626) (by decide +kernel) (by decide +kernel)

theorem r1588 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .angle (1/2) (WindowCover.known r1589) r1592 (by decide +kernel) (by decide +kernel)

theorem r1536 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r1537 r1588 (by decide +kernel) (by decide +kernel)

theorem r1466 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (15/16) r1467 r1536 (by decide +kernel) (by decide +kernel)

theorem r1641 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r1465 : WindowCover (1/2) 399 ⟨⟨(22891/50000),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 r1466 r1641 (by decide +kernel) (by decide +kernel)

theorem r201 : WindowCover (1/2) 399 ⟨⟨(2/5),(51563/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (22891/50000) r202 r1465 (by decide +kernel) (by decide +kernel)

theorem r9 : WindowCover (1/2) 399 ⟨⟨(2/5),(51563/100000)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (7/8) r10 r201 (by decide +kernel) (by decide +kernel)

theorem r7 : WindowCover (1/2) 399 ⟨⟨(2/5),(51563/100000)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/4) (WindowCover.known Borcea.MediumShape.Band299.r8) r9 (by decide +kernel) (by decide +kernel)

theorem r1668 : Receipt ⟨⟨(51563/100000),(101/160)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (2029/2500) (by decide +kernel) (by decide +kernel)

theorem r1671 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8711/10000) (by decide +kernel) (by decide +kernel)

theorem r1673 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(11/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8421/10000) (by decide +kernel) (by decide +kernel)

theorem cell1676 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,25,(8421/10000),(29/40),-1⟩ 1587096975567 Borcea.HighDrift.Light.Remaining299.n1676 (by decide +kernel)

theorem r1679 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.void _ (8701/10000) (by decide +kernel) (by decide +kernel)

theorem cell1680 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨128,96,(857/1000),(29/40),-1⟩ 544961631916182 Borcea.HighDrift.Light.Remaining299.n1680 (by decide +kernel)

theorem r1678 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r1679 cell1680 (by decide +kernel) (by decide +kernel)

theorem cell1683 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,49,(107/125),(169/250),-1⟩ 36113974475829 Borcea.HighDrift.Light.Remaining299.n1683 (by decide +kernel)

theorem cell1684 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,49,(8421/10000),(29/40),-1⟩ 32599523566269 Borcea.HighDrift.Light.Remaining299.n1684 (by decide +kernel)

theorem r1682 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1683 cell1684 (by decide +kernel) (by decide +kernel)

theorem cell1685 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,49,(8421/10000),(29/40),-1⟩ 30232497000182 Borcea.HighDrift.Light.Remaining299.n1685 (by decide +kernel)

theorem r1681 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r1682 cell1685 (by decide +kernel) (by decide +kernel)

theorem r1677 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (27227/50000) r1678 r1681 (by decide +kernel) (by decide +kernel)

theorem r1675 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1676 r1677 (by decide +kernel) (by decide +kernel)

theorem r1674 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r1675 Borcea.MediumShape.Band400.cell1686 (by decide +kernel) (by decide +kernel)

theorem r1672 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (11/16) r1673 r1674 (by decide +kernel) (by decide +kernel)

theorem r1670 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r1671 r1672 (by decide +kernel) (by decide +kernel)

theorem r1690 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4217/5000) (by decide +kernel) (by decide +kernel)

theorem r1693 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8751/10000) (by decide +kernel) (by decide +kernel)

theorem r1695 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (8721/10000) (by decide +kernel) (by decide +kernel)

theorem cell1696 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,101,(8619/10000),(113/200),-1⟩ 419603294078873 Borcea.HighDrift.Light.Remaining299.n1696 (by decide +kernel)

theorem r1694 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r1695 cell1696 (by decide +kernel) (by decide +kernel)

theorem r1692 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) r1693 r1694 (by decide +kernel) (by decide +kernel)

theorem r1699 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(11/16),(23/32)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4287/5000) (by decide +kernel) (by decide +kernel)

theorem r1701 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(23/32),(36719/50000)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4287/5000) (by decide +kernel) (by decide +kernel)

theorem cell1703 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,100,(4287/5000),(623/1000),-1⟩ 504033604468659 Borcea.HighDrift.Light.Remaining299.n1703 (by decide +kernel)

theorem cell1704 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨32,25,(4287/5000),(623/1000),-1⟩ 1850010107593 Borcea.HighDrift.Light.Remaining299.n1704 (by decide +kernel)

end Borcea.MediumShape.Full299
