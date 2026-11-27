import Borcea.EndpointMedium299.Prices03
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part02

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r1702 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell1703 cell1704 (by decide +kernel) (by decide +kernel)

theorem r1700 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(23/32),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (36719/50000) r1701 r1702 (by decide +kernel) (by decide +kernel)

theorem r1698 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (23/32) r1699 r1700 (by decide +kernel) (by decide +kernel)

theorem cell1706 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,101,(4217/5000),(623/1000),-1⟩ 455988142257077 Borcea.HighDrift.Light.Remaining299.n1706 (by decide +kernel)

theorem cell1707 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,51,(4217/5000),(623/1000),-1⟩ 21928641519505 Borcea.HighDrift.Light.Remaining299.n1707 (by decide +kernel)

theorem r1705 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell1706 cell1707 (by decide +kernel) (by decide +kernel)

theorem r1697 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) r1698 r1705 (by decide +kernel) (by decide +kernel)

theorem r1691 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1692 r1697 (by decide +kernel) (by decide +kernel)

theorem r1689 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (11/16) r1690 r1691 (by decide +kernel) (by decide +kernel)

theorem cell1709 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,26,(2029/2500),(29/40),-1⟩ 1330379662725 Borcea.HighDrift.Light.Remaining299.n1709 (by decide +kernel)

theorem cell1712 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨128,100,(1683/2000),(169/250),-1⟩ 473302274684606 Borcea.HighDrift.Light.Remaining299.n1712 (by decide +kernel)

theorem cell1713 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨64,50,(8269/10000),(29/40),-1⟩ 28912832293426 Borcea.HighDrift.Light.Remaining299.n1713 (by decide +kernel)

theorem r1711 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1712 cell1713 (by decide +kernel) (by decide +kernel)

theorem cell1715 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨128,101,(8267/10000),(169/250),-1⟩ 428871406382343 Borcea.HighDrift.Light.Remaining299.n1715 (by decide +kernel)

theorem cell1716 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ ⟨64,51,(2029/2500),(29/40),-1⟩ 25959326855419 Borcea.HighDrift.Light.Remaining299.n1716 (by decide +kernel)

theorem r1714 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1715 cell1716 (by decide +kernel) (by decide +kernel)

theorem r1710 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) r1711 r1714 (by decide +kernel) (by decide +kernel)

theorem r1708 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1709 r1710 (by decide +kernel) (by decide +kernel)

theorem r1688 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r1689 r1708 (by decide +kernel) (by decide +kernel)

theorem r1717 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r1687 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r1688) r1717 (by decide +kernel) (by decide +kernel)

theorem r1669 : WindowCover (1/2) 399 ⟨⟨(51563/100000),(101/160)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (1792/3125) (WindowCover.known r1670) r1687 (by decide +kernel) (by decide +kernel)

theorem r1667 : WindowCover (1/2) 399 ⟨⟨(51563/100000),(101/160)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (5/8) (WindowCover.known r1668) r1669 (by decide +kernel) (by decide +kernel)

theorem r1733 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(13/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4541/5000) (by decide +kernel) (by decide +kernel)

theorem cell1735 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,96,(4541/5000),(72/125),-1⟩ 615670900974463 Borcea.HighDrift.Light.Remaining299.n1735 (by decide +kernel)

theorem cell1736 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,48,(4541/5000),(72/125),-1⟩ 35377705413179 Borcea.HighDrift.Light.Remaining299.n1736 (by decide +kernel)

theorem r1734 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(13/16),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1735 cell1736 (by decide +kernel) (by decide +kernel)

theorem r1732 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (13/16) r1733 r1734 (by decide +kernel) (by decide +kernel)

theorem cell1738 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,96,(8999/10000),(61/100),-1⟩ 590802880305973 Borcea.HighDrift.Light.Remaining299.n1738 (by decide +kernel)

theorem cell1739 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,48,(8999/10000),(61/100),-1⟩ 33834614621628 Borcea.HighDrift.Light.Remaining299.n1739 (by decide +kernel)

theorem r1737 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1738 cell1739 (by decide +kernel) (by decide +kernel)

theorem r1731 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r1732 r1737 (by decide +kernel) (by decide +kernel)

theorem cell1741 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ ⟨32,24,(2211/2500),(673/1000),-1⟩ 1969119925227 Borcea.HighDrift.Light.Remaining299.n1741 (by decide +kernel)

theorem cell1744 : Receipt ⟨⟨(51563/100000),(53009/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(53009/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ ⟨64,48,(2227/2500),(673/1000),-1⟩ 40524919401052 Borcea.HighDrift.Light.Remaining299.n1744 (by decide +kernel)

theorem cell1745 : Receipt ⟨⟨(53009/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(53009/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ ⟨64,48,(2211/2500),(673/1000),-1⟩ 37986237903334 Borcea.HighDrift.Light.Remaining299.n1745 (by decide +kernel)

theorem r1743 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (53009/100000) cell1744 cell1745 (by decide +kernel) (by decide +kernel)

theorem cell1746 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ ⟨64,48,(2211/2500),(673/1000),-1⟩ 35825205498237 Borcea.HighDrift.Light.Remaining299.n1746 (by decide +kernel)

theorem r1742 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 325 r1743 cell1746 (by decide +kernel) (by decide +kernel)

theorem r1740 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1741 r1742 (by decide +kernel) (by decide +kernel)

theorem r1730 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1731 r1740 (by decide +kernel) (by decide +kernel)

theorem cell1748 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,96,(8999/10000),(61/100),-1⟩ 499289019412329 Borcea.HighDrift.Light.Remaining299.n1748 (by decide +kernel)

theorem cell1749 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,48,(2211/2500),(673/1000),-1⟩ 30606041505337 Borcea.HighDrift.Light.Remaining299.n1749 (by decide +kernel)

theorem r1747 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell1748 cell1749 (by decide +kernel) (by decide +kernel)

theorem r1729 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1730 r1747 (by decide +kernel) (by decide +kernel)

theorem cell1754 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,98,(8967/10000),(72/125),-1⟩ 544622195540580 Borcea.HighDrift.Light.Remaining299.n1754 (by decide +kernel)

theorem cell1755 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,49,(8967/10000),(72/125),-1⟩ 31233345259517 Borcea.HighDrift.Light.Remaining299.n1755 (by decide +kernel)

theorem r1753 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1754 cell1755 (by decide +kernel) (by decide +kernel)

theorem cell1757 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,98,(4439/5000),(61/100),-1⟩ 523514829895894 Borcea.HighDrift.Light.Remaining299.n1757 (by decide +kernel)

end Borcea.MediumShape.Full299
