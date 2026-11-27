import Borcea.EndpointMedium299.Prices05
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part04

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r1803 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 325 cell1804 cell1805 (by decide +kernel) (by decide +kernel)

theorem r1801 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1802 r1803 (by decide +kernel) (by decide +kernel)

theorem r1795 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1796 r1801 (by decide +kernel) (by decide +kernel)

theorem cell1809 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,101,(8721/10000),(72/125),-1⟩ 435509093421722 Borcea.HighDrift.Light.Remaining299.n1809 (by decide +kernel)

theorem cell1810 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,51,(8721/10000),(72/125),-1⟩ 24948852418137 Borcea.HighDrift.Light.Remaining299.n1810 (by decide +kernel)

theorem r1808 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1809 cell1810 (by decide +kernel) (by decide +kernel)

theorem cell1811 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,101,(8619/10000),(61/100),-1⟩ 410644910415800 Borcea.HighDrift.Light.Remaining299.n1811 (by decide +kernel)

theorem r1807 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) r1808 cell1811 (by decide +kernel) (by decide +kernel)

theorem cell1812 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,101,(4217/5000),(673/1000),-1⟩ 402956625052765 Borcea.HighDrift.Light.Remaining299.n1812 (by decide +kernel)

theorem r1806 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1807 cell1812 (by decide +kernel) (by decide +kernel)

theorem r1794 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) r1795 r1806 (by decide +kernel) (by decide +kernel)

theorem cell1815 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,100,(8751/10000),(61/100),-1⟩ 393285188399161 Borcea.HighDrift.Light.Remaining299.n1815 (by decide +kernel)

theorem cell1816 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,101,(8619/10000),(61/100),-1⟩ 346189521135114 Borcea.HighDrift.Light.Remaining299.n1816 (by decide +kernel)

theorem r1814 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) cell1815 cell1816 (by decide +kernel) (by decide +kernel)

theorem cell1817 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,101,(4217/5000),(673/1000),-1⟩ 350381389967767 Borcea.HighDrift.Light.Remaining299.n1817 (by decide +kernel)

theorem r1813 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1814 cell1817 (by decide +kernel) (by decide +kernel)

theorem r1793 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1794 r1813 (by decide +kernel) (by decide +kernel)

theorem cell1819 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨16,13,(2029/2500),(783/1000),-1⟩ 78615353449 Borcea.HighDrift.Light.Remaining299.n1819 (by decide +kernel)

theorem cell1823 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,50,(1683/2000),(73/100),-1⟩ 28548818364012 Borcea.HighDrift.Light.Remaining299.n1823 (by decide +kernel)

theorem cell1824 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,51,(8267/10000),(73/100),-1⟩ 23848543389817 Borcea.HighDrift.Light.Remaining299.n1824 (by decide +kernel)

theorem r1822 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) cell1823 cell1824 (by decide +kernel) (by decide +kernel)

theorem cell1825 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,51,(2029/2500),(783/1000),-1⟩ 23748208231337 Borcea.HighDrift.Light.Remaining299.n1825 (by decide +kernel)

theorem r1821 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r1822 cell1825 (by decide +kernel) (by decide +kernel)

theorem cell1826 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,51,(2029/2500),(783/1000),-1⟩ 22878144090156 Borcea.HighDrift.Light.Remaining299.n1826 (by decide +kernel)

theorem r1820 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r1821 cell1826 (by decide +kernel) (by decide +kernel)

theorem r1818 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1819 r1820 (by decide +kernel) (by decide +kernel)

theorem r1792 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r1793 r1818 (by decide +kernel) (by decide +kernel)

theorem r1827 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r1791 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r1792) r1827 (by decide +kernel) (by decide +kernel)

theorem r1725 : WindowCover (1/2) 399 ⟨⟨(51563/100000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (1792/3125) r1726 r1791 (by decide +kernel) (by decide +kernel)

theorem cell1843 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,108,(4541/5000),(597/1000),-1⟩ 562172090274132 Borcea.HighDrift.Light.Remaining299.n1843 (by decide +kernel)

theorem cell1844 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(9479/50000),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨64,53,(8999/10000),(79/125),-1⟩ 35717121231250 Borcea.HighDrift.Light.Remaining299.n1844 (by decide +kernel)

theorem r1842 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell1843 cell1844 (by decide +kernel) (by decide +kernel)

theorem cell1845 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨128,106,(8999/10000),(79/125),-1⟩ 509405813021748 Borcea.HighDrift.Light.Remaining299.n1845 (by decide +kernel)

theorem r1841 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),(15/16)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 r1842 cell1845 (by decide +kernel) (by decide +kernel)

theorem cell1847 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,128,(8999/10000),(163/250),32⟩ 529079411412623 Borcea.HighDrift.Light.Remaining299.n1847 (by decide +kernel)

theorem cell1848 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,64,(8999/10000),(163/250),32⟩ 30269690533470 Borcea.HighDrift.Light.Remaining299.n1848 (by decide +kernel)

theorem r1846 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1847 cell1848 (by decide +kernel) (by decide +kernel)

theorem r1840 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) r1841 r1846 (by decide +kernel) (by decide +kernel)

theorem cell1851 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨0,1⟩⟩ ⟨128,128,(8967/10000),(77/125),32⟩ 465681520283512 Borcea.HighDrift.Light.Remaining299.n1851 (by decide +kernel)

theorem cell1852 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨0,1⟩⟩ ⟨64,64,(8967/10000),(77/125),48⟩ 26582678344009 Borcea.HighDrift.Light.Remaining299.n1852 (by decide +kernel)

theorem r1850 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 325 cell1851 cell1852 (by decide +kernel) (by decide +kernel)

theorem cell1853 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,128,(4439/5000),(163/250),32⟩ 429873323071350 Borcea.HighDrift.Light.Remaining299.n1853 (by decide +kernel)

end Borcea.MediumShape.Full299
