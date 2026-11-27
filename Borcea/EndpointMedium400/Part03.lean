import Borcea.EndpointMedium400.Prices03
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part02
import Borcea.EndpointMediumBand299B1

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem cell1786 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,49,(4439/5000),(61/100),-1⟩ 22866450484267 Borcea.HighDrift.Light.Medium400.n1786 (by decide +kernel)

theorem r1786 : DegreeReceipt 400 ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1786

theorem r1784 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (27227/50000) r1785 r1786 (by decide +kernel) (by decide +kernel)

theorem cell1788 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,48,(2211/2500),(673/1000),-1⟩ 22830519768149 Borcea.HighDrift.Light.Medium400.n1788 (by decide +kernel)

theorem r1788 : DegreeReceipt 400 ⟨⟨(51563/100000),(27227/50000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1788

theorem cell1789 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,49,(8711/10000),(673/1000),-1⟩ 19988722917498 Borcea.HighDrift.Light.Medium400.n1789 (by decide +kernel)

theorem r1789 : DegreeReceipt 400 ⟨⟨(27227/50000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1789

theorem r1787 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (27227/50000) r1788 r1789 (by decide +kernel) (by decide +kernel)

theorem r1783 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1784 r1787 (by decide +kernel) (by decide +kernel)

theorem cell1790 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,98,(8421/10000),(783/1000),-1⟩ 361605618057118 Borcea.HighDrift.Light.Medium400.n1790 (by decide +kernel)

theorem r1790 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1790

theorem r1782 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1783 r1790 (by decide +kernel) (by decide +kernel)

theorem r1726 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1782 (by decide +kernel) (by decide +kernel)

theorem cell1830 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,50,(8751/10000),(61/100),-1⟩ 20309527973245 Borcea.HighDrift.Light.Medium400.n1830 (by decide +kernel)

theorem r1830 : DegreeReceipt 400 ⟨⟨(1792/3125),(30117/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1830

theorem cell1831 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(8619/10000),(61/100),-1⟩ 17844766083287 Borcea.HighDrift.Light.Medium400.n1831 (by decide +kernel)

theorem r1831 : DegreeReceipt 400 ⟨⟨(30117/50000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1831

theorem r1829 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (30117/50000) r1830 r1831 (by decide +kernel) (by decide +kernel)

theorem cell1832 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(4217/5000),(673/1000),-1⟩ 17733617147556 Borcea.HighDrift.Light.Medium400.n1832 (by decide +kernel)

theorem r1832 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1832

theorem r1828 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1829 r1832 (by decide +kernel) (by decide +kernel)

theorem cell1833 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(2029/2500),(783/1000),-1⟩ 16211250377912 Borcea.HighDrift.Light.Medium400.n1833 (by decide +kernel)

theorem r1833 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1833

theorem r1827 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1828 r1833 (by decide +kernel) (by decide +kernel)

theorem r1791 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1827 (by decide +kernel) (by decide +kernel)

theorem r1725 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (1792/3125) r1726 r1791 (by decide +kernel) (by decide +kernel)

theorem cell1892 : Receipt ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,128,(8999/10000),(163/250),48⟩ 329753003651394 Borcea.HighDrift.Light.Medium400.n1892 (by decide +kernel)

theorem r1892 : DegreeReceipt 400 ⟨⟨(51563/100000),(27227/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1892

theorem cell1893 : Receipt ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(4439/5000),(163/250),48⟩ 18524260884921 Borcea.HighDrift.Light.Medium400.n1893 (by decide +kernel)

theorem r1893 : DegreeReceipt 400 ⟨⟨(27227/50000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1893

theorem r1891 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (27227/50000) r1892 r1893 (by decide +kernel) (by decide +kernel)

theorem cell1894 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(8711/10000),(719/1000),32⟩ 19433173985306 Borcea.HighDrift.Light.Medium400.n1894 (by decide +kernel)

theorem r1894 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1894

theorem r1890 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1891 r1894 (by decide +kernel) (by decide +kernel)

theorem cell1896 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(8421/10000),(811/1000),-1⟩ 17652756506171 Borcea.HighDrift.Light.Medium400.n1896 (by decide +kernel)

theorem r1896 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1896

theorem cell1897 : Receipt ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,127,(8421/10000),(837/1000),32⟩ 274544947272828 Borcea.HighDrift.Light.Medium400.n1897 (by decide +kernel)

theorem r1897 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1897

theorem r1895 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (15/16) r1896 r1897 (by decide +kernel) (by decide +kernel)

theorem r1889 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1890 r1895 (by decide +kernel) (by decide +kernel)

theorem r1835 : DegreeReceipt 400 ⟨⟨(51563/100000),(1792/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1889 (by decide +kernel) (by decide +kernel)

theorem cell1914 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(8619/10000),(163/250),64⟩ 15854040412068 Borcea.HighDrift.Light.Medium400.n1914 (by decide +kernel)

theorem r1914 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1914

theorem cell1915 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,32,(4217/5000),(719/1000),48⟩ 979143536272 Borcea.HighDrift.Light.Medium400.n1915 (by decide +kernel)

theorem r1915 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1915

theorem r1913 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1914 r1915 (by decide +kernel) (by decide +kernel)

theorem r1899 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1913 (by decide +kernel) (by decide +kernel)

theorem cell1926 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(2029/2500),(837/1000),32⟩ 14827604334010 Borcea.HighDrift.Light.Medium400.n1926 (by decide +kernel)

theorem r1926 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1926

theorem r1916 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1926 (by decide +kernel) (by decide +kernel)

theorem r1898 : DegreeReceipt 400 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1899 r1916 (by decide +kernel) (by decide +kernel)

theorem r1834 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (1792/3125) r1835 r1898 (by decide +kernel) (by decide +kernel)

theorem r1724 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r1725 r1834 (by decide +kernel) (by decide +kernel)

theorem r1666 : DegreeReceipt 400 ⟨⟨(51563/100000),(101/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) r1667 r1724 (by decide +kernel) (by decide +kernel)

theorem r6 : DegreeReceipt 400 ⟨⟨(2/5),(101/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (51563/100000) r7 r1666 (by decide +kernel) (by decide +kernel)

theorem r4 : DegreeReceipt 400 ⟨⟨(2/5),(101/160)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/2) (DegreeReceipt.known Band299.r5) r6 (by decide +kernel) (by decide +kernel)

theorem r1929 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (7501/10000) (by decide +kernel) (by decide +kernel))

theorem r1964 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (1629/2000) (by decide +kernel) (by decide +kernel))

theorem cell1966 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(1669/2000),(113/200),-1⟩ 18380900461114 Borcea.HighDrift.Light.Medium400.n1966 (by decide +kernel)

theorem r1966 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1966

theorem cell1967 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(1629/2000),(623/1000),-1⟩ 16392625547365 Borcea.HighDrift.Light.Medium400.n1967 (by decide +kernel)

theorem r1967 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1967

theorem r1965 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r1966 r1967 (by decide +kernel) (by decide +kernel)

theorem r1963 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/8) r1964 r1965 (by decide +kernel) (by decide +kernel)

theorem cell1968 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(7807/10000),(29/40),-1⟩ 17949815895391 Borcea.HighDrift.Light.Medium400.n1968 (by decide +kernel)

theorem r1968 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell1968

theorem r1962 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r1963 r1968 (by decide +kernel) (by decide +kernel)

theorem r1932 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1962 (by decide +kernel) (by decide +kernel)

theorem cell2001 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(4031/5000),(113/200),-1⟩ 15565163625919 Borcea.HighDrift.Light.Medium400.n2001 (by decide +kernel)

theorem r2001 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2001

end Borcea.MediumShape.Band400
