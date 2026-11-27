import Borcea.EndpointMedium299.Prices07
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part06
import Borcea.EndpointMedium400.Part03
import Borcea.EndpointMediumBand299B1

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem cell1905 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,64,(8751/10000),(163/250),32⟩ 24300066973335 Borcea.HighDrift.Light.Remaining299.n1905 (by decide +kernel)

theorem r1903 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell1904 cell1905 (by decide +kernel) (by decide +kernel)

theorem cell1906 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,128,(8619/10000),(163/250),48⟩ 352121067640461 Borcea.HighDrift.Light.Remaining299.n1906 (by decide +kernel)

theorem r1902 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) r1903 cell1906 (by decide +kernel) (by decide +kernel)

theorem cell1907 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,128,(8619/10000),(163/250),48⟩ 309140979389079 Borcea.HighDrift.Light.Remaining299.n1907 (by decide +kernel)

theorem r1901 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1902 cell1907 (by decide +kernel) (by decide +kernel)

theorem cell1910 : Receipt ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(30117/50000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,64,(4287/5000),(719/1000),32⟩ 25062814003381 Borcea.HighDrift.Light.Remaining299.n1910 (by decide +kernel)

theorem cell1911 : Receipt ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(30117/50000),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,64,(4217/5000),(719/1000),32⟩ 20457349932290 Borcea.HighDrift.Light.Remaining299.n1911 (by decide +kernel)

theorem r1909 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (30117/50000) cell1910 cell1911 (by decide +kernel) (by decide +kernel)

theorem cell1912 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,64,(4217/5000),(719/1000),48⟩ 17526437456801 Borcea.HighDrift.Light.Remaining299.n1912 (by decide +kernel)

theorem r1908 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1909 cell1912 (by decide +kernel) (by decide +kernel)

theorem r1900 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1901 r1908 (by decide +kernel) (by decide +kernel)

theorem r1913 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r1899 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r1900) r1913 (by decide +kernel) (by decide +kernel)

theorem cell1919 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨16,13,(2029/2500),(811/1000),-1⟩ 53100837782 Borcea.HighDrift.Light.Remaining299.n1919 (by decide +kernel)

theorem cell1921 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,53,(2029/2500),(811/1000),-1⟩ 24005633322563 Borcea.HighDrift.Light.Remaining299.n1921 (by decide +kernel)

theorem cell1922 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨32,26,(2029/2500),(811/1000),-1⟩ 1178921356699 Borcea.HighDrift.Light.Remaining299.n1922 (by decide +kernel)

theorem r1920 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell1921 cell1922 (by decide +kernel) (by decide +kernel)

theorem r1918 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1919 r1920 (by decide +kernel) (by decide +kernel)

theorem cell1924 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,128,(8267/10000),(39/50),32⟩ 288961710157592 Borcea.HighDrift.Light.Remaining299.n1924 (by decide +kernel)

theorem cell1925 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,124,(2029/2500),(837/1000),24⟩ 313210502445044 Borcea.HighDrift.Light.Remaining299.n1925 (by decide +kernel)

theorem r1923 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1924 cell1925 (by decide +kernel) (by decide +kernel)

theorem r1917 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) r1918 r1923 (by decide +kernel) (by decide +kernel)

theorem r1916 : Receipt ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r1917 Borcea.MediumShape.Band400.cell1926 (by decide +kernel) (by decide +kernel)

theorem r1898 : WindowCover (1/2) 399 ⟨⟨(1792/3125),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r1899 (WindowCover.known r1916) (by decide +kernel) (by decide +kernel)

theorem r1834 : WindowCover (1/2) 399 ⟨⟨(51563/100000),(101/160)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (1792/3125) r1835 r1898 (by decide +kernel) (by decide +kernel)

theorem r1724 : WindowCover (1/2) 399 ⟨⟨(51563/100000),(101/160)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (7/8) r1725 r1834 (by decide +kernel) (by decide +kernel)

theorem r1666 : WindowCover (1/2) 399 ⟨⟨(51563/100000),(101/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/4) r1667 r1724 (by decide +kernel) (by decide +kernel)

theorem r6 : WindowCover (1/2) 399 ⟨⟨(2/5),(101/160)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (51563/100000) r7 r1666 (by decide +kernel) (by decide +kernel)

theorem r4 : WindowCover (1/2) 399 ⟨⟨(2/5),(101/160)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (1/2) (WindowCover.known Borcea.MediumShape.Band299.r5) r6 (by decide +kernel) (by decide +kernel)

theorem r1929 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (7501/10000) (by decide +kernel) (by decide +kernel)

theorem r1935 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1629/2000) (by decide +kernel) (by decide +kernel)

theorem r1938 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(11/16)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (1669/2000) (by decide +kernel) (by decide +kernel)

theorem cell1941 : Receipt ⟨⟨(101/160),(2063/3125)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2063/3125)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,103,(2121/2500),(113/200),-1⟩ 451171930262811 Borcea.HighDrift.Light.Remaining299.n1941 (by decide +kernel)

theorem cell1942 : Receipt ⟨⟨(2063/3125),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2063/3125),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,104,(1669/2000),(113/200),-1⟩ 415412196666723 Borcea.HighDrift.Light.Remaining299.n1942 (by decide +kernel)

theorem r1940 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2063/3125) cell1941 cell1942 (by decide +kernel) (by decide +kernel)

theorem cell1943 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,104,(1669/2000),(113/200),-1⟩ 357960912210459 Borcea.HighDrift.Light.Remaining299.n1943 (by decide +kernel)

theorem r1939 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(11/16),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1940 cell1943 (by decide +kernel) (by decide +kernel)

theorem r1937 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (11/16) r1938 r1939 (by decide +kernel) (by decide +kernel)

theorem cell1946 : Receipt ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,103,(829/1000),(623/1000),-1⟩ 420234626339709 Borcea.HighDrift.Light.Remaining299.n1946 (by decide +kernel)

theorem cell1947 : Receipt ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,104,(1629/2000),(623/1000),-1⟩ 388030242052459 Borcea.HighDrift.Light.Remaining299.n1947 (by decide +kernel)

theorem r1945 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2063/3125) cell1946 cell1947 (by decide +kernel) (by decide +kernel)

theorem cell1948 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,52,(1629/2000),(623/1000),-1⟩ 22855864788968 Borcea.HighDrift.Light.Remaining299.n1948 (by decide +kernel)

theorem r1944 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1945 cell1948 (by decide +kernel) (by decide +kernel)

theorem r1936 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1937 r1944 (by decide +kernel) (by decide +kernel)

theorem r1934 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r1935 r1936 (by decide +kernel) (by decide +kernel)

theorem cell1950 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨32,26,(7807/10000),(29/40),-1⟩ 1175404769758 Borcea.HighDrift.Light.Remaining299.n1950 (by decide +kernel)

theorem r1954 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.void _ (7967/10000) (by decide +kernel) (by decide +kernel)

theorem cell1956 : Receipt ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2063/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,52,(8117/10000),(169/250),-1⟩ 28204817812395 Borcea.HighDrift.Light.Remaining299.n1956 (by decide +kernel)

theorem cell1957 : Receipt ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(2063/3125),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,52,(7967/10000),(169/250),-1⟩ 25843866252937 Borcea.HighDrift.Light.Remaining299.n1957 (by decide +kernel)

end Borcea.MediumShape.Full299
