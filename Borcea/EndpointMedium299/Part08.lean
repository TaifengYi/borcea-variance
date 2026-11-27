import Borcea.EndpointMedium299.Prices08
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part07

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r1955 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (2063/3125) cell1956 cell1957 (by decide +kernel) (by decide +kernel)

theorem r1953 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .second (5/8) r1954 r1955 (by decide +kernel) (by decide +kernel)

theorem cell1958 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨128,104,(7807/10000),(29/40),-1⟩ 395390129426138 Borcea.HighDrift.Light.Remaining299.n1958 (by decide +kernel)

theorem r1952 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r1953 cell1958 (by decide +kernel) (by decide +kernel)

theorem cell1960 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨64,52,(7967/10000),(169/250),-1⟩ 21537710704714 Borcea.HighDrift.Light.Remaining299.n1960 (by decide +kernel)

theorem cell1961 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨32,26,(7807/10000),(29/40),-1⟩ 1340370226035 Borcea.HighDrift.Light.Remaining299.n1961 (by decide +kernel)

theorem r1959 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) cell1960 cell1961 (by decide +kernel) (by decide +kernel)

theorem r1951 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 r1952 r1959 (by decide +kernel) (by decide +kernel)

theorem r1949 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1950 r1951 (by decide +kernel) (by decide +kernel)

theorem r1933 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r1934 r1949 (by decide +kernel) (by decide +kernel)

theorem r1962 : WindowCover (1/2) 399 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r1932 : WindowCover (1/2) 399 ⟨⟨(101/160),(68907/100000)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r1933) r1962 (by decide +kernel) (by decide +kernel)

theorem r1973 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (4031/5000) (by decide +kernel) (by decide +kernel)

theorem cell1976 : Receipt ⟨⟨(68907/100000),(35899/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(35899/50000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,105,(1641/2000),(113/200),-1⟩ 385383208498493 Borcea.HighDrift.Light.Remaining299.n1976 (by decide +kernel)

theorem cell1978 : Receipt ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,53,(409/500),(267/500),-1⟩ 21361300011400 Borcea.HighDrift.Light.Remaining299.n1978 (by decide +kernel)

theorem cell1979 : Receipt ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,53,(4031/5000),(113/200),-1⟩ 20820465835399 Borcea.HighDrift.Light.Remaining299.n1979 (by decide +kernel)

theorem r1977 : Receipt ⟨⟨(35899/50000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell1978 cell1979 (by decide +kernel) (by decide +kernel)

theorem r1975 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35899/50000) cell1976 r1977 (by decide +kernel) (by decide +kernel)

theorem cell1980 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,106,(4031/5000),(113/200),-1⟩ 304440791373980 Borcea.HighDrift.Light.Remaining299.n1980 (by decide +kernel)

theorem r1974 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1975 cell1980 (by decide +kernel) (by decide +kernel)

theorem r1972 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r1973 r1974 (by decide +kernel) (by decide +kernel)

theorem cell1983 : Receipt ⟨⟨(68907/100000),(35899/50000)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(35899/50000)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,105,(3999/5000),(623/1000),-1⟩ 361888492069926 Borcea.HighDrift.Light.Remaining299.n1983 (by decide +kernel)

theorem cell1984 : Receipt ⟨⟨(35899/50000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35899/50000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,106,(7851/10000),(623/1000),-1⟩ 340795528451725 Borcea.HighDrift.Light.Remaining299.n1984 (by decide +kernel)

theorem r1982 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35899/50000) cell1983 cell1984 (by decide +kernel) (by decide +kernel)

theorem cell1985 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,106,(7851/10000),(623/1000),-1⟩ 280447164895662 Borcea.HighDrift.Light.Remaining299.n1985 (by decide +kernel)

theorem r1981 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1982 cell1985 (by decide +kernel) (by decide +kernel)

theorem r1971 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r1972 r1981 (by decide +kernel) (by decide +kernel)

theorem r1988 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(9/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (7501/10000) (by decide +kernel) (by decide +kernel)

theorem cell1991 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ ⟨32,26,(7501/10000),(331/500),0⟩ 1043196906937 Borcea.HighDrift.Light.Remaining299.n1991 (by decide +kernel)

theorem cell1993 : Receipt ⟨⟨(68907/100000),(35899/50000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(35899/50000)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,52,(7653/10000),(331/500),0⟩ 27858687525806 Borcea.HighDrift.Light.Remaining299.n1993 (by decide +kernel)

theorem cell1994 : Receipt ⟨⟨(35899/50000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(35899/50000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,53,(7501/10000),(331/500),-1⟩ 26412133430197 Borcea.HighDrift.Light.Remaining299.n1994 (by decide +kernel)

theorem r1992 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .radius (35899/50000) cell1993 cell1994 (by decide +kernel) (by decide +kernel)

theorem r1990 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell1991 r1992 (by decide +kernel) (by decide +kernel)

theorem cell1995 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,53,(7501/10000),(331/500),-1⟩ 21400409839688 Borcea.HighDrift.Light.Remaining299.n1995 (by decide +kernel)

theorem r1989 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(9/16),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r1990 cell1995 (by decide +kernel) (by decide +kernel)

theorem r1987 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (9/16) r1988 r1989 (by decide +kernel) (by decide +kernel)

theorem cell1997 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,106,(7501/10000),(29/40),-1⟩ 358530880138351 Borcea.HighDrift.Light.Remaining299.n1997 (by decide +kernel)

theorem cell1998 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,53,(7501/10000),(29/40),-1⟩ 15863470415753 Borcea.HighDrift.Light.Remaining299.n1998 (by decide +kernel)

theorem r1996 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell1997 cell1998 (by decide +kernel) (by decide +kernel)

theorem r1986 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (5/8) r1987 r1996 (by decide +kernel) (by decide +kernel)

theorem r1970 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r1971 r1986 (by decide +kernel) (by decide +kernel)

theorem r1999 : WindowCover (1/2) 399 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r1969 : WindowCover (1/2) 399 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r1970) r1999 (by decide +kernel) (by decide +kernel)

theorem r1931 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .radius (68907/100000) r1932 r1969 (by decide +kernel) (by decide +kernel)

theorem cell2012 : Receipt ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(9479/50000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,103,(8591/10000),(72/125),-1⟩ 381482670606012 Borcea.HighDrift.Light.Remaining299.n2012 (by decide +kernel)

theorem cell2013 : Receipt ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,52,(2121/2500),(61/100),-1⟩ 23951017773533 Borcea.HighDrift.Light.Remaining299.n2013 (by decide +kernel)

theorem r2011 : Receipt ⟨⟨(101/160),(2063/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (9479/50000) cell2012 cell2013 (by decide +kernel) (by decide +kernel)

theorem cell2014 : Receipt ⟨⟨(2063/3125),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2063/3125),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,104,(1669/2000),(61/100),-1⟩ 353087231381868 Borcea.HighDrift.Light.Remaining299.n2014 (by decide +kernel)

theorem r2010 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (2063/3125) r2011 cell2014 (by decide +kernel) (by decide +kernel)

theorem cell2015 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,104,(1629/2000),(673/1000),-1⟩ 357549156476791 Borcea.HighDrift.Light.Remaining299.n2015 (by decide +kernel)

end Borcea.MediumShape.Full299
