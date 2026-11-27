import Borcea.EndpointMedium299.Prices09
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMediumWindowCover
import Borcea.EndpointMedium299.Part08
import Borcea.EndpointMedium400.Part04

namespace Borcea.MediumShape.Full299

set_option maxRecDepth 100000

theorem r2009 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2010 cell2015 (by decide +kernel) (by decide +kernel)

theorem cell2017 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨128,104,(1669/2000),(61/100),-1⟩ 303932633295804 Borcea.HighDrift.Light.Remaining299.n2017 (by decide +kernel)

theorem cell2018 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,52,(1629/2000),(673/1000),-1⟩ 16844516370136 Borcea.HighDrift.Light.Remaining299.n2018 (by decide +kernel)

theorem r2016 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2017 cell2018 (by decide +kernel) (by decide +kernel)

theorem r2008 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2009 r2016 (by decide +kernel) (by decide +kernel)

theorem cell2020 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ ⟨16,13,(7807/10000),(783/1000),-1⟩ 58407867957 Borcea.HighDrift.Light.Remaining299.n2020 (by decide +kernel)

theorem cell2022 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ ⟨64,52,(7807/10000),(783/1000),-1⟩ 22464063353569 Borcea.HighDrift.Light.Remaining299.n2022 (by decide +kernel)

theorem cell2023 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ ⟨32,26,(7807/10000),(783/1000),-1⟩ 1110613181571 Borcea.HighDrift.Light.Remaining299.n2023 (by decide +kernel)

theorem r2021 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ :=
  Receipt.join _ .degree 350 cell2022 cell2023 (by decide +kernel) (by decide +kernel)

theorem r2019 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .angle (1/2) cell2020 r2021 (by decide +kernel) (by decide +kernel)

theorem r2007 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2008 r2019 (by decide +kernel) (by decide +kernel)

theorem cell2028 : Receipt ⟨⟨(68907/100000),(35899/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(35899/50000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,105,(1641/2000),(61/100),-1⟩ 302929044068717 Borcea.HighDrift.Light.Remaining299.n2028 (by decide +kernel)

theorem cell2029 : Receipt ⟨⟨(35899/50000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35899/50000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,53,(4031/5000),(61/100),-1⟩ 18057847305206 Borcea.HighDrift.Light.Remaining299.n2029 (by decide +kernel)

theorem r2027 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (35899/50000) cell2028 cell2029 (by decide +kernel) (by decide +kernel)

theorem cell2030 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,53,(4031/5000),(61/100),-1⟩ 15228796775330 Borcea.HighDrift.Light.Remaining299.n2030 (by decide +kernel)

theorem r2026 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 r2027 cell2030 (by decide +kernel) (by decide +kernel)

theorem cell2031 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,106,(7851/10000),(673/1000),-1⟩ 253587333235562 Borcea.HighDrift.Light.Remaining299.n2031 (by decide +kernel)

theorem r2025 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2026 cell2031 (by decide +kernel) (by decide +kernel)

theorem cell2032 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,53,(7501/10000),(783/1000),-1⟩ 14768517674319 Borcea.HighDrift.Light.Remaining299.n2032 (by decide +kernel)

theorem r2024 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2025 cell2032 (by decide +kernel) (by decide +kernel)

theorem r2006 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (68907/100000) r2007 r2024 (by decide +kernel) (by decide +kernel)

theorem r2033 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2005 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2006) r2033 (by decide +kernel) (by decide +kernel)

theorem cell2045 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨128,128,(1669/2000),(163/250),48⟩ 307781042160625 Borcea.HighDrift.Light.Remaining299.n2045 (by decide +kernel)

theorem cell2046 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ ⟨64,64,(1669/2000),(163/250),64⟩ 14929841563877 Borcea.HighDrift.Light.Remaining299.n2046 (by decide +kernel)

theorem r2044 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 350 cell2045 cell2046 (by decide +kernel) (by decide +kernel)

theorem cell2047 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,128,(1629/2000),(719/1000),48⟩ 251254199398455 Borcea.HighDrift.Light.Remaining299.n2047 (by decide +kernel)

theorem r2043 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) r2044 cell2047 (by decide +kernel) (by decide +kernel)

theorem cell2049 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,128,(4031/5000),(163/250),64⟩ 221872959468902 Borcea.HighDrift.Light.Remaining299.n2049 (by decide +kernel)

theorem cell2050 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,64,(7851/10000),(719/1000),48⟩ 12202062489455 Borcea.HighDrift.Light.Remaining299.n2050 (by decide +kernel)

theorem r2048 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (17/80) cell2049 cell2050 (by decide +kernel) (by decide +kernel)

theorem r2042 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (68907/100000) r2043 r2048 (by decide +kernel) (by decide +kernel)

theorem r2051 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  WindowCover.above _ (by decide +kernel)

theorem r2041 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .degree 400 (WindowCover.known r2042) r2051 (by decide +kernel) (by decide +kernel)

theorem cell2057 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),(15/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨64,54,(7807/10000),(811/1000),-1⟩ 15382630091397 Borcea.HighDrift.Light.Remaining299.n2057 (by decide +kernel)

theorem cell2058 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,126,(7807/10000),(837/1000),32⟩ 262631877332704 Borcea.HighDrift.Light.Remaining299.n2058 (by decide +kernel)

theorem r2056 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .second (15/16) cell2057 cell2058 (by decide +kernel) (by decide +kernel)

theorem cell2059 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,127,(7501/10000),(837/1000),32⟩ 212517375961835 Borcea.HighDrift.Light.Remaining299.n2059 (by decide +kernel)

theorem r2055 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (68907/100000) r2056 cell2059 (by decide +kernel) (by decide +kernel)

theorem r2054 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .degree 400 r2055 Borcea.MediumShape.Band400.cell2060 (by decide +kernel) (by decide +kernel)

theorem r2040 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .ratio (25833/100000) r2041 (WindowCover.known r2054) (by decide +kernel) (by decide +kernel)

theorem r2004 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (7/8) r2005 r2040 (by decide +kernel) (by decide +kernel)

theorem r1930 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (3/4) r1931 r2004 (by decide +kernel) (by decide +kernel)

theorem r1928 : WindowCover (1/2) 399 ⟨⟨(101/160),(2334/3125)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  WindowCover.join _ .second (1/2) (WindowCover.known r1929) r1930 (by decide +kernel) (by decide +kernel)

theorem r2063 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (909/1250) (by decide +kernel) (by decide +kernel)

theorem r2065 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3601/5000) (by decide +kernel) (by decide +kernel)

theorem r2067 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (3541/5000) (by decide +kernel) (by decide +kernel)

theorem r2066 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (30417/100000) r2067 Borcea.MediumShape.Band400.cell2068 (by decide +kernel) (by decide +kernel)

theorem r2064 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (80469/100000) r2065 r2066 (by decide +kernel) (by decide +kernel)

theorem r2062 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .ratio (25833/100000) r2063 r2064 (by decide +kernel) (by decide +kernel)

theorem r2075 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (7559/10000) (by decide +kernel) (by decide +kernel)

theorem r2078 : Receipt ⟨⟨(2334/3125),(77579/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.void _ (7919/10000) (by decide +kernel) (by decide +kernel)

theorem cell2079 : Receipt ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(77579/100000),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ ⟨128,108,(486/625),(129/250),-1⟩ 323256064111111 Borcea.HighDrift.Light.Remaining299.n2079 (by decide +kernel)

theorem r2077 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ :=
  Receipt.join _ .radius (77579/100000) r2078 cell2079 (by decide +kernel) (by decide +kernel)

theorem cell2082 : Receipt ⟨⟨(2334/3125),(77579/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(77579/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ ⟨64,53,(1541/2000),(569/1000),0⟩ 22501626223825 Borcea.HighDrift.Light.Remaining299.n2082 (by decide +kernel)

end Borcea.MediumShape.Full299
