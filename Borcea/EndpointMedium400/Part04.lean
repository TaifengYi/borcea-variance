import Borcea.EndpointMedium400.Prices04
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part03

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem cell2002 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(7851/10000),(623/1000),-1⟩ 13939176685459 Borcea.HighDrift.Light.Medium400.n2002 (by decide +kernel)

theorem r2002 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2002

theorem r2000 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2001 r2002 (by decide +kernel) (by decide +kernel)

theorem cell2003 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(7501/10000),(29/40),-1⟩ 14615641093682 Borcea.HighDrift.Light.Medium400.n2003 (by decide +kernel)

theorem r2003 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2003

theorem r1999 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2000 r2003 (by decide +kernel) (by decide +kernel)

theorem r1969 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r1999 (by decide +kernel) (by decide +kernel)

theorem r1931 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (68907/100000) r1932 r1969 (by decide +kernel) (by decide +kernel)

theorem cell2036 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(1669/2000),(61/100),-1⟩ 15595707074302 Borcea.HighDrift.Light.Medium400.n2036 (by decide +kernel)

theorem r2036 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2036

theorem cell2037 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,26,(1629/2000),(673/1000),-1⟩ 944949138395 Borcea.HighDrift.Light.Medium400.n2037 (by decide +kernel)

theorem r2037 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2037

theorem r2035 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2036 r2037 (by decide +kernel) (by decide +kernel)

theorem cell2038 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(7851/10000),(673/1000),-1⟩ 13300067608780 Borcea.HighDrift.Light.Medium400.n2038 (by decide +kernel)

theorem r2038 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2038

theorem r2034 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (68907/100000) r2035 r2038 (by decide +kernel) (by decide +kernel)

theorem cell2039 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,27,(7501/10000),(783/1000),-1⟩ 834552472147 Borcea.HighDrift.Light.Medium400.n2039 (by decide +kernel)

theorem r2039 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2039

theorem r2033 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2034 r2039 (by decide +kernel) (by decide +kernel)

theorem r2005 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2033 (by decide +kernel) (by decide +kernel)

theorem cell2052 : Receipt ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(1629/2000),(719/1000),64⟩ 13092156895239 Borcea.HighDrift.Light.Medium400.n2052 (by decide +kernel)

theorem r2052 : DegreeReceipt 400 ⟨⟨(101/160),(68907/100000)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2052

theorem cell2053 : Receipt ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(7851/10000),(719/1000),64⟩ 9378347364396 Borcea.HighDrift.Light.Medium400.n2053 (by decide +kernel)

theorem r2053 : DegreeReceipt 400 ⟨⟨(68907/100000),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2053

theorem r2051 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (68907/100000) r2052 r2053 (by decide +kernel) (by decide +kernel)

theorem r2041 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2051 (by decide +kernel) (by decide +kernel)

theorem cell2060 : Receipt ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(7501/10000),(837/1000),48⟩ 10229263911114 Borcea.HighDrift.Light.Medium400.n2060 (by decide +kernel)

theorem r2060 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2060

theorem r2054 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2060 (by decide +kernel) (by decide +kernel)

theorem r2040 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2041 r2054 (by decide +kernel) (by decide +kernel)

theorem r2004 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r2005 r2040 (by decide +kernel) (by decide +kernel)

theorem r1930 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) r1931 r2004 (by decide +kernel) (by decide +kernel)

theorem r1928 : DegreeReceipt 400 ⟨⟨(101/160),(2334/3125)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/2) r1929 r1930 (by decide +kernel) (by decide +kernel)

theorem r2063 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨0,(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (909/1250) (by decide +kernel) (by decide +kernel))

theorem r2065 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (3601/5000) (by decide +kernel) (by decide +kernel))

theorem r2067 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (3541/5000) (by decide +kernel) (by decide +kernel))

theorem cell2068 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(30417/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(30417/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,24,(1383/2000),(74/125),0⟩ 1056119538318 Borcea.HighDrift.Light.Medium400.n2068 (by decide +kernel)

theorem r2068 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(30417/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2068

theorem r2066 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (30417/100000) r2067 r2068 (by decide +kernel) (by decide +kernel)

theorem r2064 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨0,(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (80469/100000) r2065 r2066 (by decide +kernel) (by decide +kernel)

theorem r2062 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨0,(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2063 r2064 (by decide +kernel) (by decide +kernel)

theorem r2112 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(9/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (7559/10000) (by decide +kernel) (by decide +kernel))

theorem cell2114 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,54,(486/625),(129/250),-1⟩ 13646701568912 Borcea.HighDrift.Light.Medium400.n2114 (by decide +kernel)

theorem r2114 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2114

theorem cell2115 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,27,(7559/10000),(569/1000),-1⟩ 989618309833 Borcea.HighDrift.Light.Medium400.n2115 (by decide +kernel)

theorem r2115 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2115

theorem r2113 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨(9/16),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2114 r2115 (by decide +kernel) (by decide +kernel)

theorem r2111 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (9/16) r2112 r2113 (by decide +kernel) (by decide +kernel)

theorem cell2117 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,55,(1873/2500),(129/250),-1⟩ 12291558253144 Borcea.HighDrift.Light.Medium400.n2117 (by decide +kernel)

theorem r2117 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2117

theorem cell2118 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,54,(909/1250),(569/1000),0⟩ 11039880626923 Borcea.HighDrift.Light.Medium400.n2118 (by decide +kernel)

theorem r2118 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2118

theorem r2116 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2117 r2118 (by decide +kernel) (by decide +kernel)

theorem r2110 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (80469/100000) r2111 r2116 (by decide +kernel) (by decide +kernel)

theorem cell2119 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,108,(1383/2000),(331/500),0⟩ 208902309993530 Borcea.HighDrift.Light.Medium400.n2119 (by decide +kernel)

theorem r2119 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2119

theorem r2109 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2110 r2119 (by decide +kernel) (by decide +kernel)

theorem r2071 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(5/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2109 (by decide +kernel) (by decide +kernel)

theorem cell2146 : Receipt ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,108,(7559/10000),(623/1000),-1⟩ 215520433376124 Borcea.HighDrift.Light.Medium400.n2146 (by decide +kernel)

theorem r2146 : DegreeReceipt 400 ⟨⟨(2334/3125),(80469/100000)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2146

theorem cell2147 : Receipt ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,55,(909/1250),(623/1000),-1⟩ 11481860892508 Borcea.HighDrift.Light.Medium400.n2147 (by decide +kernel)

theorem r2147 : DegreeReceipt 400 ⟨⟨(80469/100000),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2147

theorem r2145 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (80469/100000) r2146 r2147 (by decide +kernel) (by decide +kernel)

theorem cell2148 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,28,(1383/2000),(29/40),-1⟩ 646309463225 Borcea.HighDrift.Light.Medium400.n2148 (by decide +kernel)

theorem r2148 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2148

theorem r2144 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2145 r2148 (by decide +kernel) (by decide +kernel)

theorem r2120 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(5/8),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2144 (by decide +kernel) (by decide +kernel)

theorem r2070 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),(3/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/8) r2071 r2120 (by decide +kernel) (by decide +kernel)

theorem cell2161 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,109,(909/1250),(673/1000),-1⟩ 150475821441538 Borcea.HighDrift.Light.Medium400.n2161 (by decide +kernel)

theorem r2161 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2161

theorem r2151 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2161 (by decide +kernel) (by decide +kernel)

theorem cell2162 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,109,(1383/2000),(783/1000),-1⟩ 147915855095493 Borcea.HighDrift.Light.Medium400.n2162 (by decide +kernel)

theorem r2162 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2162

end Borcea.MediumShape.Band400
