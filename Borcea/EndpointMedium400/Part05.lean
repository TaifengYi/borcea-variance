import Borcea.EndpointMedium400.Prices05
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part04

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem r2150 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),(7/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2151 r2162 (by decide +kernel) (by decide +kernel)

theorem cell2168 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,64,(909/1250),(719/1000),96⟩ 7324712780001 Borcea.HighDrift.Light.Medium400.n2168 (by decide +kernel)

theorem r2168 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2168

theorem r2164 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2168 (by decide +kernel) (by decide +kernel)

theorem cell2171 : Receipt ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,32,(1383/2000),(837/1000),64⟩ 430888395229 Borcea.HighDrift.Light.Medium400.n2171 (by decide +kernel)

theorem r2171 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2171

theorem r2169 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2171 (by decide +kernel) (by decide +kernel)

theorem r2163 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(7/8),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2164 r2169 (by decide +kernel) (by decide +kernel)

theorem r2149 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(3/4),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/8) r2150 r2163 (by decide +kernel) (by decide +kernel)

theorem r2069 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨(1/2),1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/4) r2070 r2149 (by decide +kernel) (by decide +kernel)

theorem r2061 : DegreeReceipt 400 ⟨⟨(2334/3125),(69/80)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (1/2) r2062 r2069 (by decide +kernel) (by decide +kernel)

theorem r1927 : DegreeReceipt 400 ⟨⟨(101/160),(69/80)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (2334/3125) r1928 r2061 (by decide +kernel) (by decide +kernel)

theorem r3 : DegreeReceipt 400 ⟨⟨(2/5),(69/80)⟩,⟨0,1⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (101/160) r4 r1927 (by decide +kernel) (by decide +kernel)

theorem r2174 : DegreeReceipt 400 ⟨⟨(69/80),(53/40)⟩,⟨0,(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (2547/5000) (by decide +kernel) (by decide +kernel))

theorem r2178 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (3189/5000) (by decide +kernel) (by decide +kernel))

theorem r2181 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(7/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (6727/10000) (by decide +kernel) (by decide +kernel))

theorem cell2195 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,100,(6943/10000),(461/1000),0⟩ 205394659476512 Borcea.HighDrift.Light.Medium400.n2195 (by decide +kernel)

theorem r2195 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2195

theorem cell2196 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,50,(6727/10000),(509/1000),0⟩ 13107040332464 Borcea.HighDrift.Light.Medium400.n2196 (by decide +kernel)

theorem r2196 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2196

theorem r2194 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2195 r2196 (by decide +kernel) (by decide +kernel)

theorem r2182 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(7/16),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2194 (by decide +kernel) (by decide +kernel)

theorem r2180 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (7/16) r2181 r2182 (by decide +kernel) (by decide +kernel)

theorem cell2201 : Receipt ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,50,(3189/5000),(74/125),0⟩ 11303862182034 Borcea.HighDrift.Light.Medium400.n2201 (by decide +kernel)

theorem r2201 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2201

theorem r2197 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2201 (by decide +kernel) (by decide +kernel)

theorem r2179 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2180 r2197 (by decide +kernel) (by decide +kernel)

theorem r2177 : DegreeReceipt 400 ⟨⟨(69/80),(97813/100000)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/8) r2178 r2179 (by decide +kernel) (by decide +kernel)

theorem r2204 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (6231/10000) (by decide +kernel) (by decide +kernel))

theorem cell2233 : Receipt ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(1337/2000),(461/1000),0⟩ 10117435859647 Borcea.HighDrift.Light.Medium400.n2233 (by decide +kernel)

theorem r2233 : DegreeReceipt 400 ⟨⟨(97813/100000),(51797/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2233

theorem cell2234 : Receipt ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(3219/5000),(461/1000),0⟩ 9841860480133 Borcea.HighDrift.Light.Medium400.n2234 (by decide +kernel)

theorem r2234 : DegreeReceipt 400 ⟨⟨(51797/50000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2234

theorem r2232 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (51797/50000) r2233 r2234 (by decide +kernel) (by decide +kernel)

theorem cell2235 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,103,(6231/10000),(509/1000),0⟩ 166526748983020 Borcea.HighDrift.Light.Medium400.n2235 (by decide +kernel)

theorem r2235 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2235

theorem r2231 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2232 r2235 (by decide +kernel) (by decide +kernel)

theorem r2205 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2231 (by decide +kernel) (by decide +kernel)

theorem r2203 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/8) r2204 r2205 (by decide +kernel) (by decide +kernel)

theorem cell2246 : Receipt ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,51,(5897/10000),(74/125),0⟩ 9256045418205 Borcea.HighDrift.Light.Medium400.n2246 (by decide +kernel)

theorem r2246 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2246

theorem r2236 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2246 (by decide +kernel) (by decide +kernel)

theorem r2202 : DegreeReceipt 400 ⟨⟨(97813/100000),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2203 r2236 (by decide +kernel) (by decide +kernel)

theorem r2176 : DegreeReceipt 400 ⟨⟨(69/80),(35/32)⟩,⟨(1/4),(1/2)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (97813/100000) r2177 r2202 (by decide +kernel) (by decide +kernel)

theorem r2251 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(5/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (2893/5000) (by decide +kernel) (by decide +kernel))

theorem cell2269 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,91,(5981/10000),(2/5),0⟩ 172546880437419 Borcea.HighDrift.Light.Medium400.n2269 (by decide +kernel)

theorem r2269 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2269

theorem cell2270 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,46,(2893/5000),(441/1000),0⟩ 10118235817928 Borcea.HighDrift.Light.Medium400.n2270 (by decide +kernel)

theorem r2270 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2270

theorem r2268 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2269 r2270 (by decide +kernel) (by decide +kernel)

theorem r2252 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(5/16),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2268 (by decide +kernel) (by decide +kernel)

theorem r2250 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/16) r2251 r2252 (by decide +kernel) (by decide +kernel)

theorem cell2275 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,23,(5471/10000),(513/1000),0⟩ 580808570898 Borcea.HighDrift.Light.Medium400.n2275 (by decide +kernel)

theorem r2275 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2275

theorem r2271 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2275 (by decide +kernel) (by decide +kernel)

theorem r2249 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2250 r2271 (by decide +kernel) (by decide +kernel)

theorem cell2309 : Receipt ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,47,(577/1000),(2/5),0⟩ 9486133193324 Borcea.HighDrift.Light.Medium400.n2309 (by decide +kernel)

theorem r2309 : DegreeReceipt 400 ⟨⟨(60469/50000),(126719/100000)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2309

theorem cell2310 : Receipt ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,48,(1393/2500),(2/5),0⟩ 9540646100719 Borcea.HighDrift.Light.Medium400.n2310 (by decide +kernel)

theorem r2310 : DegreeReceipt 400 ⟨⟨(126719/100000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2310

theorem r2308 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (126719/100000) r2309 r2310 (by decide +kernel) (by decide +kernel)

theorem cell2311 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,47,(539/1000),(441/1000),0⟩ 9056205937011 Borcea.HighDrift.Light.Medium400.n2311 (by decide +kernel)

theorem r2311 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2311

theorem r2307 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2308 r2311 (by decide +kernel) (by decide +kernel)

theorem r2277 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2307 (by decide +kernel) (by decide +kernel)

theorem cell2316 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,24,(2547/5000),(513/1000),0⟩ 538622069748 Borcea.HighDrift.Light.Medium400.n2316 (by decide +kernel)

theorem r2316 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2316

theorem r2312 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2316 (by decide +kernel) (by decide +kernel)

theorem r2276 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2277 r2312 (by decide +kernel) (by decide +kernel)

theorem r2248 : DegreeReceipt 400 ⟨⟨(35/32),(53/40)⟩,⟨(1/4),(3/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (60469/50000) r2249 r2276 (by decide +kernel) (by decide +kernel)

theorem cell2367 : Receipt ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,52,(6203/10000),(461/1000),0⟩ 9646543692275 Borcea.HighDrift.Light.Medium400.n2367 (by decide +kernel)

theorem r2367 : DegreeReceipt 400 ⟨⟨(35/32),(115157/100000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2367

theorem cell2368 : Receipt ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(5981/10000),(461/1000),0⟩ 8505278392026 Borcea.HighDrift.Light.Medium400.n2368 (by decide +kernel)

theorem r2368 : DegreeReceipt 400 ⟨⟨(115157/100000),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2368

theorem r2366 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (115157/100000) r2367 r2368 (by decide +kernel) (by decide +kernel)

theorem cell2369 : Receipt ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,53,(2893/5000),(509/1000),0⟩ 7535137196231 Borcea.HighDrift.Light.Medium400.n2369 (by decide +kernel)

theorem r2369 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2369

theorem r2365 : DegreeReceipt 400 ⟨⟨(35/32),(60469/50000)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2366 r2369 (by decide +kernel) (by decide +kernel)

theorem cell2371 : Receipt ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨128,108,(1393/2500),(461/1000),0⟩ 104943955238279 Borcea.HighDrift.Light.Medium400.n2371 (by decide +kernel)

theorem r2371 : DegreeReceipt 400 ⟨⟨(60469/50000),(53/40)⟩,⟨(3/8),(1/2)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2371

end Borcea.MediumShape.Band400
