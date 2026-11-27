import Borcea.EndpointMedium400.Prices08
import Borcea.EndpointMediumDegreeReceipt
import Borcea.EndpointMediumLightBridge
import Borcea.EndpointMedium400.Part07
import Borcea.EndpointMediumReplay.M113Numbers
import Borcea.EndpointMediumReplay.M118Numbers
import Borcea.EndpointMediumReplay.M119Numbers

namespace Borcea.MediumShape.Band400

set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

theorem r2704 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨0,(1/8)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r2705 r2706 (by decide +kernel) (by decide +kernel)

theorem r2866 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (3969/10000) (by decide +kernel) (by decide +kernel))

theorem cell2869 : Receipt ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,19,(4101/10000),(283/1000),0⟩ 403552724512 Borcea.HighDrift.Light.Medium400.n2869 (by decide +kernel)

theorem r2869 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell2869

theorem r2872 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(4297/25000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (2087/5000) (by decide +kernel) (by decide +kernel))

theorem cell2874 : Receipt ⟨⟨(143/80),(46133/25000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(46133/25000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,36,(429/1000),(267/1000),0⟩ 9141455270795 Borcea.HighDrift.Light.Medium400.n2874 (by decide +kernel)

theorem r2874 : DegreeReceipt 400 ⟨⟨(143/80),(46133/25000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2874

theorem cell2875 : Receipt ⟨⟨(46133/25000),(190313/100000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(46133/25000),(190313/100000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,37,(2087/5000),(267/1000),0⟩ 9205262159971 Borcea.HighDrift.Light.Medium400.n2875 (by decide +kernel)

theorem r2875 : DegreeReceipt 400 ⟨⟨(46133/25000),(190313/100000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2875

theorem r2873 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (46133/25000) r2874 r2875 (by decide +kernel) (by decide +kernel)

theorem r2871 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (4297/25000) r2872 r2873 (by decide +kernel) (by decide +kernel)

theorem cell2876 : Receipt ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,37,(4101/10000),(283/1000),0⟩ 8203174479511 Borcea.HighDrift.Light.Medium400.n2876 (by decide +kernel)

theorem r2876 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2876

theorem r2870 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r2871 r2876 (by decide +kernel) (by decide +kernel)

theorem r2868 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r2869 r2870 (by decide +kernel) (by decide +kernel)

theorem cell2877 : Receipt ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,19,(3969/10000),(39/125),0⟩ 537684581046 Borcea.HighDrift.Light.Medium400.n2877 (by decide +kernel)

theorem r2877 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2877

theorem r2867 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2868 r2877 (by decide +kernel) (by decide +kernel)

theorem r2865 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/32) r2866 r2867 (by decide +kernel) (by decide +kernel)

theorem cell2880 : Receipt ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,20,(389/1000),(283/1000),0⟩ 427222179257 Borcea.HighDrift.Light.Medium400.n2880 (by decide +kernel)

theorem r2880 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell2880

theorem r2883 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (3959/10000) (by decide +kernel) (by decide +kernel))

theorem cell2885 : Receipt ⟨⟨(190313/100000),(98047/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(190313/100000),(98047/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,77,(254/625),(267/1000),0⟩ 131745552699346 Borcea.HighDrift.Light.Medium400.n2885 (by decide +kernel)

theorem r2885 : DegreeReceipt 400 ⟨⟨(190313/100000),(98047/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2885

theorem cell2886 : Receipt ⟨⟨(98047/50000),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(98047/50000),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,78,(3959/10000),(267/1000),0⟩ 132087985324627 Borcea.HighDrift.Light.Medium400.n2886 (by decide +kernel)

theorem r2886 : DegreeReceipt 400 ⟨⟨(98047/50000),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2886

theorem r2884 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (98047/50000) r2885 r2886 (by decide +kernel) (by decide +kernel)

theorem r2882 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (5/32) r2883 r2884 (by decide +kernel) (by decide +kernel)

theorem cell2887 : Receipt ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,39,(389/1000),(283/1000),0⟩ 8231632419654 Borcea.HighDrift.Light.Medium400.n2887 (by decide +kernel)

theorem r2887 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell2887

theorem r2881 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r2882 r2887 (by decide +kernel) (by decide +kernel)

theorem r2879 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r2880 r2881 (by decide +kernel) (by decide +kernel)

theorem cell2888 : Receipt ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,39,(1883/5000),(39/125),0⟩ 6705132200114 Borcea.HighDrift.Light.Medium400.n2888 (by decide +kernel)

theorem r2888 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2888

theorem r2878 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r2879 r2888 (by decide +kernel) (by decide +kernel)

theorem r2864 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (190313/100000) r2865 r2878 (by decide +kernel) (by decide +kernel)

theorem r2724 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r2864 (by decide +kernel) (by decide +kernel)

theorem cell2890 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(5/32)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(5/32)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨64,33,(3561/10000),(331/1000),0⟩ 9938666291632 Borcea.HighDrift.Light.Medium400.n2890 (by decide +kernel)

theorem r2890 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(5/32)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2890

theorem cell2891 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨128,78,(3561/10000),(363/1000),0⟩ 122541363377593 Borcea.HighDrift.Light.Medium400.n2891 (by decide +kernel)

theorem r2891 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell2891

theorem r2889 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/32) r2890 r2891 (by decide +kernel) (by decide +kernel)

theorem r2723 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r2724 r2889 (by decide +kernel) (by decide +kernel)

theorem cell3153 : Receipt ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,18,(3699/10000),(129/500),0⟩ 433366569973 HighDrift.Light.Medium299.n3153 (by decide +kernel)

theorem r3153 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell3153

theorem r3156 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known (Receipt.void _ (753/2000) (by decide +kernel) (by decide +kernel))

theorem cell3158 : Receipt ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨128,70,(753/2000),(61/250),0⟩ 153066969988937 HighDrift.Light.Medium299.n3158 (by decide +kernel)

theorem r3158 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3158

theorem cell3159 : Receipt ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ ⟨64,35,(753/2000),(61/250),0⟩ 7761216916158 HighDrift.Light.Medium299.n3159 (by decide +kernel)

theorem r3159 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3159

theorem r3157 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r3158 r3159 (by decide +kernel) (by decide +kernel)

theorem r3155 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (14063/100000) r3156 r3157 (by decide +kernel) (by decide +kernel)

theorem cell3160 : Receipt ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,35,(3699/10000),(129/500),0⟩ 7930309165479 HighDrift.Light.Medium299.n3160 (by decide +kernel)

theorem r3160 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3160

theorem r3154 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r3155 r3160 (by decide +kernel) (by decide +kernel)

theorem r3152 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r3153 r3154 (by decide +kernel) (by decide +kernel)

theorem cell3161 : Receipt ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,18,(1791/5000),(57/200),0⟩ 517209069872 HighDrift.Light.Medium299.n3161 (by decide +kernel)

theorem r3161 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3161

theorem r3151 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3152 r3161 (by decide +kernel) (by decide +kernel)

theorem cell3164 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,19,(1763/5000),(129/500),0⟩ 482250117670 HighDrift.Light.Medium299.n3164 (by decide +kernel)

theorem r3164 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell3164

theorem cell3168 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ ⟨128,67,(897/2500),(231/1000),0⟩ 150006614891313 HighDrift.Light.Medium299.n3168 (by decide +kernel)

theorem r3168 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3168

theorem cell3169 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ ⟨64,34,(897/2500),(231/1000),0⟩ 7706464592989 HighDrift.Light.Medium299.n3169 (by decide +kernel)

theorem r3169 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3169

theorem r3167 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .degree 450 r3168 r3169 (by decide +kernel) (by decide +kernel)

theorem cell3170 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,34,(1763/5000),(49/200),0⟩ 7620730510698 HighDrift.Light.Medium299.n3170 (by decide +kernel)

theorem r3170 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3170

theorem r3166 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .ratio (9479/50000) r3167 r3170 (by decide +kernel) (by decide +kernel)

theorem cell3171 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,75,(1763/5000),(129/500),0⟩ 121234662385027 HighDrift.Light.Medium299.n3171 (by decide +kernel)

theorem r3171 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3171

theorem r3165 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (14063/100000) r3166 r3171 (by decide +kernel) (by decide +kernel)

theorem r3163 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r3164 r3165 (by decide +kernel) (by decide +kernel)

theorem cell3172 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,19,(683/2000),(57/200),0⟩ 429103029902 HighDrift.Light.Medium299.n3172 (by decide +kernel)

theorem r3172 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3172

theorem r3162 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3163 r3172 (by decide +kernel) (by decide +kernel)

theorem r3150 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (106719/50000) r3151 r3162 (by decide +kernel) (by decide +kernel)

theorem cell3175 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,21,(1763/5000),(283/1000),0⟩ 345513238578 HighDrift.Light.Medium299.n3175 (by decide +kernel)

theorem r3175 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell3175

theorem cell3177 : Receipt ⟨⟨(323/160),(106719/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(106719/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,82,(3699/10000),(283/1000),0⟩ 118362553541551 HighDrift.Light.Medium299.n3177 (by decide +kernel)

theorem r3177 : DegreeReceipt 400 ⟨⟨(323/160),(106719/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3177

theorem cell3178 : Receipt ⟨⟨(106719/50000),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(106719/50000),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,43,(1763/5000),(283/1000),0⟩ 6324949278859 HighDrift.Light.Medium299.n3178 (by decide +kernel)

theorem r3178 : DegreeReceipt 400 ⟨⟨(106719/50000),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3178

theorem r3176 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (106719/50000) r3177 r3178 (by decide +kernel) (by decide +kernel)

theorem r3174 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r3175 r3176 (by decide +kernel) (by decide +kernel)

theorem cell3179 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,21,(683/2000),(39/125),0⟩ 302081315885 HighDrift.Light.Medium299.n3179 (by decide +kernel)

theorem r3179 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3179

theorem r3173 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3174 r3179 (by decide +kernel) (by decide +kernel)

theorem r3149 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (5/32) r3150 r3173 (by decide +kernel) (by decide +kernel)

theorem cell3180 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,21,(323/1000),(363/1000),0⟩ 293116471482 HighDrift.Light.Medium299.n3180 (by decide +kernel)

theorem r3180 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3180

theorem r3148 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r3149 r3180 (by decide +kernel) (by decide +kernel)

theorem r2892 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3148 (by decide +kernel) (by decide +kernel)

theorem r2722 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r2723 r2892 (by decide +kernel) (by decide +kernel)

theorem cell3273 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ ⟨32,23,(389/1000),(163/500),0⟩ 333978973263 HighDrift.Light.Medium299.n3273 (by decide +kernel)

theorem r3273 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ :=
  DegreeReceipt.known cell3273

theorem cell3276 : Receipt ⟨⟨(143/80),(190313/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(190313/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨128,84,(4101/10000),(61/200),0⟩ 128668424510437 HighDrift.Light.Medium299.n3276 (by decide +kernel)

theorem r3276 : DegreeReceipt 400 ⟨⟨(143/80),(190313/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3276

theorem cell3277 : Receipt ⟨⟨(190313/100000),(323/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(190313/100000),(323/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,44,(389/1000),(61/200),0⟩ 6631293046362 HighDrift.Light.Medium299.n3277 (by decide +kernel)

theorem r3277 : DegreeReceipt 400 ⟨⟨(190313/100000),(323/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3277

theorem r3275 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .radius (190313/100000) r3276 r3277 (by decide +kernel) (by decide +kernel)

theorem cell3278 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ ⟨64,47,(389/1000),(163/500),0⟩ 6100935716747 HighDrift.Light.Medium299.n3278 (by decide +kernel)

theorem r3278 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.known cell3278

theorem r3274 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ :=
  DegreeReceipt.join _ .second (7/32) r3275 r3278 (by decide +kernel) (by decide +kernel)

theorem r3272 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .angle (1/2) r3273 r3274 (by decide +kernel) (by decide +kernel)

theorem cell3279 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨32,23,(1883/5000),(9/25),0⟩ 339657366115 HighDrift.Light.Medium299.n3279 (by decide +kernel)

theorem r3279 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3279

theorem r3271 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (17/80) r3272 r3279 (by decide +kernel) (by decide +kernel)

theorem cell3280 : Receipt ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨16,12,(3561/10000),(419/1000),0⟩ 19231688231 HighDrift.Light.Medium299.n3280 (by decide +kernel)

theorem r3280 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3280

theorem r3270 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r3271 r3280 (by decide +kernel) (by decide +kernel)

theorem r3182 : DegreeReceipt 400 ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3270 (by decide +kernel) (by decide +kernel)

theorem cell3304 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ ⟨64,49,(683/2000),(9/25),0⟩ 5092834751384 HighDrift.Light.Medium299.n3304 (by decide +kernel)

theorem r3304 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3304

theorem r3282 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.trim _ 400 r3304 (by decide +kernel) (by decide +kernel)

theorem cell3305 : Receipt ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  counted_leaf ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ ⟨32,25,(323/1000),(419/1000),0⟩ 234688233478 HighDrift.Light.Medium299.n3305 (by decide +kernel)

theorem r3305 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.known cell3305

theorem r3281 : DegreeReceipt 400 ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .ratio (25833/100000) r3282 r3305 (by decide +kernel) (by decide +kernel)

theorem r3181 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .radius (323/160) r3182 r3281 (by decide +kernel) (by decide +kernel)

theorem r2721 : DegreeReceipt 400 ⟨⟨(143/80),(9/4)⟩,⟨(1/8),(1/4)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ :=
  DegreeReceipt.join _ .second (3/16) r2722 r3181 (by decide +kernel) (by decide +kernel)

end Borcea.MediumShape.Band400
