import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.Medium299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3288 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (3699/10000)

private theorem p3288k8 : fixed f3288 32 8=136050854192 :=
  step (rfl : fixed f3288 32 0=0) (by decide +kernel : part f3288 32 0 8=136050854192)

private theorem p3288k16 : fixed f3288 32 16=321177834389 :=
  step p3288k8 (by decide +kernel : part f3288 32 8 8=185126980197)

private theorem p3288k23 : fixed f3288 32 23=442171300982 :=
  step p3288k16 (by decide +kernel : part f3288 32 16 7=120993466593)

theorem n3288 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,(1/2)⟩⟩ (3699/10000)) 32 23=442171300982 := p3288k23

private def f3292 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(20313/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (753/2000)

private theorem p3292k8 : fixed f3292 128 8=379627659028 :=
  step (rfl : fixed f3292 128 0=0) (by decide +kernel : part f3292 128 0 8=379627659028)

private theorem p3292k16 : fixed f3292 128 16=4753596064200 :=
  step p3292k8 (by decide +kernel : part f3292 128 8 8=4373968405172)

private theorem p3292k24 : fixed f3292 128 24=16634448213558 :=
  step p3292k16 (by decide +kernel : part f3292 128 16 8=11880852149358)

private theorem p3292k32 : fixed f3292 128 32=34096566686692 :=
  step p3292k24 (by decide +kernel : part f3292 128 24 8=17462118473134)

private theorem p3292k40 : fixed f3292 128 40=53887229608081 :=
  step p3292k32 (by decide +kernel : part f3292 128 32 8=19790662921389)

private theorem p3292k48 : fixed f3292 128 48=76541579786353 :=
  step p3292k40 (by decide +kernel : part f3292 128 40 8=22654350178272)

private theorem p3292k56 : fixed f3292 128 56=111212865902627 :=
  step p3292k48 (by decide +kernel : part f3292 128 48 8=34671286116274)

private theorem p3292k64 : fixed f3292 128 64=147840478123769 :=
  step p3292k56 (by decide +kernel : part f3292 128 56 8=36627612221142)

private theorem p3292k72 : fixed f3292 128 72=159436656243139 :=
  step p3292k64 (by decide +kernel : part f3292 128 64 8=11596178119370)

private theorem p3292k80 : fixed f3292 128 80=161672816585419 :=
  step p3292k72 (by decide +kernel : part f3292 128 72 8=2236160342280)

private theorem p3292k87 : fixed f3292 128 87=162698320638157 :=
  step p3292k80 (by decide +kernel : part f3292 128 80 7=1025504052738)

theorem n3292 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(20313/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (753/2000)) 128 87=162698320638157 := p3292k87

private def f3293 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(20313/100000),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (753/2000)

private theorem p3293k8 : fixed f3293 64 8=298945882412 :=
  step (rfl : fixed f3293 64 0=0) (by decide +kernel : part f3293 64 0 8=298945882412)

private theorem p3293k16 : fixed f3293 64 16=2065676633299 :=
  step p3293k8 (by decide +kernel : part f3293 64 8 8=1766730750887)

private theorem p3293k24 : fixed f3293 64 24=4455432318313 :=
  step p3293k16 (by decide +kernel : part f3293 64 16 8=2389755685014)

private theorem p3293k32 : fixed f3293 64 32=8399960127845 :=
  step p3293k24 (by decide +kernel : part f3293 64 24 8=3944527809532)

private theorem p3293k40 : fixed f3293 64 40=9082082894291 :=
  step p3293k32 (by decide +kernel : part f3293 64 32 8=682122766446)

private theorem p3293k45 : fixed f3293 64 45=9149345903090 :=
  step p3293k40 (by decide +kernel : part f3293 64 40 5=67263008799)

theorem n3293 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(20313/100000),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (753/2000)) 64 45=9149345903090 := p3293k45

private def f3294 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (753/2000)

private theorem p3294k8 : fixed f3294 64 8=298616619305 :=
  step (rfl : fixed f3294 64 0=0) (by decide +kernel : part f3294 64 0 8=298616619305)

private theorem p3294k16 : fixed f3294 64 16=2057872639353 :=
  step p3294k8 (by decide +kernel : part f3294 64 8 8=1759256020048)

private theorem p3294k24 : fixed f3294 64 24=4426896022151 :=
  step p3294k16 (by decide +kernel : part f3294 64 16 8=2369023382798)

private theorem p3294k32 : fixed f3294 64 32=8327255879622 :=
  step p3294k24 (by decide +kernel : part f3294 64 24 8=3900359857471)

private theorem p3294k40 : fixed f3294 64 40=8996357850200 :=
  step p3294k32 (by decide +kernel : part f3294 64 32 8=669101970578)

private theorem p3294k45 : fixed f3294 64 45=9061686254462 :=
  step p3294k40 (by decide +kernel : part f3294 64 40 5=65328404262)

theorem n3294 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(9479/50000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (753/2000)) 64 45=9061686254462 := p3294k45

private def f3295 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (3699/10000)

private theorem p3295k8 : fixed f3295 64 8=293529228355 :=
  step (rfl : fixed f3295 64 0=0) (by decide +kernel : part f3295 64 0 8=293529228355)

private theorem p3295k16 : fixed f3295 64 16=1908696112689 :=
  step p3295k8 (by decide +kernel : part f3295 64 8 8=1615166884334)

private theorem p3295k24 : fixed f3295 64 24=3691598176852 :=
  step p3295k16 (by decide +kernel : part f3295 64 16 8=1782902064163)

private theorem p3295k32 : fixed f3295 64 32=6614994694196 :=
  step p3295k24 (by decide +kernel : part f3295 64 24 8=2923396517344)

private theorem p3295k40 : fixed f3295 64 40=7684548947146 :=
  step p3295k32 (by decide +kernel : part f3295 64 32 8=1069554252950)

private theorem p3295k45 : fixed f3295 64 45=7816855361287 :=
  step p3295k40 (by decide +kernel : part f3295 64 40 5=132306414141)

theorem n3295 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(3/16),(7/32)⟩,⟨(9479/50000),(17/80)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (3699/10000)) 64 45=7816855361287 := p3295k45

private def f3296 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1763/5000)

private theorem p3296k8 : fixed f3296 128 8=376112880657 :=
  step (rfl : fixed f3296 128 0=0) (by decide +kernel : part f3296 128 0 8=376112880657)

private theorem p3296k16 : fixed f3296 128 16=4574805175050 :=
  step p3296k8 (by decide +kernel : part f3296 128 8 8=4198692294393)

private theorem p3296k24 : fixed f3296 128 24=15357172331471 :=
  step p3296k16 (by decide +kernel : part f3296 128 16 8=10782367156421)

private theorem p3296k32 : fixed f3296 128 32=30077179321172 :=
  step p3296k24 (by decide +kernel : part f3296 128 24 8=14720006989701)

private theorem p3296k40 : fixed f3296 128 40=45513782947923 :=
  step p3296k32 (by decide +kernel : part f3296 128 32 8=15436603626751)

private theorem p3296k48 : fixed f3296 128 48=62141649755987 :=
  step p3296k40 (by decide +kernel : part f3296 128 40 8=16627866808064)

private theorem p3296k56 : fixed f3296 128 56=87223677898014 :=
  step p3296k48 (by decide +kernel : part f3296 128 48 8=25082028142027)

private theorem p3296k64 : fixed f3296 128 64=114230310738598 :=
  step p3296k56 (by decide +kernel : part f3296 128 56 8=27006632840584)

private theorem p3296k72 : fixed f3296 128 72=121778491851103 :=
  step p3296k64 (by decide +kernel : part f3296 128 64 8=7548181112505)

private theorem p3296k80 : fixed f3296 128 80=122948364914104 :=
  step p3296k72 (by decide +kernel : part f3296 128 72 8=1169873063001)

private theorem p3296k88 : fixed f3296 128 88=123552026727043 :=
  step p3296k80 (by decide +kernel : part f3296 128 80 8=603661812939)

private theorem p3296k92 : fixed f3296 128 92=123857258159638 :=
  step p3296k88 (by decide +kernel : part f3296 128 88 4=305231432595)

theorem n3296 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1763/5000)) 128 92=123857258159638 := p3296k92

private def f3297 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1763/5000)

private theorem p3297k8 : fixed f3297 128 8=374493005829 :=
  step (rfl : fixed f3297 128 0=0) (by decide +kernel : part f3297 128 0 8=374493005829)

private theorem p3297k16 : fixed f3297 128 16=4494764801445 :=
  step p3297k8 (by decide +kernel : part f3297 128 8 8=4120271795616)

private theorem p3297k24 : fixed f3297 128 24=14805097886716 :=
  step p3297k16 (by decide +kernel : part f3297 128 16 8=10310333085271)

private theorem p3297k32 : fixed f3297 128 32=28404472136459 :=
  step p3297k24 (by decide +kernel : part f3297 128 24 8=13599374249743)

private theorem p3297k40 : fixed f3297 128 40=42147877993356 :=
  step p3297k32 (by decide +kernel : part f3297 128 32 8=13743405856897)

private theorem p3297k48 : fixed f3297 128 48=56503266935964 :=
  step p3297k40 (by decide +kernel : part f3297 128 40 8=14355388942608)

private theorem p3297k56 : fixed f3297 128 56=77895316344266 :=
  step p3297k48 (by decide +kernel : part f3297 128 48 8=21392049408302)

private theorem p3297k64 : fixed f3297 128 64=100437067162670 :=
  step p3297k56 (by decide +kernel : part f3297 128 56 8=22541750818404)

private theorem p3297k72 : fixed f3297 128 72=106205745311162 :=
  step p3297k64 (by decide +kernel : part f3297 128 64 8=5768678148492)

private theorem p3297k80 : fixed f3297 128 80=107007660289196 :=
  step p3297k72 (by decide +kernel : part f3297 128 72 8=801914978034)

private theorem p3297k88 : fixed f3297 128 88=107400590927153 :=
  step p3297k80 (by decide +kernel : part f3297 128 80 8=392930637957)

private theorem p3297k92 : fixed f3297 128 92=107597417698544 :=
  step p3297k88 (by decide +kernel : part f3297 128 88 4=196826771391)

theorem n3297 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1763/5000)) 128 92=107597417698544 := p3297k92

private def f3298 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(7/32)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (683/2000)

private theorem p3298k8 : fixed f3298 32 8=117261753461 :=
  step (rfl : fixed f3298 32 0=0) (by decide +kernel : part f3298 32 0 8=117261753461)

private theorem p3298k16 : fixed f3298 32 16=316355108442 :=
  step p3298k8 (by decide +kernel : part f3298 32 8 8=199093354981)

private theorem p3298k23 : fixed f3298 32 23=461089211271 :=
  step p3298k16 (by decide +kernel : part f3298 32 16 7=144734102829)

theorem n3298 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(7/32)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (683/2000)) 32 23=461089211271 := p3298k23

private def f3301 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1763/5000)

private theorem p3301k8 : fixed f3301 128 8=374612179561 :=
  step (rfl : fixed f3301 128 0=0) (by decide +kernel : part f3301 128 0 8=374612179561)

private theorem p3301k16 : fixed f3301 128 16=4500632276579 :=
  step p3301k8 (by decide +kernel : part f3301 128 8 8=4126020097018)

private theorem p3301k24 : fixed f3301 128 24=14845165273834 :=
  step p3301k16 (by decide +kernel : part f3301 128 16 8=10344532997255)

private theorem p3301k32 : fixed f3301 128 32=28524344059522 :=
  step p3301k24 (by decide +kernel : part f3301 128 24 8=13679178785688)

private theorem p3301k40 : fixed f3301 128 40=42386378401998 :=
  step p3301k32 (by decide +kernel : part f3301 128 32 8=13862034342476)

private theorem p3301k48 : fixed f3301 128 48=56898716259449 :=
  step p3301k40 (by decide +kernel : part f3301 128 40 8=14512337857451)

private theorem p3301k56 : fixed f3301 128 56=78544123331775 :=
  step p3301k48 (by decide +kernel : part f3301 128 48 8=21645407072326)

private theorem p3301k64 : fixed f3301 128 64=101388934803626 :=
  step p3301k56 (by decide +kernel : part f3301 128 56 8=22844811471851)

private theorem p3301k72 : fixed f3301 128 72=107273345586384 :=
  step p3301k64 (by decide +kernel : part f3301 128 64 8=5884410782758)

private theorem p3301k80 : fixed f3301 128 80=108097964239092 :=
  step p3301k72 (by decide +kernel : part f3301 128 72 8=824618652708)

private theorem p3301k88 : fixed f3301 128 88=108503568570150 :=
  step p3301k80 (by decide +kernel : part f3301 128 80 8=405604331058)

private theorem p3301k96 : fixed f3301 128 96=108953803497609 :=
  step p3301k88 (by decide +kernel : part f3301 128 88 8=450234927459)

private theorem p3301k98 : fixed f3301 128 98=109111758413784 :=
  step p3301k96 (by decide +kernel : part f3301 128 96 2=157954916175)

theorem n3301 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨299,350⟩,⟨0,1⟩⟩ (1763/5000)) 128 98=109111758413784 := p3301k98

private def f3302 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1763/5000)

private theorem p3302k8 : fixed f3302 32 8=112596984231 :=
  step (rfl : fixed f3302 32 0=0) (by decide +kernel : part f3302 32 0 8=112596984231)

private theorem p3302k16 : fixed f3302 32 16=368800350433 :=
  step p3302k8 (by decide +kernel : part f3302 32 8 8=256203366202)

private theorem p3302k24 : fixed f3302 32 24=391162787422 :=
  step p3302k16 (by decide +kernel : part f3302 32 16 8=22362436989)

private theorem p3302k25 : fixed f3302 32 25=392299573555 :=
  step p3302k24 (by decide +kernel : part f3302 32 24 1=1136786133)

theorem n3302 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (1763/5000)) 32 25=392299573555 := p3302k25

private def f3303 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (683/2000)

private theorem p3303k8 : fixed f3303 32 8=96350762609 :=
  step (rfl : fixed f3303 32 0=0) (by decide +kernel : part f3303 32 0 8=96350762609)

private theorem p3303k16 : fixed f3303 32 16=202733079630 :=
  step p3303k8 (by decide +kernel : part f3303 32 8 8=106382317021)

private theorem p3303k24 : fixed f3303 32 24=265643569404 :=
  step p3303k16 (by decide +kernel : part f3303 32 16 8=62910489774)

private theorem p3303k25 : fixed f3303 32 25=270255683232 :=
  step p3303k24 (by decide +kernel : part f3303 32 24 1=4612113828)

theorem n3303 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(7/32),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,400⟩,⟨0,1⟩⟩ (683/2000)) 32 25=270255683232 := p3303k25

private def f3304 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (683/2000)

private theorem p3304k8 : fixed f3304 64 8=277009471274 :=
  step (rfl : fixed f3304 64 0=0) (by decide +kernel : part f3304 64 0 8=277009471274)

private theorem p3304k16 : fixed f3304 64 16=1598648024268 :=
  step p3304k8 (by decide +kernel : part f3304 64 8 8=1321638552994)

private theorem p3304k24 : fixed f3304 64 24=2913861441238 :=
  step p3304k16 (by decide +kernel : part f3304 64 16 8=1315213416970)

private theorem p3304k32 : fixed f3304 64 32=4847292196035 :=
  step p3304k24 (by decide +kernel : part f3304 64 24 8=1933430754797)

private theorem p3304k40 : fixed f3304 64 40=5067651171800 :=
  step p3304k32 (by decide +kernel : part f3304 64 32 8=220358975765)

private theorem p3304k48 : fixed f3304 64 48=5088871047659 :=
  step p3304k40 (by decide +kernel : part f3304 64 40 8=21219875859)

private theorem p3304k49 : fixed f3304 64 49=5092834751384 :=
  step p3304k48 (by decide +kernel : part f3304 64 48 1=3963703725)

theorem n3304 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (683/2000)) 64 49=5092834751384 := p3304k49

private def f3305 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)

private theorem p3305k8 : fixed f3305 32 8=88447902931 :=
  step (rfl : fixed f3305 32 0=0) (by decide +kernel : part f3305 32 0 8=88447902931)

private theorem p3305k16 : fixed f3305 32 16=141220492086 :=
  step p3305k8 (by decide +kernel : part f3305 32 8 8=52772589155)

private theorem p3305k24 : fixed f3305 32 24=219760478440 :=
  step p3305k16 (by decide +kernel : part f3305 32 16 8=78539986354)

private theorem p3305k25 : fixed f3305 32 25=234688233478 :=
  step p3305k24 (by decide +kernel : part f3305 32 24 1=14927755038)

theorem n3305 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 32 25=234688233478 := p3305k25

end Borcea.HighDrift.Light.Medium299
