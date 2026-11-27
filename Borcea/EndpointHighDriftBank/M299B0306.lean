import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3957 : Frame := frame ((⟨⟨⟨(73063/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3957k8 : fixed f3957 128 8=353210013377 :=
  step (rfl : fixed f3957 128 0=0) (by decide +kernel : part f3957 128 0 8=353210013377)

private theorem p3957k16 : fixed f3957 128 16=3520923644013 :=
  step p3957k8 (by decide +kernel : part f3957 128 8 8=3167713630636)

private theorem p3957k24 : fixed f3957 128 24=8780019173094 :=
  step p3957k16 (by decide +kernel : part f3957 128 16 8=5259095529081)

private theorem p3957k32 : fixed f3957 128 32=12320934280991 :=
  step p3957k24 (by decide +kernel : part f3957 128 24 8=3540915107897)

private theorem p3957k40 : fixed f3957 128 40=13629530359711 :=
  step p3957k32 (by decide +kernel : part f3957 128 32 8=1308596078720)

private theorem p3957k48 : fixed f3957 128 48=13953353550056 :=
  step p3957k40 (by decide +kernel : part f3957 128 40 8=323823190345)

private theorem p3957k56 : fixed f3957 128 56=14017717435769 :=
  step p3957k48 (by decide +kernel : part f3957 128 48 8=64363885713)

private theorem p3957k64 : fixed f3957 128 64=14030187294259 :=
  step p3957k56 (by decide +kernel : part f3957 128 56 8=12469858490)

private theorem p3957k72 : fixed f3957 128 72=14033118648601 :=
  step p3957k64 (by decide +kernel : part f3957 128 64 8=2931354342)

private theorem p3957k80 : fixed f3957 128 80=14034209126528 :=
  step p3957k72 (by decide +kernel : part f3957 128 72 8=1090477927)

private theorem p3957k88 : fixed f3957 128 88=14035053425248 :=
  step p3957k80 (by decide +kernel : part f3957 128 80 8=844298720)

private theorem p3957k96 : fixed f3957 128 96=14036963333940 :=
  step p3957k88 (by decide +kernel : part f3957 128 88 8=1909908692)

private theorem p3957k104 : fixed f3957 128 104=14056194664838 :=
  step p3957k96 (by decide +kernel : part f3957 128 96 8=19231330898)

private theorem p3957k112 : fixed f3957 128 112=15414663814852 :=
  step p3957k104 (by decide +kernel : part f3957 128 104 8=1358469150014)

private theorem p3957k120 : fixed f3957 128 120=91693561774078 :=
  step p3957k112 (by decide +kernel : part f3957 128 112 8=76278897959226)

theorem n3957 : priced ⟨⟨⟨(73063/100000),(339/400)⟩,⟨(31/32),(49219/50000)⟩,⟨(9/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,120,0,1,(1769/10000),0,1⟩ :=
  of_fixed p3957k120 (by decide +kernel)

private def f3961 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3961k8 : fixed f3961 32 8=60748761688 :=
  step (rfl : fixed f3961 32 0=0) (by decide +kernel : part f3961 32 0 8=60748761688)

private theorem p3961k16 : fixed f3961 32 16=70419669606 :=
  step p3961k8 (by decide +kernel : part f3961 32 8 8=9670907918)

private theorem p3961k24 : fixed f3961 32 24=70473097010 :=
  step p3961k16 (by decide +kernel : part f3961 32 16 8=53427404)

private theorem p3961k30 : fixed f3961 32 30=707043292658 :=
  step p3961k24 (by decide +kernel : part f3961 32 24 6=636570195648)

theorem n3961 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,32,30,0,1,(1793/5000),0,1⟩ :=
  of_fixed p3961k30 (by decide +kernel)

private def f3962 : Frame := frame ((⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3962k8 : fixed f3962 128 8=352300799512 :=
  step (rfl : fixed f3962 128 0=0) (by decide +kernel : part f3962 128 0 8=352300799512)

private theorem p3962k16 : fixed f3962 128 16=3484935983762 :=
  step p3962k8 (by decide +kernel : part f3962 128 8 8=3132635184250)

private theorem p3962k24 : fixed f3962 128 24=8603622124915 :=
  step p3962k16 (by decide +kernel : part f3962 128 16 8=5118686141153)

private theorem p3962k32 : fixed f3962 128 32=11970787855325 :=
  step p3962k24 (by decide +kernel : part f3962 128 24 8=3367165730410)

private theorem p3962k40 : fixed f3962 128 40=13178756557432 :=
  step p3962k32 (by decide +kernel : part f3962 128 32 8=1207968702107)

private theorem p3962k48 : fixed f3962 128 48=13467470798757 :=
  step p3962k40 (by decide +kernel : part f3962 128 40 8=288714241325)

private theorem p3962k56 : fixed f3962 128 56=13522720492015 :=
  step p3962k48 (by decide +kernel : part f3962 128 48 8=55249693258)

private theorem p3962k64 : fixed f3962 128 64=13533019105760 :=
  step p3962k56 (by decide +kernel : part f3962 128 56 8=10298613745)

private theorem p3962k72 : fixed f3962 128 72=13535357707132 :=
  step p3962k64 (by decide +kernel : part f3962 128 64 8=2338601372)

private theorem p3962k80 : fixed f3962 128 80=13536197100793 :=
  step p3962k72 (by decide +kernel : part f3962 128 72 8=839393661)

private theorem p3962k88 : fixed f3962 128 88=13536840033180 :=
  step p3962k80 (by decide +kernel : part f3962 128 80 8=642932387)

private theorem p3962k96 : fixed f3962 128 96=13538271102026 :=
  step p3962k88 (by decide +kernel : part f3962 128 88 8=1431068846)

private theorem p3962k104 : fixed f3962 128 104=13552844459075 :=
  step p3962k96 (by decide +kernel : part f3962 128 96 8=14573357049)

private theorem p3962k112 : fixed f3962 128 112=14611182214678 :=
  step p3962k104 (by decide +kernel : part f3962 128 104 8=1058337755603)

private theorem p3962k120 : fixed f3962 128 120=73772969393803 :=
  step p3962k112 (by decide +kernel : part f3962 128 112 8=59161787179125)

private theorem p3962k121 : fixed f3962 128 121=111085284800026 :=
  step p3962k120 (by decide +kernel : part f3962 128 120 1=37312315406223)

theorem n3962 : priced ⟨⟨⟨(73063/100000),(78907/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,128,121,0,1,(899/5000),0,1⟩ :=
  of_fixed p3962k121 (by decide +kernel)

private def f3965 : Frame := frame ((⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3965k8 : fixed f3965 32 8=47689837322 :=
  step (rfl : fixed f3965 32 0=0) (by decide +kernel : part f3965 32 0 8=47689837322)

private theorem p3965k16 : fixed f3965 32 16=52030944101 :=
  step p3965k8 (by decide +kernel : part f3965 32 8 8=4341106779)

private theorem p3965k24 : fixed f3965 32 24=52037444732 :=
  step p3965k16 (by decide +kernel : part f3965 32 16 8=6500631)

private theorem p3965k30 : fixed f3965 32 30=389795744387 :=
  step p3965k24 (by decide +kernel : part f3965 32 24 6=337758299655)

theorem n3965 : priced ⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,2⟩ ⟨.radial,32,30,0,1,(1939/5000),0,1⟩ :=
  of_fixed p3965k30 (by decide +kernel)

private def f3966 : Frame := frame ((⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3966k8 : fixed f3966 64 8=209985308648 :=
  step (rfl : fixed f3966 64 0=0) (by decide +kernel : part f3966 64 0 8=209985308648)

private theorem p3966k16 : fixed f3966 64 16=628824493810 :=
  step p3966k8 (by decide +kernel : part f3966 64 8 8=418839185162)

private theorem p3966k24 : fixed f3966 64 24=677096321183 :=
  step p3966k16 (by decide +kernel : part f3966 64 16 8=48271827373)

private theorem p3966k32 : fixed f3966 64 32=678242196515 :=
  step p3966k24 (by decide +kernel : part f3966 64 24 8=1145875332)

private theorem p3966k40 : fixed f3966 64 40=678273971439 :=
  step p3966k32 (by decide +kernel : part f3966 64 32 8=31774924)

private theorem p3966k48 : fixed f3966 64 48=678293858490 :=
  step p3966k40 (by decide +kernel : part f3966 64 40 8=19887051)

private theorem p3966k56 : fixed f3966 64 56=706005805360 :=
  step p3966k48 (by decide +kernel : part f3966 64 48 8=27711946870)

private theorem p3966k60 : fixed f3966 64 60=3339349494649 :=
  step p3966k56 (by decide +kernel : part f3966 64 56 4=2633343689289)

theorem n3966 : priced ⟨⟨⟨(78907/100000),(81829/100000)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,64,60,0,1,(1941/10000),0,1⟩ :=
  of_fixed p3966k60 (by decide +kernel)

private def f3967 : Frame := frame ((⟨⟨⟨(81829/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3967k8 : fixed f3967 128 8=339089018632 :=
  step (rfl : fixed f3967 128 0=0) (by decide +kernel : part f3967 128 0 8=339089018632)

private theorem p3967k16 : fixed f3967 128 16=2993304836412 :=
  step p3967k8 (by decide +kernel : part f3967 128 8 8=2654215817780)

private theorem p3967k24 : fixed f3967 128 24=6415310674458 :=
  step p3967k16 (by decide +kernel : part f3967 128 16 8=3422005838046)

private theorem p3967k32 : fixed f3967 128 32=8008346644609 :=
  step p3967k24 (by decide +kernel : part f3967 128 24 8=1593035970151)

private theorem p3967k40 : fixed f3967 128 40=8376500064121 :=
  step p3967k32 (by decide +kernel : part f3967 128 32 8=368153419512)

private theorem p3967k48 : fixed f3967 128 48=8429335817095 :=
  step p3967k40 (by decide +kernel : part f3967 128 40 8=52835752974)

private theorem p3967k56 : fixed f3967 128 56=8435183310056 :=
  step p3967k48 (by decide +kernel : part f3967 128 48 8=5847492961)

private theorem p3967k64 : fixed f3967 128 64=8435820790933 :=
  step p3967k56 (by decide +kernel : part f3967 128 56 8=637480877)

private theorem p3967k72 : fixed f3967 128 72=8435921801663 :=
  step p3967k64 (by decide +kernel : part f3967 128 64 8=101010730)

private theorem p3967k80 : fixed f3967 128 80=8435956462271 :=
  step p3967k72 (by decide +kernel : part f3967 128 72 8=34660608)

private theorem p3967k88 : fixed f3967 128 88=8435994481343 :=
  step p3967k80 (by decide +kernel : part f3967 128 80 8=38019072)

private theorem p3967k96 : fixed f3967 128 96=8436058131103 :=
  step p3967k88 (by decide +kernel : part f3967 128 88 8=63649760)

private theorem p3967k104 : fixed f3967 128 104=8436746606652 :=
  step p3967k96 (by decide +kernel : part f3967 128 96 8=688475549)

private theorem p3967k112 : fixed f3967 128 112=8575845041526 :=
  step p3967k104 (by decide +kernel : part f3967 128 104 8=139098434874)

private theorem p3967k120 : fixed f3967 128 120=28542996917334 :=
  step p3967k112 (by decide +kernel : part f3967 128 112 8=19967151875808)

private theorem p3967k122 : fixed f3967 128 122=73973550924909 :=
  step p3967k120 (by decide +kernel : part f3967 128 120 2=45430554007575)

theorem n3967 : priced ⟨⟨⟨(81829/100000),(339/400)⟩,⟨(49219/50000),1⟩,⟨(9/20),(1/2)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.radial,128,122,0,1,(2013/10000),0,1⟩ :=
  of_fixed p3967k122 (by decide +kernel)

end Borcea.HighDrift.Light.L299
