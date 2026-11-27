import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f405 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (770941) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f405_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f405 := by decide +kernel

private theorem p405k8 : fixed f405 128 8=393002152439 :=
  step (rfl : fixed f405 128 0=0) (by decide +kernel : part f405 128 0 8=393002152439)

private theorem p405k16 : fixed f405 128 16=5485408584557 :=
  step p405k8 (by decide +kernel : part f405 128 8 8=5092406432118)

private theorem p405k24 : fixed f405 128 24=22305576929509 :=
  step p405k16 (by decide +kernel : part f405 128 16 8=16820168344952)

private theorem p405k32 : fixed f405 128 32=53123963772062 :=
  step p405k24 (by decide +kernel : part f405 128 24 8=30818386842553)

private theorem p405k40 : fixed f405 128 40=93766974171444 :=
  step p405k32 (by decide +kernel : part f405 128 32 8=40643010399382)

private theorem p405k48 : fixed f405 128 48=137984260195173 :=
  step p405k40 (by decide +kernel : part f405 128 40 8=44217286023729)

private theorem p405k56 : fixed f405 128 56=181830386473152 :=
  step p405k48 (by decide +kernel : part f405 128 48 8=43846126277979)

private theorem p405k64 : fixed f405 128 64=225192288995409 :=
  step p405k56 (by decide +kernel : part f405 128 56 8=43361902522257)

private theorem p405k72 : fixed f405 128 72=272042377497342 :=
  step p405k64 (by decide +kernel : part f405 128 64 8=46850088501933)

private theorem p405k80 : fixed f405 128 80=331882073490390 :=
  step p405k72 (by decide +kernel : part f405 128 72 8=59839695993048)

private theorem p405k88 : fixed f405 128 88=370440023082773 :=
  step p405k80 (by decide +kernel : part f405 128 80 8=38557949592383)

private theorem p405k96 : fixed f405 128 96=406092126941772 :=
  step p405k88 (by decide +kernel : part f405 128 88 8=35652103858999)

private theorem p405k104 : fixed f405 128 104=468011811774327 :=
  step p405k96 (by decide +kernel : part f405 128 96 8=61919684832555)

private theorem p405k111 : fixed f405 128 111=596111196233662 :=
  step p405k104 (by decide +kernel : part f405 128 104 7=128099384459335)

theorem n405 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 128 111=596111196233662 := f405_eq ▸ p405k111

private def f406 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (349) 4), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f406_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f406 := by decide +kernel

private theorem p406k8 : fixed f406 64 8=340571557253 :=
  step (rfl : fixed f406 64 0=0) (by decide +kernel : part f406 64 0 8=340571557253)

private theorem p406k16 : fixed f406 64 16=3133182724380 :=
  step p406k8 (by decide +kernel : part f406 64 8 8=2792611167127)

private theorem p406k24 : fixed f406 64 24=7613880262283 :=
  step p406k16 (by decide +kernel : part f406 64 16 8=4480697537903)

private theorem p406k32 : fixed f406 64 32=11699721079506 :=
  step p406k24 (by decide +kernel : part f406 64 24 8=4085840817223)

private theorem p406k40 : fixed f406 64 40=16435061612334 :=
  step p406k32 (by decide +kernel : part f406 64 32 8=4735340532828)

private theorem p406k48 : fixed f406 64 48=19796972918557 :=
  step p406k40 (by decide +kernel : part f406 64 40 8=3361911306223)

private theorem p406k56 : fixed f406 64 56=31116251232436 :=
  step p406k48 (by decide +kernel : part f406 64 48 8=11319278313879)

theorem n406 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 56=31116251232436 := f406_eq ▸ p406k56

private def f407 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1309099) 20000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f407_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0=f407 := by decide +kernel

private theorem p407k8 : fixed f407 64 8=339104465042 :=
  step (rfl : fixed f407 64 0=0) (by decide +kernel : part f407 64 0 8=339104465042)

private theorem p407k16 : fixed f407 64 16=3082037575191 :=
  step p407k8 (by decide +kernel : part f407 64 8 8=2742933110149)

private theorem p407k24 : fixed f407 64 24=7383325535326 :=
  step p407k16 (by decide +kernel : part f407 64 16 8=4301287960135)

private theorem p407k32 : fixed f407 64 32=11203700706428 :=
  step p407k24 (by decide +kernel : part f407 64 24 8=3820375171102)

private theorem p407k40 : fixed f407 64 40=15559485277335 :=
  step p407k32 (by decide +kernel : part f407 64 32 8=4355784570907)

private theorem p407k48 : fixed f407 64 48=18581948825582 :=
  step p407k40 (by decide +kernel : part f407 64 40 8=3022463548247)

private theorem p407k56 : fixed f407 64 56=28903665309984 :=
  step p407k48 (by decide +kernel : part f407 64 48 8=10321716484402)

theorem n407 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,2⟩ : Slab).box) 0) 64 56=28903665309984 := f407_eq ▸ p407k56

private def f411 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (770941) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f411_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f411 := by decide +kernel

private theorem p411k8 : fixed f411 128 8=393002152439 :=
  step (rfl : fixed f411 128 0=0) (by decide +kernel : part f411 128 0 8=393002152439)

private theorem p411k16 : fixed f411 128 16=5485408584557 :=
  step p411k8 (by decide +kernel : part f411 128 8 8=5092406432118)

private theorem p411k24 : fixed f411 128 24=22305576929509 :=
  step p411k16 (by decide +kernel : part f411 128 16 8=16820168344952)

private theorem p411k32 : fixed f411 128 32=53123963772062 :=
  step p411k24 (by decide +kernel : part f411 128 24 8=30818386842553)

private theorem p411k40 : fixed f411 128 40=93766974171444 :=
  step p411k32 (by decide +kernel : part f411 128 32 8=40643010399382)

private theorem p411k48 : fixed f411 128 48=137984260195173 :=
  step p411k40 (by decide +kernel : part f411 128 40 8=44217286023729)

private theorem p411k56 : fixed f411 128 56=181830386473152 :=
  step p411k48 (by decide +kernel : part f411 128 48 8=43846126277979)

private theorem p411k64 : fixed f411 128 64=225192288995409 :=
  step p411k56 (by decide +kernel : part f411 128 56 8=43361902522257)

private theorem p411k72 : fixed f411 128 72=272042377497342 :=
  step p411k64 (by decide +kernel : part f411 128 64 8=46850088501933)

private theorem p411k80 : fixed f411 128 80=331882073490390 :=
  step p411k72 (by decide +kernel : part f411 128 72 8=59839695993048)

private theorem p411k88 : fixed f411 128 88=370440023082773 :=
  step p411k80 (by decide +kernel : part f411 128 80 8=38557949592383)

private theorem p411k96 : fixed f411 128 96=406092126941772 :=
  step p411k88 (by decide +kernel : part f411 128 88 8=35652103858999)

private theorem p411k104 : fixed f411 128 104=468011811774327 :=
  step p411k96 (by decide +kernel : part f411 128 96 8=61919684832555)

private theorem p411k111 : fixed f411 128 111=596111196233662 :=
  step p411k104 (by decide +kernel : part f411 128 104 7=128099384459335)

theorem n411 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 128 111=596111196233662 := f411_eq ▸ p411k111

private def f412 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (349) 4), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f412_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f412 := by decide +kernel

private theorem p412k8 : fixed f412 64 8=340571557253 :=
  step (rfl : fixed f412 64 0=0) (by decide +kernel : part f412 64 0 8=340571557253)

private theorem p412k16 : fixed f412 64 16=3133182724380 :=
  step p412k8 (by decide +kernel : part f412 64 8 8=2792611167127)

private theorem p412k24 : fixed f412 64 24=7613880262283 :=
  step p412k16 (by decide +kernel : part f412 64 16 8=4480697537903)

private theorem p412k32 : fixed f412 64 32=11699721079506 :=
  step p412k24 (by decide +kernel : part f412 64 24 8=4085840817223)

private theorem p412k40 : fixed f412 64 40=16435061612334 :=
  step p412k32 (by decide +kernel : part f412 64 32 8=4735340532828)

private theorem p412k48 : fixed f412 64 48=19796972918557 :=
  step p412k40 (by decide +kernel : part f412 64 40 8=3361911306223)

private theorem p412k56 : fixed f412 64 56=31116251232436 :=
  step p412k48 (by decide +kernel : part f412 64 48 8=11319278313879)

theorem n412 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 56=31116251232436 := f412_eq ▸ p412k56

private def f413 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1309099) 20000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f413_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0=f413 := by decide +kernel

private theorem p413k8 : fixed f413 64 8=339104465042 :=
  step (rfl : fixed f413 64 0=0) (by decide +kernel : part f413 64 0 8=339104465042)

private theorem p413k16 : fixed f413 64 16=3082037575191 :=
  step p413k8 (by decide +kernel : part f413 64 8 8=2742933110149)

private theorem p413k24 : fixed f413 64 24=7383325535326 :=
  step p413k16 (by decide +kernel : part f413 64 16 8=4301287960135)

private theorem p413k32 : fixed f413 64 32=11203700706428 :=
  step p413k24 (by decide +kernel : part f413 64 24 8=3820375171102)

private theorem p413k40 : fixed f413 64 40=15559485277335 :=
  step p413k32 (by decide +kernel : part f413 64 32 8=4355784570907)

private theorem p413k48 : fixed f413 64 48=18581948825582 :=
  step p413k40 (by decide +kernel : part f413 64 40 8=3022463548247)

private theorem p413k56 : fixed f413 64 56=28903665309984 :=
  step p413k48 (by decide +kernel : part f413 64 48 8=10321716484402)

theorem n413 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,2,4⟩ : Slab).box) 0) 64 56=28903665309984 := f413_eq ▸ p413k56

private def f417 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (770941) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f417_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f417 := by decide +kernel

private theorem p417k8 : fixed f417 128 8=393002152439 :=
  step (rfl : fixed f417 128 0=0) (by decide +kernel : part f417 128 0 8=393002152439)

private theorem p417k16 : fixed f417 128 16=5485408584557 :=
  step p417k8 (by decide +kernel : part f417 128 8 8=5092406432118)

private theorem p417k24 : fixed f417 128 24=22305576929509 :=
  step p417k16 (by decide +kernel : part f417 128 16 8=16820168344952)

private theorem p417k32 : fixed f417 128 32=53123963772062 :=
  step p417k24 (by decide +kernel : part f417 128 24 8=30818386842553)

private theorem p417k40 : fixed f417 128 40=93766974171444 :=
  step p417k32 (by decide +kernel : part f417 128 32 8=40643010399382)

private theorem p417k48 : fixed f417 128 48=137984260195173 :=
  step p417k40 (by decide +kernel : part f417 128 40 8=44217286023729)

private theorem p417k56 : fixed f417 128 56=181830386473152 :=
  step p417k48 (by decide +kernel : part f417 128 48 8=43846126277979)

private theorem p417k64 : fixed f417 128 64=225192288995409 :=
  step p417k56 (by decide +kernel : part f417 128 56 8=43361902522257)

private theorem p417k72 : fixed f417 128 72=272042377497342 :=
  step p417k64 (by decide +kernel : part f417 128 64 8=46850088501933)

private theorem p417k80 : fixed f417 128 80=331882073490390 :=
  step p417k72 (by decide +kernel : part f417 128 72 8=59839695993048)

private theorem p417k88 : fixed f417 128 88=370440023082773 :=
  step p417k80 (by decide +kernel : part f417 128 80 8=38557949592383)

private theorem p417k96 : fixed f417 128 96=406092126941772 :=
  step p417k88 (by decide +kernel : part f417 128 88 8=35652103858999)

private theorem p417k104 : fixed f417 128 104=468011811774327 :=
  step p417k96 (by decide +kernel : part f417 128 96 8=61919684832555)

private theorem p417k111 : fixed f417 128 111=596111196233662 :=
  step p417k104 (by decide +kernel : part f417 128 104 7=128099384459335)

theorem n417 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 128 111=596111196233662 := f417_eq ▸ p417k111

private def f418 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (20475221) 320000), (Rat.mk' (349) 4), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f418_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f418 := by decide +kernel

private theorem p418k8 : fixed f418 64 8=340571557253 :=
  step (rfl : fixed f418 64 0=0) (by decide +kernel : part f418 64 0 8=340571557253)

private theorem p418k16 : fixed f418 64 16=3133182724380 :=
  step p418k8 (by decide +kernel : part f418 64 8 8=2792611167127)

private theorem p418k24 : fixed f418 64 24=7613880262283 :=
  step p418k16 (by decide +kernel : part f418 64 16 8=4480697537903)

private theorem p418k32 : fixed f418 64 32=11699721079506 :=
  step p418k24 (by decide +kernel : part f418 64 24 8=4085840817223)

private theorem p418k40 : fixed f418 64 40=16435061612334 :=
  step p418k32 (by decide +kernel : part f418 64 32 8=4735340532828)

private theorem p418k48 : fixed f418 64 48=19796972918557 :=
  step p418k40 (by decide +kernel : part f418 64 40 8=3361911306223)

private theorem p418k56 : fixed f418 64 56=31116251232436 :=
  step p418k48 (by decide +kernel : part f418 64 48 8=11319278313879)

theorem n418 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 56=31116251232436 := f418_eq ▸ p418k56

private def f419 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1309099) 20000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f419_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0=f419 := by decide +kernel

private theorem p419k8 : fixed f419 64 8=339104465042 :=
  step (rfl : fixed f419 64 0=0) (by decide +kernel : part f419 64 0 8=339104465042)

private theorem p419k16 : fixed f419 64 16=3082037575191 :=
  step p419k8 (by decide +kernel : part f419 64 8 8=2742933110149)

private theorem p419k24 : fixed f419 64 24=7383325535326 :=
  step p419k16 (by decide +kernel : part f419 64 16 8=4301287960135)

private theorem p419k32 : fixed f419 64 32=11203700706428 :=
  step p419k24 (by decide +kernel : part f419 64 24 8=3820375171102)

private theorem p419k40 : fixed f419 64 40=15559485277335 :=
  step p419k32 (by decide +kernel : part f419 64 32 8=4355784570907)

private theorem p419k48 : fixed f419 64 48=18581948825582 :=
  step p419k40 (by decide +kernel : part f419 64 40 8=3022463548247)

private theorem p419k56 : fixed f419 64 56=28903665309984 :=
  step p419k48 (by decide +kernel : part f419 64 48 8=10321716484402)

theorem n419 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,4,8⟩ : Slab).box) 0) 64 56=28903665309984 := f419_eq ▸ p419k56

private def f423 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1121549) 20000), (Rat.mk' (770941) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f423_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f423 := by decide +kernel

private theorem p423k8 : fixed f423 128 8=393002152439 :=
  step (rfl : fixed f423 128 0=0) (by decide +kernel : part f423 128 0 8=393002152439)

private theorem p423k16 : fixed f423 128 16=5485408584557 :=
  step p423k8 (by decide +kernel : part f423 128 8 8=5092406432118)

private theorem p423k24 : fixed f423 128 24=22305576929509 :=
  step p423k16 (by decide +kernel : part f423 128 16 8=16820168344952)

private theorem p423k32 : fixed f423 128 32=53123963772062 :=
  step p423k24 (by decide +kernel : part f423 128 24 8=30818386842553)

private theorem p423k40 : fixed f423 128 40=93766974171444 :=
  step p423k32 (by decide +kernel : part f423 128 32 8=40643010399382)

private theorem p423k48 : fixed f423 128 48=137984260195173 :=
  step p423k40 (by decide +kernel : part f423 128 40 8=44217286023729)

private theorem p423k56 : fixed f423 128 56=181830386473152 :=
  step p423k48 (by decide +kernel : part f423 128 48 8=43846126277979)

private theorem p423k64 : fixed f423 128 64=225192288995409 :=
  step p423k56 (by decide +kernel : part f423 128 56 8=43361902522257)

private theorem p423k72 : fixed f423 128 72=272042377497342 :=
  step p423k64 (by decide +kernel : part f423 128 64 8=46850088501933)

private theorem p423k80 : fixed f423 128 80=331882073490390 :=
  step p423k72 (by decide +kernel : part f423 128 72 8=59839695993048)

private theorem p423k88 : fixed f423 128 88=370440023082773 :=
  step p423k80 (by decide +kernel : part f423 128 80 8=38557949592383)

private theorem p423k96 : fixed f423 128 96=406092126941772 :=
  step p423k88 (by decide +kernel : part f423 128 88 8=35652103858999)

private theorem p423k104 : fixed f423 128 104=468011811774327 :=
  step p423k96 (by decide +kernel : part f423 128 96 8=61919684832555)

private theorem p423k111 : fixed f423 128 111=596111196233662 :=
  step p423k104 (by decide +kernel : part f423 128 104 7=128099384459335)

theorem n423 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 128 111=596111196233662 := f423_eq ▸ p423k111

private def f424 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (1309099) 20000), (Rat.mk' (439591) 5000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f424_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0=f424 := by decide +kernel

private theorem p424k8 : fixed f424 32 8=206340306937 :=
  step (rfl : fixed f424 32 0=0) (by decide +kernel : part f424 32 0 8=206340306937)

private theorem p424k16 : fixed f424 32 16=782544270290 :=
  step p424k8 (by decide +kernel : part f424 32 8 8=576203963353)

private theorem p424k24 : fixed f424 32 24=1359192314722 :=
  step p424k16 (by decide +kernel : part f424 32 16 8=576648044432)

private theorem p424k28 : fixed f424 32 28=2223458340373 :=
  step p424k24 (by decide +kernel : part f424 32 24 4=864266025651)

theorem n424 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,8,16⟩ : Slab).box) 0) 32 28=2223458340373 := f424_eq ▸ p424k28

private def f429 : Frame := ⟨(Rat.mk' (91) 200), (Rat.mk' (1121549) 20000), (Rat.mk' (670761) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f429_eq : frame ((⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f429 := by decide +kernel

private theorem p429k8 : fixed f429 64 8=348404483626 :=
  step (rfl : fixed f429 64 0=0) (by decide +kernel : part f429 64 0 8=348404483626)

private theorem p429k16 : fixed f429 64 16=3419638312392 :=
  step p429k8 (by decide +kernel : part f429 64 8 8=3071233828766)

private theorem p429k24 : fixed f429 64 24=8980160348735 :=
  step p429k16 (by decide +kernel : part f429 64 16 8=5560522036343)

private theorem p429k32 : fixed f429 64 32=14791828213507 :=
  step p429k24 (by decide +kernel : part f429 64 24 8=5811667864772)

private theorem p429k40 : fixed f429 64 40=22028478215919 :=
  step p429k32 (by decide +kernel : part f429 64 32 8=7236650002412)

private theorem p429k48 : fixed f429 64 48=27241576722957 :=
  step p429k40 (by decide +kernel : part f429 64 40 8=5213098507038)

private theorem p429k55 : fixed f429 64 55=38925933156021 :=
  step p429k48 (by decide +kernel : part f429 64 48 7=11684356433064)

theorem n429 : fixed (frame ((⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 55=38925933156021 := f429_eq ▸ p429k55

private def f430 : Frame := ⟨(Rat.mk' (91) 200), (Rat.mk' (1121549) 20000), (Rat.mk' (670761) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f430_eq : frame ((⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f430 := by decide +kernel

private theorem p430k8 : fixed f430 128 8=392984695587 :=
  step (rfl : fixed f430 128 0=0) (by decide +kernel : part f430 128 0 8=392984695587)

private theorem p430k16 : fixed f430 128 16=5484504657124 :=
  step p430k8 (by decide +kernel : part f430 128 8 8=5091519961537)

private theorem p430k24 : fixed f430 128 24=22297679155780 :=
  step p430k16 (by decide +kernel : part f430 128 16 8=16813174498656)

private theorem p430k32 : fixed f430 128 32=53091991591568 :=
  step p430k24 (by decide +kernel : part f430 128 24 8=30794312435788)

private theorem p430k40 : fixed f430 128 40=93682971693528 :=
  step p430k32 (by decide +kernel : part f430 128 32 8=40590980101960)

private theorem p430k48 : fixed f430 128 48=137815078568674 :=
  step p430k40 (by decide +kernel : part f430 128 40 8=44132106875146)

private theorem p430k56 : fixed f430 128 56=181541146553344 :=
  step p430k48 (by decide +kernel : part f430 128 48 8=43726067984670)

private theorem p430k64 : fixed f430 128 64=224740859724603 :=
  step p430k56 (by decide +kernel : part f430 128 56 8=43199713171259)

private theorem p430k72 : fixed f430 128 72=271358282637649 :=
  step p430k64 (by decide +kernel : part f430 128 64 8=46617422913046)

private theorem p430k80 : fixed f430 128 80=330678548308581 :=
  step p430k72 (by decide +kernel : part f430 128 72 8=59320265670932)

private theorem p430k88 : fixed f430 128 88=367951733818096 :=
  step p430k80 (by decide +kernel : part f430 128 80 8=37273185509515)

private theorem p430k96 : fixed f430 128 96=401627266809033 :=
  step p430k88 (by decide +kernel : part f430 128 88 8=33675532990937)

private theorem p430k104 : fixed f430 128 104=460104808316183 :=
  step p430k96 (by decide +kernel : part f430 128 96 8=58477541507150)

private theorem p430k110 : fixed f430 128 110=555667340812782 :=
  step p430k104 (by decide +kernel : part f430 128 104 6=95562532496599)

theorem n430 : fixed (frame ((⟨⟨⟨(11/25),(91/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 128 110=555667340812782 := f430_eq ▸ p430k110

private def f431 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (76756589) 1280000), (Rat.mk' (178929) 2500), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f431_eq : frame ((⟨⟨⟨(91/200),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0=f431 := by decide +kernel

private theorem p431k8 : fixed f431 128 8=391841625453 :=
  step (rfl : fixed f431 128 0=0) (by decide +kernel : part f431 128 0 8=391841625453)

private theorem p431k16 : fixed f431 128 16=5417086796180 :=
  step p431k8 (by decide +kernel : part f431 128 8 8=5025245170727)

private theorem p431k24 : fixed f431 128 24=21700995690471 :=
  step p431k16 (by decide +kernel : part f431 128 16 8=16283908894291)

private theorem p431k32 : fixed f431 128 32=50736071401078 :=
  step p431k24 (by decide +kernel : part f431 128 24 8=29035075710607)

private theorem p431k40 : fixed f431 128 40=87770997372105 :=
  step p431k32 (by decide +kernel : part f431 128 32 8=37034925971027)

private theorem p431k48 : fixed f431 128 48=126605715821967 :=
  step p431k40 (by decide +kernel : part f431 128 40 8=38834718449862)

private theorem p431k56 : fixed f431 128 56=163721033357606 :=
  step p431k48 (by decide +kernel : part f431 128 48 8=37115317535639)

private theorem p431k64 : fixed f431 128 64=199248917745682 :=
  step p431k56 (by decide +kernel : part f431 128 56 8=35527884388076)

private theorem p431k72 : fixed f431 128 72=236753748460116 :=
  step p431k64 (by decide +kernel : part f431 128 64 8=37504830714434)

private theorem p431k80 : fixed f431 128 80=284230514528255 :=
  step p431k72 (by decide +kernel : part f431 128 72 8=47476766068139)

private theorem p431k88 : fixed f431 128 88=313334911350499 :=
  step p431k80 (by decide +kernel : part f431 128 80 8=29104396822244)

private theorem p431k96 : fixed f431 128 96=339391949610538 :=
  step p431k88 (by decide +kernel : part f431 128 88 8=26057038260039)

private theorem p431k104 : fixed f431 128 104=385431072273770 :=
  step p431k96 (by decide +kernel : part f431 128 96 8=46039122663232)

private theorem p431k112 : fixed f431 128 112=510173756349015 :=
  step p431k104 (by decide +kernel : part f431 128 104 8=124742684075245)

theorem n431 : fixed (frame ((⟨⟨⟨(91/200),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,0⟩ : Slab).box) 0) 128 112=510173756349015 := f431_eq ▸ p431k112

private def f433 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (303831) 5000), (Rat.mk' (770941) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f433_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f433 := by decide +kernel

private theorem p433k8 : fixed f433 64 8=343687322573 :=
  step (rfl : fixed f433 64 0=0) (by decide +kernel : part f433 64 0 8=343687322573)

private theorem p433k16 : fixed f433 64 16=3244684563607 :=
  step p433k8 (by decide +kernel : part f433 64 8 8=2900997241034)

private theorem p433k24 : fixed f433 64 24=8129660621557 :=
  step p433k16 (by decide +kernel : part f433 64 16 8=4884976057950)

private theorem p433k32 : fixed f433 64 32=12832641005301 :=
  step p433k24 (by decide +kernel : part f433 64 24 8=4702980383744)

private theorem p433k40 : fixed f433 64 40=18420366147483 :=
  step p433k32 (by decide +kernel : part f433 64 32 8=5587725142182)

private theorem p433k48 : fixed f433 64 48=22277206829667 :=
  step p433k40 (by decide +kernel : part f433 64 40 8=3856840682184)

private theorem p433k56 : fixed f433 64 56=34686397948351 :=
  step p433k48 (by decide +kernel : part f433 64 48 8=12409191118684)

theorem n433 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 56=34686397948351 := f433_eq ▸ p433k56

private def f434 : Frame := ⟨(Rat.mk' (47) 100), (Rat.mk' (303831) 5000), (Rat.mk' (770941) 10000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f434_eq : frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0=f434 := by decide +kernel

private theorem p434k8 : fixed f434 64 8=343687322573 :=
  step (rfl : fixed f434 64 0=0) (by decide +kernel : part f434 64 0 8=343687322573)

private theorem p434k16 : fixed f434 64 16=3244684563607 :=
  step p434k8 (by decide +kernel : part f434 64 8 8=2900997241034)

private theorem p434k24 : fixed f434 64 24=8129660621557 :=
  step p434k16 (by decide +kernel : part f434 64 16 8=4884976057950)

private theorem p434k32 : fixed f434 64 32=12832641005301 :=
  step p434k24 (by decide +kernel : part f434 64 24 8=4702980383744)

private theorem p434k40 : fixed f434 64 40=18420366147483 :=
  step p434k32 (by decide +kernel : part f434 64 32 8=5587725142182)

private theorem p434k48 : fixed f434 64 48=22277206829667 :=
  step p434k40 (by decide +kernel : part f434 64 40 8=3856840682184)

private theorem p434k56 : fixed f434 64 56=34686397948351 :=
  step p434k48 (by decide +kernel : part f434 64 48 8=12409191118684)

theorem n434 : fixed (frame ((⟨⟨⟨(11/25),(47/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,32,0⟩ : Slab).box) 0) 64 56=34686397948351 := f434_eq ▸ p434k56

end Borcea.HighDrift.Light.Ninety299
