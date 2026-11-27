import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.Medium299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3273 : Frame := frame ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (389/1000)

private theorem p3273k8 : fixed f3273 32 8=128375812714 :=
  step (rfl : fixed f3273 32 0=0) (by decide +kernel : part f3273 32 0 8=128375812714)

private theorem p3273k16 : fixed f3273 32 16=258671306398 :=
  step p3273k8 (by decide +kernel : part f3273 32 8 8=130295493684)

private theorem p3273k23 : fixed f3273 32 23=333978973263 :=
  step p3273k16 (by decide +kernel : part f3273 32 16 7=75307666865)

theorem n3273 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (389/1000)) 32 23=333978973263 := p3273k23

private def f3276 : Frame := frame ⟨⟨(143/80),(190313/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4101/10000)

private theorem p3276k8 : fixed f3276 128 8=377852497764 :=
  step (rfl : fixed f3276 128 0=0) (by decide +kernel : part f3276 128 0 8=377852497764)

private theorem p3276k16 : fixed f3276 128 16=4664219187069 :=
  step p3276k8 (by decide +kernel : part f3276 128 8 8=4286366689305)

private theorem p3276k24 : fixed f3276 128 24=15985352023201 :=
  step p3276k16 (by decide +kernel : part f3276 128 16 8=11321132836132)

private theorem p3276k32 : fixed f3276 128 32=31998984304085 :=
  step p3276k24 (by decide +kernel : part f3276 128 24 8=16013632280884)

private theorem p3276k40 : fixed f3276 128 40=49366553550021 :=
  step p3276k32 (by decide +kernel : part f3276 128 32 8=17367569245936)

private theorem p3276k48 : fixed f3276 128 48=68406155942412 :=
  step p3276k40 (by decide +kernel : part f3276 128 40 8=19039602392391)

private theorem p3276k56 : fixed f3276 128 56=96555636630744 :=
  step p3276k48 (by decide +kernel : part f3276 128 48 8=28149480688332)

private theorem p3276k64 : fixed f3276 128 64=121356627895635 :=
  step p3276k56 (by decide +kernel : part f3276 128 56 8=24800991264891)

private theorem p3276k72 : fixed f3276 128 72=127504584228775 :=
  step p3276k64 (by decide +kernel : part f3276 128 64 8=6147956333140)

private theorem p3276k80 : fixed f3276 128 80=128469588844738 :=
  step p3276k72 (by decide +kernel : part f3276 128 72 8=965004615963)

private theorem p3276k84 : fixed f3276 128 84=128668424510437 :=
  step p3276k80 (by decide +kernel : part f3276 128 80 4=198835665699)

theorem n3276 : fixed (frame ⟨⟨(143/80),(190313/100000)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4101/10000)) 128 84=128668424510437 := p3276k84

private def f3277 : Frame := frame ⟨⟨(190313/100000),(323/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (389/1000)

private theorem p3277k8 : fixed f3277 64 8=289054538137 :=
  step (rfl : fixed f3277 64 0=0) (by decide +kernel : part f3277 64 0 8=289054538137)

private theorem p3277k16 : fixed f3277 64 16=1841950660154 :=
  step p3277k8 (by decide +kernel : part f3277 64 8 8=1552896122017)

private theorem p3277k24 : fixed f3277 64 24=3664499663810 :=
  step p3277k16 (by decide +kernel : part f3277 64 16 8=1822549003656)

private theorem p3277k32 : fixed f3277 64 32=6298555254789 :=
  step p3277k24 (by decide +kernel : part f3277 64 24 8=2634055590979)

private theorem p3277k40 : fixed f3277 64 40=6615354455355 :=
  step p3277k32 (by decide +kernel : part f3277 64 32 8=316799200566)

private theorem p3277k44 : fixed f3277 64 44=6631293046362 :=
  step p3277k40 (by decide +kernel : part f3277 64 40 4=15938591007)

theorem n3277 : fixed (frame ⟨⟨(190313/100000),(323/160)⟩,⟨(3/16),(7/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (389/1000)) 64 44=6631293046362 := p3277k44

private def f3278 : Frame := frame ⟨⟨(143/80),(323/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (389/1000)

private theorem p3278k8 : fixed f3278 64 8=286010751902 :=
  step (rfl : fixed f3278 64 0=0) (by decide +kernel : part f3278 64 0 8=286010751902)

private theorem p3278k16 : fixed f3278 64 16=1777531057000 :=
  step p3278k8 (by decide +kernel : part f3278 64 8 8=1491520305098)

private theorem p3278k24 : fixed f3278 64 24=3453872406107 :=
  step p3278k16 (by decide +kernel : part f3278 64 16 8=1676341349107)

private theorem p3278k32 : fixed f3278 64 32=5816812526110 :=
  step p3278k24 (by decide +kernel : part f3278 64 24 8=2362940120003)

private theorem p3278k40 : fixed f3278 64 40=6079861560464 :=
  step p3278k32 (by decide +kernel : part f3278 64 32 8=263049034354)

private theorem p3278k47 : fixed f3278 64 47=6100935716747 :=
  step p3278k40 (by decide +kernel : part f3278 64 40 7=21074156283)

theorem n3278 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(7/32),(1/4)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (389/1000)) 64 47=6100935716747 := p3278k47

private def f3279 : Frame := frame ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1883/5000)

private theorem p3279k8 : fixed f3279 32 8=109504462205 :=
  step (rfl : fixed f3279 32 0=0) (by decide +kernel : part f3279 32 0 8=109504462205)

private theorem p3279k16 : fixed f3279 32 16=264349699250 :=
  step p3279k8 (by decide +kernel : part f3279 32 8 8=154845237045)

private theorem p3279k23 : fixed f3279 32 23=339657366115 :=
  step p3279k16 (by decide +kernel : part f3279 32 16 7=75307666865)

theorem n3279 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1883/5000)) 32 23=339657366115 := p3279k23

private def f3280 : Frame := frame ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3561/10000)

private theorem p3280k8 : fixed f3280 16 8=11825136861 :=
  step (rfl : fixed f3280 16 0=0) (by decide +kernel : part f3280 16 0 8=11825136861)

private theorem p3280k12 : fixed f3280 16 12=19231688231 :=
  step p3280k8 (by decide +kernel : part f3280 16 8 4=7406551370)

theorem n3280 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(3/16),(1/4)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3561/10000)) 16 12=19231688231 := p3280k12

end Borcea.HighDrift.Light.Medium299
