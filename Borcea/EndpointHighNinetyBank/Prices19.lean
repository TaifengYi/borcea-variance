import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f592 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (107939) 5000), (Rat.mk' (597) 8), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f592_eq : frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f592 := by decide +kernel

private theorem p592k8 : fixed f592 16 8=80955413323 :=
  step (rfl : fixed f592 16 0=0) (by decide +kernel : part f592 16 0 8=80955413323)

private theorem p592k12 : fixed f592 16 12=118001666941 :=
  step p592k8 (by decide +kernel : part f592 16 8 4=37046253618)

theorem n592 : fixed (frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 16 12=118001666941 := f592_eq ▸ p592k12

private def f593 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (323817) 10000), (Rat.mk' (199) 2), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f593_eq : frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f593 := by decide +kernel

private theorem p593k8 : fixed f593 64 8=334520236742 :=
  step (rfl : fixed f593 64 0=0) (by decide +kernel : part f593 64 0 8=334520236742)

private theorem p593k16 : fixed f593 64 16=2864524635512 :=
  step p593k8 (by decide +kernel : part f593 64 8 8=2530004398770)

private theorem p593k24 : fixed f593 64 24=6070304373880 :=
  step p593k16 (by decide +kernel : part f593 64 16 8=3205779738368)

private theorem p593k32 : fixed f593 64 32=7713085849555 :=
  step p593k24 (by decide +kernel : part f593 64 24 8=1642781475675)

private theorem p593k40 : fixed f593 64 40=8265003935069 :=
  step p593k32 (by decide +kernel : part f593 64 32 8=551918085514)

private theorem p593k48 : fixed f593 64 48=8459377899635 :=
  step p593k40 (by decide +kernel : part f593 64 40 8=194373964566)

private theorem p593k56 : fixed f593 64 56=8586305704528 :=
  step p593k48 (by decide +kernel : part f593 64 48 8=126927804893)

private theorem p593k64 : fixed f593 64 64=8911368125837 :=
  step p593k56 (by decide +kernel : part f593 64 56 8=325062421309)

theorem n593 : fixed (frame ((⟨⟨⟨(19/50),(1/2)⟩,⟨(3/4),1⟩,⟨(3/4),4⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 64 64=8911368125837 := f593_eq ▸ p593k64

end Borcea.HighDrift.Light.Ninety299
