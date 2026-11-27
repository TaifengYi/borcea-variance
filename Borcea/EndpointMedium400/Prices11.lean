import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3583 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (300937319969) 320000000), (Rat.mk' (10351419051) 5120000), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3583_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f3583 := by decide +kernel

private theorem p3583k8 : fixed f3583 128 8=295418008271 :=
  step (rfl : fixed f3583 128 0=0) (by decide +kernel : part f3583 128 0 8=295418008271)

private theorem p3583k16 : fixed f3583 128 16=1810446896649 :=
  step p3583k8 (by decide +kernel : part f3583 128 8 8=1515028888378)

private theorem p3583k24 : fixed f3583 128 24=2771983117504 :=
  step p3583k16 (by decide +kernel : part f3583 128 16 8=961536220855)

private theorem p3583k32 : fixed f3583 128 32=2966472217142 :=
  step p3583k24 (by decide +kernel : part f3583 128 24 8=194489099638)

private theorem p3583k40 : fixed f3583 128 40=2990979647456 :=
  step p3583k32 (by decide +kernel : part f3583 128 32 8=24507430314)

private theorem p3583k48 : fixed f3583 128 48=2995180803872 :=
  step p3583k40 (by decide +kernel : part f3583 128 40 8=4201156416)

private theorem p3583k56 : fixed f3583 128 56=2998071311875 :=
  step p3583k48 (by decide +kernel : part f3583 128 48 8=2890508003)

private theorem p3583k64 : fixed f3583 128 64=2999237130629 :=
  step p3583k56 (by decide +kernel : part f3583 128 56 8=1165818754)

private theorem p3583k72 : fixed f3583 128 72=2999267420549 :=
  step p3583k64 (by decide +kernel : part f3583 128 64 8=30289920)

private theorem p3583k80 : fixed f3583 128 80=2999309678981 :=
  step p3583k72 (by decide +kernel : part f3583 128 72 8=42258432)

private theorem p3583k88 : fixed f3583 128 88=2999366707589 :=
  step p3583k80 (by decide +kernel : part f3583 128 80 8=57028608)

private theorem p3583k96 : fixed f3583 128 96=2999441602949 :=
  step p3583k88 (by decide +kernel : part f3583 128 88 8=74895360)

private theorem p3583k104 : fixed f3583 128 104=2999537756549 :=
  step p3583k96 (by decide +kernel : part f3583 128 96 8=96153600)

private theorem p3583k112 : fixed f3583 128 112=2999658854789 :=
  step p3583k104 (by decide +kernel : part f3583 128 104 8=121098240)

private theorem p3583k120 : fixed f3583 128 120=3000094554695 :=
  step p3583k112 (by decide +kernel : part f3583 128 112 8=435699906)

private theorem p3583k125 : fixed f3583 128 125=6471784636421 :=
  step p3583k120 (by decide +kernel : part f3583 128 120 5=3471690081726)

theorem n3583 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 128 125=6471784636421 := f3583_eq ▸ p3583k125

private def f3584 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (1535355746249) 1280000000), (Rat.mk' (8036739) 3200), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3584_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3584 := by decide +kernel

private theorem p3584k8 : fixed f3584 128 8=270512502667 :=
  step (rfl : fixed f3584 128 0=0) (by decide +kernel : part f3584 128 0 8=270512502667)

private theorem p3584k16 : fixed f3584 128 16=1335218694636 :=
  step p3584k8 (by decide +kernel : part f3584 128 8 8=1064706191969)

private theorem p3584k24 : fixed f3584 128 24=1750556040279 :=
  step p3584k16 (by decide +kernel : part f3584 128 16 8=415337345643)

private theorem p3584k32 : fixed f3584 128 32=1792621280421 :=
  step p3584k24 (by decide +kernel : part f3584 128 24 8=42065240142)

private theorem p3584k40 : fixed f3584 128 40=1795029167186 :=
  step p3584k32 (by decide +kernel : part f3584 128 32 8=2407886765)

private theorem p3584k48 : fixed f3584 128 48=1795236366326 :=
  step p3584k40 (by decide +kernel : part f3584 128 40 8=207199140)

private theorem p3584k56 : fixed f3584 128 56=1795346990804 :=
  step p3584k48 (by decide +kernel : part f3584 128 48 8=110624478)

private theorem p3584k64 : fixed f3584 128 64=1795414730233 :=
  step p3584k56 (by decide +kernel : part f3584 128 56 8=67739429)

private theorem p3584k72 : fixed f3584 128 72=1795445020153 :=
  step p3584k64 (by decide +kernel : part f3584 128 64 8=30289920)

private theorem p3584k80 : fixed f3584 128 80=1795487278585 :=
  step p3584k72 (by decide +kernel : part f3584 128 72 8=42258432)

private theorem p3584k88 : fixed f3584 128 88=1795544307193 :=
  step p3584k80 (by decide +kernel : part f3584 128 80 8=57028608)

private theorem p3584k96 : fixed f3584 128 96=1795619202553 :=
  step p3584k88 (by decide +kernel : part f3584 128 88 8=74895360)

private theorem p3584k104 : fixed f3584 128 104=1795715356153 :=
  step p3584k96 (by decide +kernel : part f3584 128 96 8=96153600)

private theorem p3584k112 : fixed f3584 128 112=1795836454393 :=
  step p3584k104 (by decide +kernel : part f3584 128 104 8=121098240)

private theorem p3584k120 : fixed f3584 128 120=1795986478585 :=
  step p3584k112 (by decide +kernel : part f3584 128 112 8=150024192)

private theorem p3584k126 : fixed f3584 128 126=13964005497919 :=
  step p3584k120 (by decide +kernel : part f3584 128 120 6=12168019019334)

theorem n3584 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(49219/50000),(99219/100000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 128 126=13964005497919 := f3584_eq ▸ p3584k126

private def f3587 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (606649869969) 640000000), (Rat.mk' (1039221169) 512000), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3587_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f3587 := by decide +kernel

private theorem p3587k8 : fixed f3587 128 8=294658269052 :=
  step (rfl : fixed f3587 128 0=0) (by decide +kernel : part f3587 128 0 8=294658269052)

private theorem p3587k16 : fixed f3587 128 16=1793934243544 :=
  step p3587k8 (by decide +kernel : part f3587 128 8 8=1499275974492)

private theorem p3587k24 : fixed f3587 128 24=2731907716066 :=
  step p3587k16 (by decide +kernel : part f3587 128 16 8=937973472522)

private theorem p3587k32 : fixed f3587 128 32=2917833787547 :=
  step p3587k24 (by decide +kernel : part f3587 128 24 8=185926071481)

private theorem p3587k40 : fixed f3587 128 40=2940729476958 :=
  step p3587k32 (by decide +kernel : part f3587 128 32 8=22895689411)

private theorem p3587k48 : fixed f3587 128 48=2944574407995 :=
  step p3587k40 (by decide +kernel : part f3587 128 40 8=3844931037)

private theorem p3587k56 : fixed f3587 128 56=2947198010086 :=
  step p3587k48 (by decide +kernel : part f3587 128 48 8=2623602091)

private theorem p3587k64 : fixed f3587 128 64=2948250744341 :=
  step p3587k56 (by decide +kernel : part f3587 128 56 8=1052734255)

private theorem p3587k72 : fixed f3587 128 72=2948281034261 :=
  step p3587k64 (by decide +kernel : part f3587 128 64 8=30289920)

private theorem p3587k80 : fixed f3587 128 80=2948323292693 :=
  step p3587k72 (by decide +kernel : part f3587 128 72 8=42258432)

private theorem p3587k88 : fixed f3587 128 88=2948380321301 :=
  step p3587k80 (by decide +kernel : part f3587 128 80 8=57028608)

private theorem p3587k96 : fixed f3587 128 96=2948455216661 :=
  step p3587k88 (by decide +kernel : part f3587 128 88 8=74895360)

private theorem p3587k104 : fixed f3587 128 104=2948551370261 :=
  step p3587k96 (by decide +kernel : part f3587 128 96 8=96153600)

private theorem p3587k112 : fixed f3587 128 112=2948672468501 :=
  step p3587k104 (by decide +kernel : part f3587 128 104 8=121098240)

private theorem p3587k120 : fixed f3587 128 120=2949067211933 :=
  step p3587k112 (by decide +kernel : part f3587 128 112 8=394743432)

private theorem p3587k125 : fixed f3587 128 125=6235259282579 :=
  step p3587k120 (by decide +kernel : part f3587 128 120 5=3286192070646)

theorem n3587 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 128 125=6235259282579 := f3587_eq ▸ p3587k125

private def f3588 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (3095074296249) 2560000000), (Rat.mk' (806841) 320), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3588_eq : frame ⟨⟨(323/160),(9/4)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)=f3588 := by decide +kernel

private theorem p3588k8 : fixed f3588 128 8=269638645125 :=
  step (rfl : fixed f3588 128 0=0) (by decide +kernel : part f3588 128 0 8=269638645125)

private theorem p3588k16 : fixed f3588 128 16=1320863504756 :=
  step p3588k8 (by decide +kernel : part f3588 128 8 8=1051224859631)

private theorem p3588k24 : fixed f3588 128 24=1723752830854 :=
  step p3588k16 (by decide +kernel : part f3588 128 16 8=402889326098)

private theorem p3588k32 : fixed f3588 128 32=1763531322020 :=
  step p3588k24 (by decide +kernel : part f3588 128 24 8=39778491166)

private theorem p3588k40 : fixed f3588 128 40=1765742598973 :=
  step p3588k32 (by decide +kernel : part f3588 128 32 8=2211276953)

private theorem p3588k48 : fixed f3588 128 48=1765927904261 :=
  step p3588k40 (by decide +kernel : part f3588 128 40 8=185305288)

private theorem p3588k56 : fixed f3588 128 56=1766024371634 :=
  step p3588k48 (by decide +kernel : part f3588 128 48 8=96467373)

private theorem p3588k64 : fixed f3588 128 64=1766085302838 :=
  step p3588k56 (by decide +kernel : part f3588 128 56 8=60931204)

private theorem p3588k72 : fixed f3588 128 72=1766115592758 :=
  step p3588k64 (by decide +kernel : part f3588 128 64 8=30289920)

private theorem p3588k80 : fixed f3588 128 80=1766157851190 :=
  step p3588k72 (by decide +kernel : part f3588 128 72 8=42258432)

private theorem p3588k88 : fixed f3588 128 88=1766214879798 :=
  step p3588k80 (by decide +kernel : part f3588 128 80 8=57028608)

private theorem p3588k96 : fixed f3588 128 96=1766289775158 :=
  step p3588k88 (by decide +kernel : part f3588 128 88 8=74895360)

private theorem p3588k104 : fixed f3588 128 104=1766385928758 :=
  step p3588k96 (by decide +kernel : part f3588 128 96 8=96153600)

private theorem p3588k112 : fixed f3588 128 112=1766507026998 :=
  step p3588k104 (by decide +kernel : part f3588 128 104 8=121098240)

private theorem p3588k120 : fixed f3588 128 120=1766657051190 :=
  step p3588k112 (by decide +kernel : part f3588 128 112 8=150024192)

private theorem p3588k126 : fixed f3588 128 126=13409872732227 :=
  step p3588k120 (by decide +kernel : part f3588 128 120 6=11643215681037)

theorem n3588 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(99219/100000),(9961/10000)⟩,⟨(1/6),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (323/1000)) 128 126=13409872732227 := f3588_eq ▸ p3588k126

private def f3593 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (203692489) 160000), (Rat.mk' (10125) 4), (Rat.mk' (1) 6), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f3593_eq : frame ⟨⟨(143/80),(9/4)⟩,⟨(9961/10000),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)=f3593 := by decide +kernel

private theorem p3593k8 : fixed f3593 128 8=263843087979 :=
  step (rfl : fixed f3593 128 0=0) (by decide +kernel : part f3593 128 0 8=263843087979)

private theorem p3593k16 : fixed f3593 128 16=1229185227156 :=
  step p3593k8 (by decide +kernel : part f3593 128 8 8=965342139177)

private theorem p3593k24 : fixed f3593 128 24=1557798713146 :=
  step p3593k16 (by decide +kernel : part f3593 128 16 8=328613485990)

private theorem p3593k32 : fixed f3593 128 32=1585139386164 :=
  step p3593k24 (by decide +kernel : part f3593 128 24 8=27340673018)

private theorem p3593k40 : fixed f3593 128 40=1586387513597 :=
  step p3593k32 (by decide +kernel : part f3593 128 32 8=1248127433)

private theorem p3593k48 : fixed f3593 128 48=1586475994892 :=
  step p3593k40 (by decide +kernel : part f3593 128 40 8=88481295)

private theorem p3593k56 : fixed f3593 128 56=1586521096587 :=
  step p3593k48 (by decide +kernel : part f3593 128 48 8=45101695)

private theorem p3593k64 : fixed f3593 128 64=1586557307508 :=
  step p3593k56 (by decide +kernel : part f3593 128 56 8=36210921)

private theorem p3593k72 : fixed f3593 128 72=1586587597428 :=
  step p3593k64 (by decide +kernel : part f3593 128 64 8=30289920)

private theorem p3593k80 : fixed f3593 128 80=1586629855860 :=
  step p3593k72 (by decide +kernel : part f3593 128 72 8=42258432)

private theorem p3593k88 : fixed f3593 128 88=1586686884468 :=
  step p3593k80 (by decide +kernel : part f3593 128 80 8=57028608)

private theorem p3593k96 : fixed f3593 128 96=1586761779828 :=
  step p3593k88 (by decide +kernel : part f3593 128 88 8=74895360)

private theorem p3593k104 : fixed f3593 128 104=1586857933428 :=
  step p3593k96 (by decide +kernel : part f3593 128 96 8=96153600)

private theorem p3593k112 : fixed f3593 128 112=1586979031668 :=
  step p3593k104 (by decide +kernel : part f3593 128 104 8=121098240)

private theorem p3593k120 : fixed f3593 128 120=1587129055860 :=
  step p3593k112 (by decide +kernel : part f3593 128 112 8=150024192)

private theorem p3593k126 : fixed f3593 128 126=10247694260235 :=
  step p3593k120 (by decide +kernel : part f3593 128 120 6=8660565204375)

theorem n3593 : fixed (frame ⟨⟨(143/80),(9/4)⟩,⟨(9961/10000),1⟩,⟨(1/6),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)) 128 126=10247694260235 := f3593_eq ▸ p3593k126

end Borcea.HighDrift.Light.Medium400
