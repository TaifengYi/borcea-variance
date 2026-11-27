import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3699 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3699k8 : fixed f3699 32 8=190277798551 :=
  step (rfl : fixed f3699 32 0=0) (by decide +kernel : part f3699 32 0 8=190277798551)

private theorem p3699k16 : fixed f3699 32 16=630370570672 :=
  step p3699k8 (by decide +kernel : part f3699 32 8 8=440092772121)

private theorem p3699k24 : fixed f3699 32 24=1077212736620 :=
  step p3699k16 (by decide +kernel : part f3699 32 16 8=446842165948)

private theorem p3699k25 : fixed f3699 32 25=1169462016211 :=
  step p3699k24 (by decide +kernel : part f3699 32 24 1=92249279591)

theorem n3699 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,25,0,(491/500),(931/10000),0,1⟩ :=
  of_fixed p3699k25 (by decide +kernel)

private def f3702 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3702k8 : fixed f3702 128 8=390564623820 :=
  step (rfl : fixed f3702 128 0=0) (by decide +kernel : part f3702 128 0 8=390564623820)

private theorem p3702k16 : fixed f3702 128 16=5342048431633 :=
  step p3702k8 (by decide +kernel : part f3702 128 8 8=4951483807813)

private theorem p3702k24 : fixed f3702 128 24=21048116980053 :=
  step p3702k16 (by decide +kernel : part f3702 128 16 8=15706068548420)

private theorem p3702k32 : fixed f3702 128 32=48218778142106 :=
  step p3702k24 (by decide +kernel : part f3702 128 24 8=27170661162053)

private theorem p3702k40 : fixed f3702 128 40=81623497918199 :=
  step p3702k32 (by decide +kernel : part f3702 128 32 8=33404719776093)

private theorem p3702k48 : fixed f3702 128 48=115275344839626 :=
  step p3702k40 (by decide +kernel : part f3702 128 40 8=33651846921427)

private theorem p3702k56 : fixed f3702 128 56=146202387815425 :=
  step p3702k48 (by decide +kernel : part f3702 128 48 8=30927042975799)

private theorem p3702k64 : fixed f3702 128 64=174846252550701 :=
  step p3702k56 (by decide +kernel : part f3702 128 56 8=28643864735276)

private theorem p3702k72 : fixed f3702 128 72=204472091274528 :=
  step p3702k64 (by decide +kernel : part f3702 128 64 8=29625838723827)

private theorem p3702k80 : fixed f3702 128 80=242469336611163 :=
  step p3702k72 (by decide +kernel : part f3702 128 72 8=37997245336635)

private theorem p3702k88 : fixed f3702 128 88=268413449883288 :=
  step p3702k80 (by decide +kernel : part f3702 128 80 8=25944113272125)

private theorem p3702k96 : fixed f3702 128 96=293805503996063 :=
  step p3702k88 (by decide +kernel : part f3702 128 88 8=25392054112775)

private theorem p3702k99 : fixed f3702 128 99=307120830709948 :=
  step p3702k96 (by decide +kernel : part f3702 128 96 3=13315326713885)

theorem n3702 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,99,0,1,(543/5000),0,1⟩ :=
  of_fixed p3702k99 (by decide +kernel)

private def f3703 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3703k8 : fixed f3703 32 8=178094729181 :=
  step (rfl : fixed f3703 32 0=0) (by decide +kernel : part f3703 32 0 8=178094729181)

private theorem p3703k16 : fixed f3703 32 16=530922711151 :=
  step p3703k8 (by decide +kernel : part f3703 32 8 8=352827981970)

private theorem p3703k24 : fixed f3703 32 24=834414711911 :=
  step p3703k16 (by decide +kernel : part f3703 32 16 8=303492000760)

private theorem p3703k26 : fixed f3703 32 26=988915441949 :=
  step p3703k24 (by decide +kernel : part f3703 32 24 2=154500730038)

theorem n3703 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,26,0,1,(607/5000),0,1⟩ :=
  of_fixed p3703k26 (by decide +kernel)

private def f3707 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3707k8 : fixed f3707 128 8=389199158221 :=
  step (rfl : fixed f3707 128 0=0) (by decide +kernel : part f3707 128 0 8=389199158221)

private theorem p3707k16 : fixed f3707 128 16=5263512099624 :=
  step p3707k8 (by decide +kernel : part f3707 128 8 8=4874312941403)

private theorem p3707k24 : fixed f3707 128 24=20379091569335 :=
  step p3707k16 (by decide +kernel : part f3707 128 16 8=15115579469711)

private theorem p3707k32 : fixed f3707 128 32=45700129603827 :=
  step p3707k24 (by decide +kernel : part f3707 128 24 8=25321038034492)

private theorem p3707k40 : fixed f3707 128 40=75625206014665 :=
  step p3707k32 (by decide +kernel : part f3707 128 32 8=29925076410838)

private theorem p3707k48 : fixed f3707 128 48=104483915302091 :=
  step p3707k40 (by decide +kernel : part f3707 128 40 8=28858709287426)

private theorem p3707k56 : fixed f3707 128 56=129870892372949 :=
  step p3707k48 (by decide +kernel : part f3707 128 48 8=25386977070858)

private theorem p3707k64 : fixed f3707 128 64=152489828456035 :=
  step p3707k56 (by decide +kernel : part f3707 128 56 8=22618936083086)

private theorem p3707k72 : fixed f3707 128 72=175246425907452 :=
  step p3707k64 (by decide +kernel : part f3707 128 64 8=22756597451417)

private theorem p3707k80 : fixed f3707 128 80=204153502925225 :=
  step p3707k72 (by decide +kernel : part f3707 128 72 8=28907077017773)

private theorem p3707k88 : fixed f3707 128 88=222964447600502 :=
  step p3707k80 (by decide +kernel : part f3707 128 80 8=18810944675277)

private theorem p3707k96 : fixed f3707 128 96=240832515285277 :=
  step p3707k88 (by decide +kernel : part f3707 128 88 8=17868067684775)

private theorem p3707k104 : fixed f3707 128 104=273722408854036 :=
  step p3707k96 (by decide +kernel : part f3707 128 96 8=32889893568759)

private theorem p3707k110 : fixed f3707 128 110=333201656455538 :=
  step p3707k104 (by decide +kernel : part f3707 128 104 6=59479247601502)

theorem n3707 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,128,110,0,1,(291/2500),0,1⟩ :=
  of_fixed p3707k110 (by decide +kernel)

private def f3708 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3708k8 : fixed f3708 64 8=319358097441 :=
  step (rfl : fixed f3708 64 0=0) (by decide +kernel : part f3708 64 0 8=319358097441)

private theorem p3708k16 : fixed f3708 64 16=2460237399224 :=
  step p3708k8 (by decide +kernel : part f3708 64 8 8=2140879301783)

private theorem p3708k24 : fixed f3708 64 24=4906646610978 :=
  step p3708k16 (by decide +kernel : part f3708 64 16 8=2446409211754)

private theorem p3708k32 : fixed f3708 64 32=6416232876334 :=
  step p3708k24 (by decide +kernel : part f3708 64 24 8=1509586265356)

private theorem p3708k40 : fixed f3708 64 40=7806471632740 :=
  step p3708k32 (by decide +kernel : part f3708 64 32 8=1390238756406)

private theorem p3708k48 : fixed f3708 64 48=8855691731434 :=
  step p3708k40 (by decide +kernel : part f3708 64 40 8=1049220098694)

private theorem p3708k55 : fixed f3708 64 55=12032190520115 :=
  step p3708k48 (by decide +kernel : part f3708 64 48 7=3176498788681)

theorem n3708 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨299,400⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,55,0,1,(1301/10000),0,1⟩ :=
  of_fixed p3708k55 (by decide +kernel)

private def f3709 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3709k8 : fixed f3709 32 8=158437047995 :=
  step (rfl : fixed f3709 32 0=0) (by decide +kernel : part f3709 32 0 8=158437047995)

private theorem p3709k16 : fixed f3709 32 16=398006318346 :=
  step p3709k8 (by decide +kernel : part f3709 32 8 8=239569270351)

private theorem p3709k24 : fixed f3709 32 24=549714941269 :=
  step p3709k16 (by decide +kernel : part f3709 32 16 8=151708622923)

private theorem p3709k28 : fixed f3709 32 28=895108249610 :=
  step p3709k24 (by decide +kernel : part f3709 32 24 4=345393308341)

theorem n3709 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(15/16),(31/32)⟩,⟨(7/20),(11/20)⟩,⟨400,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,32,28,0,1,(291/2500),0,1⟩ :=
  of_fixed p3709k28 (by decide +kernel)

end Borcea.HighDrift.Light.L299
