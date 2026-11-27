import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3713 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3713k8 : fixed f3713 16 8=34182715789 :=
  step (rfl : fixed f3713 16 0=0) (by decide +kernel : part f3713 16 0 8=34182715789)

private theorem p3713k15 : fixed f3713 16 15=43914249985 :=
  step p3713k8 (by decide +kernel : part f3713 16 8 7=9731534196)

theorem n3713 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,1,2⟩ ⟨.radial,16,15,0,1,(2169/10000),0,1⟩ :=
  of_fixed p3713k15 (by decide +kernel)

private def f3714 : Frame := frame ((⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3714k8 : fixed f3714 64 8=332027655480 :=
  step (rfl : fixed f3714 64 0=0) (by decide +kernel : part f3714 64 0 8=332027655480)

private theorem p3714k16 : fixed f3714 64 16=2733403026887 :=
  step p3714k8 (by decide +kernel : part f3714 64 8 8=2401375371407)

private theorem p3714k24 : fixed f3714 64 24=5349981496647 :=
  step p3714k16 (by decide +kernel : part f3714 64 16 8=2616578469760)

private theorem p3714k32 : fixed f3714 64 32=6281260589453 :=
  step p3714k24 (by decide +kernel : part f3714 64 24 8=931279092806)

private theorem p3714k40 : fixed f3714 64 40=6443782241239 :=
  step p3714k32 (by decide +kernel : part f3714 64 32 8=162521651786)

private theorem p3714k48 : fixed f3714 64 48=6470111035722 :=
  step p3714k40 (by decide +kernel : part f3714 64 40 8=26328794483)

private theorem p3714k56 : fixed f3714 64 56=6497912226699 :=
  step p3714k48 (by decide +kernel : part f3714 64 48 8=27801190977)

private theorem p3714k60 : fixed f3714 64 60=6929133128379 :=
  step p3714k56 (by decide +kernel : part f3714 64 56 4=431220901680)

theorem n3714 : priced ⟨⟨⟨(6211/12500),(13883/25000)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,2,0⟩ ⟨.radial,64,60,0,1,(1203/10000),0,1⟩ :=
  of_fixed p3714k60 (by decide +kernel)

private def f3716 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3716k8 : fixed f3716 32 8=153432501829 :=
  step (rfl : fixed f3716 32 0=0) (by decide +kernel : part f3716 32 0 8=153432501829)

private theorem p3716k16 : fixed f3716 32 16=289585277325 :=
  step p3716k8 (by decide +kernel : part f3716 32 8 8=136152775496)

private theorem p3716k24 : fixed f3716 32 24=292664376761 :=
  step p3716k16 (by decide +kernel : part f3716 32 16 8=3079099436)

private theorem p3716k30 : fixed f3716 32 30=762509767847 :=
  step p3716k24 (by decide +kernel : part f3716 32 24 6=469845391086)

theorem n3716 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,1,2⟩ ⟨.radial,32,30,0,1,(152/625),0,1⟩ :=
  of_fixed p3716k30 (by decide +kernel)

private def f3718 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,2,4⟩ : Slab).box) 0

private theorem p3718k8 : fixed f3718 32 8=153432501829 :=
  step (rfl : fixed f3718 32 0=0) (by decide +kernel : part f3718 32 0 8=153432501829)

private theorem p3718k16 : fixed f3718 32 16=289585277325 :=
  step p3718k8 (by decide +kernel : part f3718 32 8 8=136152775496)

private theorem p3718k24 : fixed f3718 32 24=292664376761 :=
  step p3718k16 (by decide +kernel : part f3718 32 16 8=3079099436)

private theorem p3718k30 : fixed f3718 32 30=762509767847 :=
  step p3718k24 (by decide +kernel : part f3718 32 24 6=469845391086)

theorem n3718 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,2,4⟩ ⟨.radial,32,30,0,1,(473/2000),0,1⟩ :=
  of_fixed p3718k30 (by decide +kernel)

private def f3719 : Frame := frame ((⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,4,0⟩ : Slab).box) 0

private theorem p3719k8 : fixed f3719 64 8=315142227097 :=
  step (rfl : fixed f3719 64 0=0) (by decide +kernel : part f3719 64 0 8=315142227097)

private theorem p3719k16 : fixed f3719 64 16=2236852919912 :=
  step p3719k8 (by decide +kernel : part f3719 64 8 8=1921710692815)

private theorem p3719k24 : fixed f3719 64 24=3757665933276 :=
  step p3719k16 (by decide +kernel : part f3719 64 16 8=1520813013364)

private theorem p3719k32 : fixed f3719 64 32=4095759222489 :=
  step p3719k24 (by decide +kernel : part f3719 64 24 8=338093289213)

private theorem p3719k40 : fixed f3719 64 40=4129327396125 :=
  step p3719k32 (by decide +kernel : part f3719 64 32 8=33568173636)

private theorem p3719k48 : fixed f3719 64 48=4132903047190 :=
  step p3719k40 (by decide +kernel : part f3719 64 40 8=3575651065)

private theorem p3719k56 : fixed f3719 64 56=4145741216625 :=
  step p3719k48 (by decide +kernel : part f3719 64 48 8=12838169435)

private theorem p3719k60 : fixed f3719 64 60=7945582276999 :=
  step p3719k56 (by decide +kernel : part f3719 64 56 4=3799841060374)

theorem n3719 : priced ⟨⟨⟨(13883/25000),(491/800)⟩,⟨(31/32),1⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,(1/2)⟩⟩,4,0⟩ ⟨.radial,64,60,0,1,(84/625),0,1⟩ :=
  of_fixed p3719k60 (by decide +kernel)

private def f3726 : Frame := frame ((⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(31/32),(97657/100000)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3726k8 : fixed f3726 64 8=333238496709 :=
  step (rfl : fixed f3726 64 0=0) (by decide +kernel : part f3726 64 0 8=333238496709)

private theorem p3726k16 : fixed f3726 64 16=2884372391893 :=
  step p3726k8 (by decide +kernel : part f3726 64 8 8=2551133895184)

private theorem p3726k24 : fixed f3726 64 24=6531816482959 :=
  step p3726k16 (by decide +kernel : part f3726 64 16 8=3647444091066)

private theorem p3726k32 : fixed f3726 64 32=9446525309724 :=
  step p3726k24 (by decide +kernel : part f3726 64 24 8=2914708826765)

private theorem p3726k40 : fixed f3726 64 40=12574951746805 :=
  step p3726k32 (by decide +kernel : part f3726 64 32 8=3128426437081)

private theorem p3726k48 : fixed f3726 64 48=14715937033594 :=
  step p3726k40 (by decide +kernel : part f3726 64 40 8=2140985286789)

private theorem p3726k56 : fixed f3726 64 56=22567356331189 :=
  step p3726k48 (by decide +kernel : part f3726 64 48 8=7851419297595)

theorem n3726 : priced ⟨⟨⟨(6211/12500),(5261/10000)⟩,⟨(31/32),(97657/100000)⟩,⟨(7/20),(11/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,64,56,0,1,(1203/10000),0,1⟩ :=
  of_fixed p3726k56 (by decide +kernel)

private def f3730 : Frame := frame ((⟨⟨⟨(6211/12500),(51149/100000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3730k8 : fixed f3730 128 8=388298524141 :=
  step (rfl : fixed f3730 128 0=0) (by decide +kernel : part f3730 128 0 8=388298524141)

private theorem p3730k16 : fixed f3730 128 16=5212585647575 :=
  step p3730k8 (by decide +kernel : part f3730 128 8 8=4824287123434)

private theorem p3730k24 : fixed f3730 128 24=19953009017191 :=
  step p3730k16 (by decide +kernel : part f3730 128 16 8=14740423369616)

private theorem p3730k32 : fixed f3730 128 32=44128626202579 :=
  step p3730k24 (by decide +kernel : part f3730 128 24 8=24175617185388)

private theorem p3730k40 : fixed f3730 128 40=71962887080325 :=
  step p3730k32 (by decide +kernel : part f3730 128 32 8=27834260877746)

private theorem p3730k48 : fixed f3730 128 48=98032969483592 :=
  step p3730k40 (by decide +kernel : part f3730 128 40 8=26070082403267)

private theorem p3730k56 : fixed f3730 128 56=120294218980323 :=
  step p3730k48 (by decide +kernel : part f3730 128 48 8=22261249496731)

private theorem p3730k64 : fixed f3730 128 64=139594504486532 :=
  step p3730k56 (by decide +kernel : part f3730 128 56 8=19300285506209)

private theorem p3730k72 : fixed f3730 128 72=158607599739744 :=
  step p3730k64 (by decide +kernel : part f3730 128 64 8=19013095253212)

private theorem p3730k80 : fixed f3730 128 80=182298393768750 :=
  step p3730k72 (by decide +kernel : part f3730 128 72 8=23690794029006)

private theorem p3730k88 : fixed f3730 128 88=195939381882450 :=
  step p3730k80 (by decide +kernel : part f3730 128 80 8=13640988113700)

private theorem p3730k96 : fixed f3730 128 96=207787744496782 :=
  step p3730k88 (by decide +kernel : part f3730 128 88 8=11848362614332)

private theorem p3730k104 : fixed f3730 128 104=229860790347280 :=
  step p3730k96 (by decide +kernel : part f3730 128 96 8=22073045850498)

private theorem p3730k112 : fixed f3730 128 112=298115601010159 :=
  step p3730k104 (by decide +kernel : part f3730 128 104 8=68254810662879)

private theorem p3730k115 : fixed f3730 128 115=367629509842335 :=
  step p3730k112 (by decide +kernel : part f3730 128 112 3=69513908832176)

theorem n3730 : priced ⟨⟨⟨(6211/12500),(51149/100000)⟩,⟨(97657/100000),(49219/50000)⟩,⟨(7/20),(9/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩,1,0⟩ ⟨.gaussian,128,115,0,(471/500),(1213/10000),0,1⟩ :=
  of_fixed p3730k115 (by decide +kernel)

end Borcea.HighDrift.Light.L299
