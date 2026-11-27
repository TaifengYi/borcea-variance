import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.R500

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f4122 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (1377003537) 10240000), (Rat.mk' (508369) 1280), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4122_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(3/16),(1/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4122 := by decide +kernel

private theorem p4122k8 : fixed f4122 16 8=17396952202 :=
  step (rfl : fixed f4122 16 0=0) (by decide +kernel : part f4122 16 0 8=17396952202)

private theorem p4122k11 : fixed f4122 16 11=27563967127 :=
  step p4122k8 (by decide +kernel : part f4122 16 8 3=10167014925)

theorem n4122 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(3/16),(1/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,16,11,0,(21/40),(29/400),0,1⟩ :=
  of_cached_fixed f4122_eq p4122k11 (by decide +kernel)

private def f4124 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 1280000), (Rat.mk' (30375) 64), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4124_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4124 := by decide +kernel

private theorem p4124k8 : fixed f4124 64 8=296487639403 :=
  step (rfl : fixed f4124 64 0=0) (by decide +kernel : part f4124 64 0 8=296487639403)

private theorem p4124k16 : fixed f4124 64 16=1875621670253 :=
  step p4124k8 (by decide +kernel : part f4124 64 8 8=1579134030850)

private theorem p4124k24 : fixed f4124 64 24=3122888847257 :=
  step p4124k16 (by decide +kernel : part f4124 64 16 8=1247267177004)

private theorem p4124k32 : fixed f4124 64 32=3678743077862 :=
  step p4124k24 (by decide +kernel : part f4124 64 24 8=555854230605)

private theorem p4124k40 : fixed f4124 64 40=4485819698254 :=
  step p4124k32 (by decide +kernel : part f4124 64 32 8=807076620392)

private theorem p4124k42 : fixed f4124 64 42=6244239212826 :=
  step p4124k40 (by decide +kernel : part f4124 64 40 2=1758419514572)

theorem n4124 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,42,0,(91/200),(557/10000),0,1⟩ :=
  of_cached_fixed f4124_eq p4124k42 (by decide +kernel)

private def f4125 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 2560000), (Rat.mk' (10125) 16), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4125_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4125 := by decide +kernel

private theorem p4125k8 : fixed f4125 32 8=78978344605 :=
  step (rfl : fixed f4125 32 0=0) (by decide +kernel : part f4125 32 0 8=78978344605)

private theorem p4125k16 : fixed f4125 32 16=105250989855 :=
  step p4125k8 (by decide +kernel : part f4125 32 8 8=26272645250)

private theorem p4125k24 : fixed f4125 32 24=258900923468 :=
  step p4125k16 (by decide +kernel : part f4125 32 16 8=153649933613)

theorem n4125 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,24,0,(21/40),(167/2000),0,1⟩ :=
  of_cached_fixed f4125_eq p4125k24 (by decide +kernel)

private def f4127 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (82726124) 1238769), (Rat.mk' (508369) 1280), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4127_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4127 := by decide +kernel

private theorem p4127k8 : fixed f4127 16 8=24449162291 :=
  step (rfl : fixed f4127 16 0=0) (by decide +kernel : part f4127 16 0 8=24449162291)

private theorem p4127k11 : fixed f4127 16 11=26780088917 :=
  step p4127k8 (by decide +kernel : part f4127 16 8 3=2330926626)

theorem n4127 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,16,11,0,(613/1000),(53/1250),0,1⟩ :=
  of_cached_fixed f4127_eq p4127k11 (by decide +kernel)

private def f4129 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 1280000), (Rat.mk' (30375) 64), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4129_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4129 := by decide +kernel

private theorem p4129k8 : fixed f4129 32 8=71149257187 :=
  step (rfl : fixed f4129 32 0=0) (by decide +kernel : part f4129 32 0 8=71149257187)

private theorem p4129k16 : fixed f4129 32 16=86191121938 :=
  step p4129k8 (by decide +kernel : part f4129 32 8 8=15041864751)

private theorem p4129k21 : fixed f4129 32 21=86279556385 :=
  step p4129k16 (by decide +kernel : part f4129 32 16 5=88434447)

theorem n4129 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,21,0,(531/1000),(557/10000),0,1⟩ :=
  of_cached_fixed f4129_eq p4129k21 (by decide +kernel)

private def f4130 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 2560000), (Rat.mk' (10125) 16), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4130_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4130 := by decide +kernel

private theorem p4130k8 : fixed f4130 32 8=36748395748 :=
  step (rfl : fixed f4130 32 0=0) (by decide +kernel : part f4130 32 0 8=36748395748)

private theorem p4130k16 : fixed f4130 32 16=38354181907 :=
  step p4130k8 (by decide +kernel : part f4130 32 8 8=1605786159)

private theorem p4130k24 : fixed f4130 32 24=178872417011 :=
  step p4130k16 (by decide +kernel : part f4130 32 16 8=140518235104)

theorem n4130 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,24,0,(613/1000),(167/2000),0,1⟩ :=
  of_cached_fixed f4130_eq p4130k24 (by decide +kernel)

private def f4132 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (82726124) 1238769), (Rat.mk' (508369) 1280), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4132_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4132 := by decide +kernel

private theorem p4132k8 : fixed f4132 16 8=12202342965 :=
  step (rfl : fixed f4132 16 0=0) (by decide +kernel : part f4132 16 0 8=12202342965)

private theorem p4132k11 : fixed f4132 16 11=12247425788 :=
  step p4132k8 (by decide +kernel : part f4132 16 8 3=45082823)

theorem n4132 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(1/8),(1/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,16,11,0,1,(53/1250),0,1⟩ :=
  of_cached_fixed f4132_eq p4132k11 (by decide +kernel)

private def f4134 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 1280000), (Rat.mk' (30375) 64), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4134_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4134 := by decide +kernel

private theorem p4134k8 : fixed f4134 32 8=42568238288 :=
  step (rfl : fixed f4134 32 0=0) (by decide +kernel : part f4134 32 0 8=42568238288)

private theorem p4134k16 : fixed f4134 32 16=45056907850 :=
  step p4134k8 (by decide +kernel : part f4134 32 8 8=2488669562)

private theorem p4134k21 : fixed f4134 32 21=45058633289 :=
  step p4134k16 (by decide +kernel : part f4134 32 16 5=1725439)

theorem n4134 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,21,0,1,(557/10000),0,1⟩ :=
  of_cached_fixed f4134_eq p4134k21 (by decide +kernel)

private def f4135 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 2560000), (Rat.mk' (10125) 16), (Rat.mk' (3) 4), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4135_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4135 := by decide +kernel

private theorem p4135k8 : fixed f4135 32 8=20868730939 :=
  step (rfl : fixed f4135 32 0=0) (by decide +kernel : part f4135 32 0 8=20868730939)

private theorem p4135k16 : fixed f4135 32 16=21010822634 :=
  step p4135k8 (by decide +kernel : part f4135 32 8 8=142091695)

private theorem p4135k24 : fixed f4135 32 24=161529003783 :=
  step p4135k16 (by decide +kernel : part f4135 32 16 8=140518181149)

theorem n4135 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/16),(1/4)⟩,⟨(3/4),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,24,0,1,(167/2000),0,1⟩ :=
  of_cached_fixed f4135_eq p4135k24 (by decide +kernel)

private def f4139 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (20681531) 160000), (Rat.mk' (4605363) 10240), (Rat.mk' (7) 20), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4139_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4139 := by decide +kernel

private theorem p4139k8 : fixed f4139 64 8=285354310960 :=
  step (rfl : fixed f4139 64 0=0) (by decide +kernel : part f4139 64 0 8=285354310960)

private theorem p4139k16 : fixed f4139 64 16=1642954773675 :=
  step p4139k8 (by decide +kernel : part f4139 64 8 8=1357600462715)

private theorem p4139k24 : fixed f4139 64 24=2511135215389 :=
  step p4139k16 (by decide +kernel : part f4139 64 16 8=868180441714)

private theorem p4139k32 : fixed f4139 64 32=2790488782697 :=
  step p4139k24 (by decide +kernel : part f4139 64 24 8=279353567308)

private theorem p4139k40 : fixed f4139 64 40=2994329677626 :=
  step p4139k32 (by decide +kernel : part f4139 64 32 8=203840894929)

private theorem p4139k48 : fixed f4139 64 48=4817761445084 :=
  step p4139k40 (by decide +kernel : part f4139 64 40 8=1823431767458)

private theorem p4139k50 : fixed f4139 64 50=5867473069895 :=
  step p4139k48 (by decide +kernel : part f4139 64 48 2=1049711624811)

theorem n4139 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,50,0,1,(821/10000),0,1⟩ :=
  of_cached_fixed f4139_eq p4139k50 (by decide +kernel)

private def f4140 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (459001179) 2560000), (Rat.mk' (1525107) 2560), (Rat.mk' (7) 20), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4140_eq : frame ((⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4140 := by decide +kernel

private theorem p4140k8 : fixed f4140 32 8=76837294925 :=
  step (rfl : fixed f4140 32 0=0) (by decide +kernel : part f4140 32 0 8=76837294925)

private theorem p4140k16 : fixed f4140 32 16=100573300583 :=
  step p4140k8 (by decide +kernel : part f4140 32 8 8=23736005658)

private theorem p4140k24 : fixed f4140 32 24=143908203001 :=
  step p4140k16 (by decide +kernel : part f4140 32 16 8=43334902418)

private theorem p4140k26 : fixed f4140 32 26=212825794903 :=
  step p4140k24 (by decide +kernel : part f4140 32 24 2=68917591902)

theorem n4140 : priced ⟨⟨⟨(1239/800),(713/400)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,26,0,1,(967/10000),0,1⟩ :=
  of_cached_fixed f4140_eq p4140k26 (by decide +kernel)

private def f4141 : Frame := ⟨(Rat.mk' (713) 400), (Rat.mk' (62044593) 320000), (Rat.mk' (508369) 640), (Rat.mk' (7) 20), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4141_eq : frame ((⟨⟨⟨(263/200),(713/400)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4141 := by decide +kernel

private theorem p4141k8 : fixed f4141 64 8=238554590765 :=
  step (rfl : fixed f4141 64 0=0) (by decide +kernel : part f4141 64 0 8=238554590765)

private theorem p4141k16 : fixed f4141 64 16=919793154046 :=
  step p4141k8 (by decide +kernel : part f4141 64 8 8=681238563281)

private theorem p4141k24 : fixed f4141 64 24=1093511363601 :=
  step p4141k16 (by decide +kernel : part f4141 64 16 8=173718209555)

private theorem p4141k32 : fixed f4141 64 32=1111191848113 :=
  step p4141k24 (by decide +kernel : part f4141 64 24 8=17680484512)

private theorem p4141k40 : fixed f4141 64 40=1117569062022 :=
  step p4141k32 (by decide +kernel : part f4141 64 32 8=6377213909)

private theorem p4141k48 : fixed f4141 64 48=1297621930528 :=
  step p4141k40 (by decide +kernel : part f4141 64 40 8=180052868506)

private theorem p4141k56 : fixed f4141 64 56=3060318853999 :=
  step p4141k48 (by decide +kernel : part f4141 64 48 8=1762696923471)

private theorem p4141k57 : fixed f4141 64 57=4129578441424 :=
  step p4141k56 (by decide +kernel : part f4141 64 56 1=1069259587425)

theorem n4141 : priced ⟨⟨⟨(263/200),(713/400)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,57,0,1,(77/625),0,1⟩ :=
  of_cached_fixed f4141_eq p4141k57 (by decide +kernel)

private def f4143 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (152002331) 640000), (Rat.mk' (30375) 32), (Rat.mk' (7) 20), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4143_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4143 := by decide +kernel

private theorem p4143k8 : fixed f4143 64 8=212794168310 :=
  step (rfl : fixed f4143 64 0=0) (by decide +kernel : part f4143 64 0 8=212794168310)

private theorem p4143k16 : fixed f4143 64 16=660174891827 :=
  step p4143k8 (by decide +kernel : part f4143 64 8 8=447380723517)

private theorem p4143k24 : fixed f4143 64 24=724080540504 :=
  step p4143k16 (by decide +kernel : part f4143 64 16 8=63905648677)

private theorem p4143k32 : fixed f4143 64 32=727231368818 :=
  step p4143k24 (by decide +kernel : part f4143 64 24 8=3150828314)

private theorem p4143k40 : fixed f4143 64 40=728208282458 :=
  step p4143k32 (by decide +kernel : part f4143 64 32 8=976913640)

private theorem p4143k48 : fixed f4143 64 48=898865105156 :=
  step p4143k40 (by decide +kernel : part f4143 64 40 8=170656822698)

private theorem p4143k55 : fixed f4143 64 55=1720575717869 :=
  step p4143k48 (by decide +kernel : part f4143 64 48 7=821710612713)

theorem n4143 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(1/4),(3/8)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,64,55,0,1,(557/5000),0,1⟩ :=
  of_cached_fixed f4143_eq p4143k55 (by decide +kernel)

private def f4144 : Frame := ⟨(Rat.mk' (9) 4), (Rat.mk' (456006993) 1280000), (Rat.mk' (10125) 8), (Rat.mk' (7) 20), (Rat.mk' (4) 1), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4144_eq : frame ((⟨⟨⟨(713/400),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4144 := by decide +kernel

private theorem p4144k8 : fixed f4144 32 8=24760000125 :=
  step (rfl : fixed f4144 32 0=0) (by decide +kernel : part f4144 32 0 8=24760000125)

private theorem p4144k16 : fixed f4144 32 16=25196664326 :=
  step p4144k8 (by decide +kernel : part f4144 32 8 8=436664201)

private theorem p4144k24 : fixed f4144 32 24=25693523400 :=
  step p4144k16 (by decide +kernel : part f4144 32 16 8=496859074)

private theorem p4144k29 : fixed f4144 32 29=59467441626 :=
  step p4144k24 (by decide +kernel : part f4144 32 24 5=33773918226)

theorem n4144 : priced ⟨⟨⟨(713/400),(9/4)⟩,⟨(3/8),(1/2)⟩,⟨(7/20),4⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.ordinary,32,29,0,1,(1671/10000),0,1⟩ :=
  of_cached_fixed f4144_eq p4144k29 (by decide +kernel)

private def f4150 : Frame := ⟨(Rat.mk' (1239) 800), (Rat.mk' (20681531) 80000), (Rat.mk' (4605363) 5120), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f4150_eq : frame ((⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f4150 := by decide +kernel

private theorem p4150k8 : fixed f4150 64 8=199530842789 :=
  step (rfl : fixed f4150 64 0=0) (by decide +kernel : part f4150 64 0 8=199530842789)

private theorem p4150k16 : fixed f4150 64 16=555472257228 :=
  step p4150k8 (by decide +kernel : part f4150 64 8 8=355941414439)

private theorem p4150k24 : fixed f4150 64 24=591748867787 :=
  step p4150k16 (by decide +kernel : part f4150 64 16 8=36276610559)

private theorem p4150k32 : fixed f4150 64 32=592827093349 :=
  step p4150k24 (by decide +kernel : part f4150 64 24 8=1078225562)

private theorem p4150k40 : fixed f4150 64 40=592969871699 :=
  step p4150k32 (by decide +kernel : part f4150 64 32 8=142778350)

private theorem p4150k48 : fixed f4150 64 48=597741905249 :=
  step p4150k40 (by decide +kernel : part f4150 64 40 8=4772033550)

private theorem p4150k56 : fixed f4150 64 56=696448189664 :=
  step p4150k48 (by decide +kernel : part f4150 64 48 8=98706284415)

private theorem p4150k59 : fixed f4150 64 59=1598173990934 :=
  step p4150k56 (by decide +kernel : part f4150 64 56 3=901725801270)

theorem n4150 : priced ⟨⟨⟨(263/200),(1239/800)⟩,⟨(1/2),(3/4)⟩,⟨(7/20),(11/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,64,59,0,(909/1000),(1643/10000),0,1⟩ :=
  of_cached_fixed f4150_eq p4150k59 (by decide +kernel)

end Borcea.HighDrift.Light.R500
