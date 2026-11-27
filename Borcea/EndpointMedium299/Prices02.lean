import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Remaining299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f1584 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (49750279509) 640000000), (Rat.mk' (2658742969) 25000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (2576571) 4000000)⟩

private theorem f1584_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4557/5000)=f1584 := by decide +kernel

private theorem p1584k8 : fixed f1584 128 8=398781869299 :=
  step (rfl : fixed f1584 128 0=0) (by decide +kernel : part f1584 128 0 8=398781869299)

private theorem p1584k16 : fixed f1584 128 16=5832610841317 :=
  step p1584k8 (by decide +kernel : part f1584 128 8 8=5433828972018)

private theorem p1584k24 : fixed f1584 128 24=25460192281299 :=
  step p1584k16 (by decide +kernel : part f1584 128 16 8=19627581439982)

private theorem p1584k32 : fixed f1584 128 32=65900939005545 :=
  step p1584k24 (by decide +kernel : part f1584 128 24 8=40440746724246)

private theorem p1584k40 : fixed f1584 128 40=126303506817677 :=
  step p1584k32 (by decide +kernel : part f1584 128 32 8=60402567812132)

private theorem p1584k48 : fixed f1584 128 48=199142155415836 :=
  step p1584k40 (by decide +kernel : part f1584 128 40 8=72838648598159)

private theorem p1584k56 : fixed f1584 128 56=274570029131288 :=
  step p1584k48 (by decide +kernel : part f1584 128 48 8=75427873715452)

private theorem p1584k64 : fixed f1584 128 64=344310843068564 :=
  step p1584k56 (by decide +kernel : part f1584 128 56 8=69740813937276)

private theorem p1584k72 : fixed f1584 128 72=403117739344148 :=
  step p1584k64 (by decide +kernel : part f1584 128 64 8=58806896275584)

private theorem p1584k80 : fixed f1584 128 80=436898479452370 :=
  step p1584k72 (by decide +kernel : part f1584 128 72 8=33780740108222)

private theorem p1584k88 : fixed f1584 128 88=446170174063426 :=
  step p1584k80 (by decide +kernel : part f1584 128 80 8=9271694611056)

private theorem p1584k96 : fixed f1584 128 96=453936140360132 :=
  step p1584k88 (by decide +kernel : part f1584 128 88 8=7765966296706)

private theorem p1584k104 : fixed f1584 128 104=462077064061838 :=
  step p1584k96 (by decide +kernel : part f1584 128 96 8=8140923701706)

private theorem p1584k112 : fixed f1584 128 112=464799625914004 :=
  step p1584k104 (by decide +kernel : part f1584 128 104 8=2722561852166)

private theorem p1584k120 : fixed f1584 128 120=465344994217697 :=
  step p1584k112 (by decide +kernel : part f1584 128 112 8=545368303693)

private theorem p1584k128 : fixed f1584 128 128=465401379420309 :=
  step p1584k120 (by decide +kernel : part f1584 128 120 8=56385202612)

theorem n1584 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(1/6),(17/80)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4557/5000)) 128 128=465401379420309 := f1584_eq ▸ p1584k128

private def f1587 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (49750279509) 640000000), (Rat.mk' (2658742969) 25000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (3915326979) 5000000000)⟩

private theorem f1587_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8971/10000)=f1587 := by decide +kernel

private theorem p1587k8 : fixed f1587 64 8=357859576828 :=
  step (rfl : fixed f1587 64 0=0) (by decide +kernel : part f1587 64 0 8=357859576828)

private theorem p1587k16 : fixed f1587 64 16=3786622336196 :=
  step p1587k8 (by decide +kernel : part f1587 64 8 8=3428762759368)

private theorem p1587k24 : fixed f1587 64 24=10759357312490 :=
  step p1587k16 (by decide +kernel : part f1587 64 16 8=6972734976294)

private theorem p1587k32 : fixed f1587 64 32=18340424184455 :=
  step p1587k24 (by decide +kernel : part f1587 64 24 8=7581066871965)

private theorem p1587k40 : fixed f1587 64 40=24162812899243 :=
  step p1587k32 (by decide +kernel : part f1587 64 32 8=5822388714788)

private theorem p1587k48 : fixed f1587 64 48=25484370529926 :=
  step p1587k40 (by decide +kernel : part f1587 64 40 8=1321557630683)

private theorem p1587k56 : fixed f1587 64 56=27326300208957 :=
  step p1587k48 (by decide +kernel : part f1587 64 48 8=1841929679031)

private theorem p1587k64 : fixed f1587 64 64=27593982188660 :=
  step p1587k56 (by decide +kernel : part f1587 64 56 8=267681979703)

theorem n1587 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (8971/10000)) 64 64=27593982188660 := f1587_eq ▸ p1587k64

private def f1590 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (470026099257) 8000000000), (Rat.mk' (2658742969) 25000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1590_eq : frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8839/10000)=f1590 := by decide +kernel

private theorem p1590k8 : fixed f1590 64 8=361111961886 :=
  step (rfl : fixed f1590 64 0=0) (by decide +kernel : part f1590 64 0 8=361111961886)

private theorem p1590k16 : fixed f1590 64 16=3827687063406 :=
  step p1590k8 (by decide +kernel : part f1590 64 8 8=3466575101520)

private theorem p1590k24 : fixed f1590 64 24=10280717986197 :=
  step p1590k16 (by decide +kernel : part f1590 64 16 8=6453030922791)

private theorem p1590k32 : fixed f1590 64 32=15404269422238 :=
  step p1590k24 (by decide +kernel : part f1590 64 24 8=5123551436041)

private theorem p1590k40 : fixed f1590 64 40=17951932176397 :=
  step p1590k32 (by decide +kernel : part f1590 64 32 8=2547662754159)

private theorem p1590k48 : fixed f1590 64 48=19317446758384 :=
  step p1590k40 (by decide +kernel : part f1590 64 40 8=1365514581987)

private theorem p1590k56 : fixed f1590 64 56=22660767215026 :=
  step p1590k48 (by decide +kernel : part f1590 64 48 8=3343320456642)

private theorem p1590k61 : fixed f1590 64 61=28471921952300 :=
  step p1590k56 (by decide +kernel : part f1590 64 56 5=5811154737274)

theorem n1590 : fixed (frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8839/10000)) 64 61=28471921952300 := f1590_eq ▸ p1590k61

private def f1591 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (470026099257) 8000000000), (Rat.mk' (2658742969) 25000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1591_eq : frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2179/2500)=f1591 := by decide +kernel

private theorem p1591k8 : fixed f1591 32 8=230361532054 :=
  step (rfl : fixed f1591 32 0=0) (by decide +kernel : part f1591 32 0 8=230361532054)

private theorem p1591k16 : fixed f1591 32 16=796757224254 :=
  step p1591k8 (by decide +kernel : part f1591 32 8 8=566395692200)

private theorem p1591k24 : fixed f1591 32 24=912774325773 :=
  step p1591k16 (by decide +kernel : part f1591 32 16 8=116017101519)

private theorem p1591k30 : fixed f1591 32 30=1281819240042 :=
  step p1591k24 (by decide +kernel : part f1591 32 24 6=369044914269)

theorem n1591 : fixed (frame ⟨⟨(22891/50000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (2179/2500)) 32 30=1281819240042 := f1591_eq ▸ p1591k30

private def f1629 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (2125047653313) 32000000000), (Rat.mk' (34563658597) 400000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4610091771) 5000000000)⟩

private theorem f1629_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (8839/10000)=f1629 := by decide +kernel

private theorem p1629k8 : fixed f1629 128 8=395183688504 :=
  step (rfl : fixed f1629 128 0=0) (by decide +kernel : part f1629 128 0 8=395183688504)

private theorem p1629k16 : fixed f1629 128 16=5617030256652 :=
  step p1629k8 (by decide +kernel : part f1629 128 8 8=5221846568148)

private theorem p1629k24 : fixed f1629 128 24=23508570760442 :=
  step p1629k16 (by decide +kernel : part f1629 128 16 8=17891540503790)

private theorem p1629k32 : fixed f1629 128 32=58066741801949 :=
  step p1629k24 (by decide +kernel : part f1629 128 24 8=34558171041507)

private theorem p1629k40 : fixed f1629 128 40=106738674220279 :=
  step p1629k32 (by decide +kernel : part f1629 128 32 8=48671932418330)

private theorem p1629k48 : fixed f1629 128 48=163692647533345 :=
  step p1629k40 (by decide +kernel : part f1629 128 40 8=56953973313066)

private theorem p1629k56 : fixed f1629 128 56=224162050648881 :=
  step p1629k48 (by decide +kernel : part f1629 128 48 8=60469403115536)

private theorem p1629k64 : fixed f1629 128 64=286414929740183 :=
  step p1629k56 (by decide +kernel : part f1629 128 56 8=62252879091302)

private theorem p1629k72 : fixed f1629 128 72=351504977178192 :=
  step p1629k64 (by decide +kernel : part f1629 128 64 8=65090047438009)

private theorem p1629k80 : fixed f1629 128 80=407618117773345 :=
  step p1629k72 (by decide +kernel : part f1629 128 72 8=56113140595153)

private theorem p1629k88 : fixed f1629 128 88=428233787011343 :=
  step p1629k80 (by decide +kernel : part f1629 128 80 8=20615669237998)

private theorem p1629k96 : fixed f1629 128 96=447048545351026 :=
  step p1629k88 (by decide +kernel : part f1629 128 88 8=18814758339683)

private theorem p1629k104 : fixed f1629 128 104=481248412799575 :=
  step p1629k96 (by decide +kernel : part f1629 128 96 8=34199867448549)

private theorem p1629k112 : fixed f1629 128 112=541147773693839 :=
  step p1629k104 (by decide +kernel : part f1629 128 104 8=59899360894264)

private theorem p1629k120 : fixed f1629 128 120=571297306236639 :=
  step p1629k112 (by decide +kernel : part f1629 128 112 8=30149532542800)

private theorem p1629k127 : fixed f1629 128 127=579435062103972 :=
  step p1629k120 (by decide +kernel : part f1629 128 120 7=8137755867333)

theorem n1629 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (8839/10000)) 128 127=579435062103972 := f1629_eq ▸ p1629k127

private def f1630 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (92393376231) 1280000000), (Rat.mk' (18611200783) 200000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4610091771) 5000000000)⟩

private theorem f1630_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (8839/10000)=f1630 := by decide +kernel

private theorem p1630k8 : fixed f1630 64 8=351702542483 :=
  step (rfl : fixed f1630 64 0=0) (by decide +kernel : part f1630 64 0 8=351702542483)

private theorem p1630k16 : fixed f1630 64 16=3562870805340 :=
  step p1630k8 (by decide +kernel : part f1630 64 8 8=3211168262857)

private theorem p1630k24 : fixed f1630 64 24=9780561651495 :=
  step p1630k16 (by decide +kernel : part f1630 64 16 8=6217690846155)

private theorem p1630k32 : fixed f1630 64 32=16749030281248 :=
  step p1630k24 (by decide +kernel : part f1630 64 24 8=6968468629753)

private theorem p1630k40 : fixed f1630 64 40=23368179668087 :=
  step p1630k32 (by decide +kernel : part f1630 64 32 8=6619149386839)

private theorem p1630k48 : fixed f1630 64 48=25334383860395 :=
  step p1630k40 (by decide +kernel : part f1630 64 40 8=1966204192308)

private theorem p1630k56 : fixed f1630 64 56=30406262887610 :=
  step p1630k48 (by decide +kernel : part f1630 64 48 8=5071879027215)

private theorem p1630k64 : fixed f1630 64 64=32377146862294 :=
  step p1630k56 (by decide +kernel : part f1630 64 56 8=1970883974684)

theorem n1630 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (8839/10000)) 64 64=32377146862294 := f1630_eq ▸ p1630k64

private def f1631 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (49750279509) 640000000), (Rat.mk' (2658742969) 25000000), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (4610091771) 5000000000)⟩

private theorem f1631_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8839/10000)=f1631 := by decide +kernel

private theorem p1631k8 : fixed f1631 64 8=347489712793 :=
  step (rfl : fixed f1631 64 0=0) (by decide +kernel : part f1631 64 0 8=347489712793)

private theorem p1631k16 : fixed f1631 64 16=3401618688115 :=
  step p1631k8 (by decide +kernel : part f1631 64 8 8=3054128975322)

private theorem p1631k24 : fixed f1631 64 24=8953743599375 :=
  step p1631k16 (by decide +kernel : part f1631 64 16 8=5552124911260)

private theorem p1631k32 : fixed f1631 64 32=14744590012578 :=
  step p1631k24 (by decide +kernel : part f1631 64 24 8=5790846413203)

private theorem p1631k40 : fixed f1631 64 40=19905099430141 :=
  step p1631k32 (by decide +kernel : part f1631 64 32 8=5160509417563)

private theorem p1631k48 : fixed f1631 64 48=21226657060824 :=
  step p1631k40 (by decide +kernel : part f1631 64 40 8=1321557630683)

private theorem p1631k56 : fixed f1631 64 56=24708231225361 :=
  step p1631k48 (by decide +kernel : part f1631 64 48 8=3481574164537)

private theorem p1631k64 : fixed f1631 64 64=25943401596902 :=
  step p1631k56 (by decide +kernel : part f1631 64 56 8=1235170371541)

theorem n1631 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(25833/100000),(30417/100000)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8839/10000)) 64 64=25943401596902 := f1631_eq ▸ p1631k64

private def f1634 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (2125047653313) 32000000000), (Rat.mk' (576947224273) 6400000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1634_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1634 := by decide +kernel

private theorem p1634k8 : fixed f1634 128 8=392580226764 :=
  step (rfl : fixed f1634 128 0=0) (by decide +kernel : part f1634 128 0 8=392580226764)

private theorem p1634k16 : fixed f1634 128 16=5462060413072 :=
  step p1634k8 (by decide +kernel : part f1634 128 8 8=5069480186308)

private theorem p1634k24 : fixed f1634 128 24=22126919274318 :=
  step p1634k16 (by decide +kernel : part f1634 128 16 8=16664858861246)

private theorem p1634k32 : fixed f1634 128 32=52578816242732 :=
  step p1634k24 (by decide +kernel : part f1634 128 24 8=30451896968414)

private theorem p1634k40 : fixed f1634 128 40=92936089693926 :=
  step p1634k32 (by decide +kernel : part f1634 128 32 8=40357273451194)

private theorem p1634k48 : fixed f1634 128 48=137730701162590 :=
  step p1634k40 (by decide +kernel : part f1634 128 40 8=44794611468664)

private theorem p1634k56 : fixed f1634 128 56=184185720576941 :=
  step p1634k48 (by decide +kernel : part f1634 128 48 8=46455019414351)

private theorem p1634k64 : fixed f1634 128 64=233446509545401 :=
  step p1634k56 (by decide +kernel : part f1634 128 56 8=49260788968460)

private theorem p1634k72 : fixed f1634 128 72=288586423395799 :=
  step p1634k64 (by decide +kernel : part f1634 128 64 8=55139913850398)

private theorem p1634k80 : fixed f1634 128 80=342510019428013 :=
  step p1634k72 (by decide +kernel : part f1634 128 72 8=53923596032214)

private theorem p1634k88 : fixed f1634 128 88=363125688666011 :=
  step p1634k80 (by decide +kernel : part f1634 128 80 8=20615669237998)

private theorem p1634k96 : fixed f1634 128 96=381940447005694 :=
  step p1634k88 (by decide +kernel : part f1634 128 88 8=18814758339683)

private theorem p1634k104 : fixed f1634 128 104=416140314454243 :=
  step p1634k96 (by decide +kernel : part f1634 128 96 8=34199867448549)

private theorem p1634k110 : fixed f1634 128 110=476899293730336 :=
  step p1634k104 (by decide +kernel : part f1634 128 104 6=60758979276093)

theorem n1634 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),(31/32)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (2179/2500)) 128 110=476899293730336 := f1634_eq ▸ p1634k110

private def f1636 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (21958825750901) 320000000000), (Rat.mk' (18611200783) 200000000), (Rat.mk' (30417) 100000), (Rat.mk' (8177) 25000), (Rat.mk' (1) 2), (Rat.mk' (1239330651) 1250000000)⟩

private theorem f1636_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(8177/25000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1097/1250)=f1636 := by decide +kernel

private theorem p1636k8 : fixed f1636 128 8=392004904943 :=
  step (rfl : fixed f1636 128 0=0) (by decide +kernel : part f1636 128 0 8=392004904943)

private theorem p1636k16 : fixed f1636 128 16=5428122237349 :=
  step p1636k8 (by decide +kernel : part f1636 128 8 8=5036117332406)

private theorem p1636k24 : fixed f1636 128 24=21826941614831 :=
  step p1636k16 (by decide +kernel : part f1636 128 16 8=16398819377482)

private theorem p1636k32 : fixed f1636 128 32=51382004226951 :=
  step p1636k24 (by decide +kernel : part f1636 128 24 8=29555062612120)

private theorem p1636k40 : fixed f1636 128 40=89786666479051 :=
  step p1636k32 (by decide +kernel : part f1636 128 32 8=38404662252100)

private theorem p1636k48 : fixed f1636 128 48=131242030984100 :=
  step p1636k40 (by decide +kernel : part f1636 128 40 8=41455364505049)

private theorem p1636k56 : fixed f1636 128 56=172357784220331 :=
  step p1636k48 (by decide +kernel : part f1636 128 48 8=41115753236231)

private theorem p1636k64 : fixed f1636 128 64=212941438405112 :=
  step p1636k56 (by decide +kernel : part f1636 128 56 8=40583654184781)

private theorem p1636k72 : fixed f1636 128 72=255213533395295 :=
  step p1636k64 (by decide +kernel : part f1636 128 64 8=42272094990183)

private theorem p1636k80 : fixed f1636 128 80=298181131178942 :=
  step p1636k72 (by decide +kernel : part f1636 128 72 8=42967597783647)

private theorem p1636k88 : fixed f1636 128 88=315809574354473 :=
  step p1636k80 (by decide +kernel : part f1636 128 80 8=17628443175531)

private theorem p1636k96 : fixed f1636 128 96=331635522849853 :=
  step p1636k88 (by decide +kernel : part f1636 128 88 8=15825948495380)

private theorem p1636k104 : fixed f1636 128 104=360678668217063 :=
  step p1636k96 (by decide +kernel : part f1636 128 96 8=29043145367210)

private theorem p1636k112 : fixed f1636 128 112=427729025850192 :=
  step p1636k104 (by decide +kernel : part f1636 128 104 8=67050357633129)

private theorem p1636k120 : fixed f1636 128 120=479614320606475 :=
  step p1636k112 (by decide +kernel : part f1636 128 112 8=51885294756283)

private theorem p1636k126 : fixed f1636 128 126=495158384323327 :=
  step p1636k120 (by decide +kernel : part f1636 128 120 6=15544063716852)

theorem n1636 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(30417/100000),(8177/25000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (1097/1250)) 128 126=495158384323327 := f1636_eq ▸ p1636k126

private def f1638 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (21958825750901) 320000000000), (Rat.mk' (34563658597) 400000000), (Rat.mk' (8177) 25000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1638_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1638 := by decide +kernel

private theorem p1638k8 : fixed f1638 128 8=390664499232 :=
  step (rfl : fixed f1638 128 0=0) (by decide +kernel : part f1638 128 0 8=390664499232)

private theorem p1638k16 : fixed f1638 128 16=5349098876125 :=
  step p1638k8 (by decide +kernel : part f1638 128 8 8=4958434376893)

private theorem p1638k24 : fixed f1638 128 24=21123686551930 :=
  step p1638k16 (by decide +kernel : part f1638 128 16 8=15774587675805)

private theorem p1638k32 : fixed f1638 128 32=48582740965538 :=
  step p1638k24 (by decide +kernel : part f1638 128 24 8=27459054413608)

private theorem p1638k40 : fixed f1638 128 40=82736077561556 :=
  step p1638k32 (by decide +kernel : part f1638 128 32 8=34153336596018)

private theorem p1638k48 : fixed f1638 128 48=117834228337383 :=
  step p1638k40 (by decide +kernel : part f1638 128 40 8=35098150775827)

private theorem p1638k56 : fixed f1638 128 56=151138614946181 :=
  step p1638k48 (by decide +kernel : part f1638 128 48 8=33304386608798)

private theorem p1638k64 : fixed f1638 128 64=183522765732782 :=
  step p1638k56 (by decide +kernel : part f1638 128 56 8=32384150786601)

private theorem p1638k72 : fixed f1638 128 72=219482795931205 :=
  step p1638k64 (by decide +kernel : part f1638 128 64 8=35960030198423)

private theorem p1638k80 : fixed f1638 128 80=261321650147854 :=
  step p1638k72 (by decide +kernel : part f1638 128 72 8=41838854216649)

private theorem p1638k88 : fixed f1638 128 88=278950093323385 :=
  step p1638k80 (by decide +kernel : part f1638 128 80 8=17628443175531)

private theorem p1638k96 : fixed f1638 128 96=294776041818765 :=
  step p1638k88 (by decide +kernel : part f1638 128 88 8=15825948495380)

private theorem p1638k104 : fixed f1638 128 104=323819187185975 :=
  step p1638k96 (by decide +kernel : part f1638 128 96 8=29043145367210)

private theorem p1638k112 : fixed f1638 128 112=408075913423860 :=
  step p1638k104 (by decide +kernel : part f1638 128 104 8=84256726237885)

private theorem p1638k120 : fixed f1638 128 120=515030124803611 :=
  step p1638k112 (by decide +kernel : part f1638 128 112 8=106954211379751)

private theorem p1638k121 : fixed f1638 128 121=524264966312205 :=
  step p1638k120 (by decide +kernel : part f1638 128 120 1=9234841508594)

theorem n1638 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨299,325⟩,⟨(1/2),1⟩⟩ (2179/2500)) 128 121=524264966312205 := f1638_eq ▸ p1638k121

private def f1639 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (954731554387) 12800000000), (Rat.mk' (18611200783) 200000000), (Rat.mk' (8177) 25000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1639_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1639 := by decide +kernel

private theorem p1639k8 : fixed f1639 64 8=335059100141 :=
  step (rfl : fixed f1639 64 0=0) (by decide +kernel : part f1639 64 0 8=335059100141)

private theorem p1639k16 : fixed f1639 64 16=2952974274482 :=
  step p1639k8 (by decide +kernel : part f1639 64 8 8=2617915174341)

private theorem p1639k24 : fixed f1639 64 24=6879529778210 :=
  step p1639k16 (by decide +kernel : part f1639 64 16 8=3926555503728)

private theorem p1639k32 : fixed f1639 64 32=10339461679732 :=
  step p1639k24 (by decide +kernel : part f1639 64 24 8=3459931901522)

private theorem p1639k40 : fixed f1639 64 40=14335499182763 :=
  step p1639k32 (by decide +kernel : part f1639 64 32 8=3996037503031)

private theorem p1639k48 : fixed f1639 64 48=15990568777089 :=
  step p1639k40 (by decide +kernel : part f1639 64 40 8=1655069594326)

private theorem p1639k56 : fixed f1639 64 56=22214976145057 :=
  step p1639k48 (by decide +kernel : part f1639 64 48 8=6224407367968)

private theorem p1639k60 : fixed f1639 64 60=28533482458354 :=
  step p1639k56 (by decide +kernel : part f1639 64 56 4=6318506313297)

theorem n1639 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(31/32),1⟩,⟨(8177/25000),(7/20)⟩,⟨325,350⟩,⟨(1/2),1⟩⟩ (2179/2500)) 64 60=28533482458354 := f1639_eq ▸ p1639k60

private def f1640 : Frame := ⟨(Rat.mk' (51563) 100000), (Rat.mk' (49750279509) 640000000), (Rat.mk' (2658742969) 25000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1640_eq : frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2179/2500)=f1640 := by decide +kernel

private theorem p1640k8 : fixed f1640 128 8=389656562917 :=
  step (rfl : fixed f1640 128 0=0) (by decide +kernel : part f1640 128 0 8=389656562917)

private theorem p1640k16 : fixed f1640 128 16=5292273855621 :=
  step p1640k8 (by decide +kernel : part f1640 128 8 8=4902617292704)

private theorem p1640k24 : fixed f1640 128 24=20654489178640 :=
  step p1640k16 (by decide +kernel : part f1640 128 16 8=15362215323019)

private theorem p1640k32 : fixed f1640 128 32=46893313579557 :=
  step p1640k24 (by decide +kernel : part f1640 128 24 8=26238824400917)

private theorem p1640k40 : fixed f1640 128 40=78944818349829 :=
  step p1640k32 (by decide +kernel : part f1640 128 32 8=32051504770272)

private theorem p1640k48 : fixed f1640 128 48=111534406160883 :=
  step p1640k40 (by decide +kernel : part f1640 128 40 8=32589587811054)

private theorem p1640k56 : fixed f1640 128 56=142619082525095 :=
  step p1640k48 (by decide +kernel : part f1640 128 48 8=31084676364212)

private theorem p1640k64 : fixed f1640 128 64=173388418253837 :=
  step p1640k56 (by decide +kernel : part f1640 128 56 8=30769335728742)

private theorem p1640k72 : fixed f1640 128 72=206102790625878 :=
  step p1640k64 (by decide +kernel : part f1640 128 64 8=32714372372041)

private theorem p1640k80 : fixed f1640 128 80=236215842288062 :=
  step p1640k72 (by decide +kernel : part f1640 128 72 8=30113051662184)

private theorem p1640k88 : fixed f1640 128 88=245487536899118 :=
  step p1640k80 (by decide +kernel : part f1640 128 80 8=9271694611056)

private theorem p1640k96 : fixed f1640 128 96=253253503195824 :=
  step p1640k88 (by decide +kernel : part f1640 128 88 8=7765966296706)

private theorem p1640k104 : fixed f1640 128 104=268079323629760 :=
  step p1640k96 (by decide +kernel : part f1640 128 96 8=14825820433936)

private theorem p1640k112 : fixed f1640 128 112=317011096508271 :=
  step p1640k104 (by decide +kernel : part f1640 128 104 8=48931772878511)

private theorem p1640k120 : fixed f1640 128 120=384022630278017 :=
  step p1640k112 (by decide +kernel : part f1640 128 112 8=67011533769746)

private theorem p1640k125 : fixed f1640 128 125=402219159808068 :=
  step p1640k120 (by decide +kernel : part f1640 128 120 5=18196529530051)

theorem n1640 : fixed (frame ⟨⟨(48673/100000),(51563/100000)⟩,⟨(15/16),1⟩,⟨(30417/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (2179/2500)) 128 125=402219159808068 := f1640_eq ▸ p1640k125

private def f1676 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (56373484194408006171) 1000000000000000000), (Rat.mk' (38535168) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f1676_eq : frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)=f1676 := by decide +kernel

private theorem p1676k8 : fixed f1676 32 8=257052455085 :=
  step (rfl : fixed f1676 32 0=0) (by decide +kernel : part f1676 32 0 8=257052455085)

private theorem p1676k16 : fixed f1676 32 16=1126874234841 :=
  step p1676k8 (by decide +kernel : part f1676 32 8 8=869821779756)

private theorem p1676k24 : fixed f1676 32 24=1526669998481 :=
  step p1676k16 (by decide +kernel : part f1676 32 16 8=399795763640)

private theorem p1676k25 : fixed f1676 32 25=1587096975567 :=
  step p1676k24 (by decide +kernel : part f1676 32 24 1=60426977086)

theorem n1676 : fixed (frame ⟨⟨(51563/100000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨299,400⟩,⟨0,(1/2)⟩⟩ (8421/10000)) 32 25=1587096975567 := f1676_eq ▸ p1676k25

private def f1680 : Frame := ⟨(Rat.mk' (27227) 50000), (Rat.mk' (583860623336885219) 10000000000000000), (Rat.mk' (2223928587) 25000000), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1680_eq : frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (857/1000)=f1680 := by decide +kernel

private theorem p1680k8 : fixed f1680 128 8=394700116066 :=
  step (rfl : fixed f1680 128 0=0) (by decide +kernel : part f1680 128 0 8=394700116066)

private theorem p1680k16 : fixed f1680 128 16=5587870664678 :=
  step p1680k8 (by decide +kernel : part f1680 128 8 8=5193170548612)

private theorem p1680k24 : fixed f1680 128 24=23258830930082 :=
  step p1680k16 (by decide +kernel : part f1680 128 16 8=17670960265404)

private theorem p1680k32 : fixed f1680 128 32=57159147910942 :=
  step p1680k24 (by decide +kernel : part f1680 128 24 8=33900316980860)

private theorem p1680k40 : fixed f1680 128 40=104807877601452 :=
  step p1680k32 (by decide +kernel : part f1680 128 32 8=47648729690510)

private theorem p1680k48 : fixed f1680 128 48=161156935881786 :=
  step p1680k40 (by decide +kernel : part f1680 128 40 8=56349058280334)

private theorem p1680k56 : fixed f1680 128 56=223258940583529 :=
  step p1680k48 (by decide +kernel : part f1680 128 48 8=62102004701743)

private theorem p1680k64 : fixed f1680 128 64=293270733396689 :=
  step p1680k56 (by decide +kernel : part f1680 128 56 8=70011792813160)

private theorem p1680k72 : fixed f1680 128 72=379582536146247 :=
  step p1680k64 (by decide +kernel : part f1680 128 64 8=86311802749558)

private theorem p1680k80 : fixed f1680 128 80=466759624686039 :=
  step p1680k72 (by decide +kernel : part f1680 128 72 8=87177088539792)

private theorem p1680k88 : fixed f1680 128 88=505775129775462 :=
  step p1680k80 (by decide +kernel : part f1680 128 80 8=39015505089423)

private theorem p1680k96 : fixed f1680 128 96=544961631916182 :=
  step p1680k88 (by decide +kernel : part f1680 128 88 8=39186502140720)

theorem n1680 : fixed (frame ⟨⟨(51563/100000),(27227/50000)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,400⟩,⟨(1/2),1⟩⟩ (857/1000)) 128 96=544961631916182 := f1680_eq ▸ p1680k96

private def f1683 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (2537688586458779) 39062500000000), (Rat.mk' (33718272) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (30417) 100000), (Rat.mk' (1) 2), (Rat.mk' (149560389) 156250000)⟩

private theorem f1683_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (107/125)=f1683 := by decide +kernel

private theorem p1683k8 : fixed f1683 64 8=357603013304 :=
  step (rfl : fixed f1683 64 0=0) (by decide +kernel : part f1683 64 0 8=357603013304)

private theorem p1683k16 : fixed f1683 64 16=3809384039008 :=
  step p1683k8 (by decide +kernel : part f1683 64 8 8=3451781025704)

private theorem p1683k24 : fixed f1683 64 24=11230012935932 :=
  step p1683k16 (by decide +kernel : part f1683 64 16 8=7420628896924)

private theorem p1683k32 : fixed f1683 64 32=20909874188049 :=
  step p1683k24 (by decide +kernel : part f1683 64 24 8=9679861252117)

private theorem p1683k40 : fixed f1683 64 40=31437933025423 :=
  step p1683k32 (by decide +kernel : part f1683 64 32 8=10528058837374)

private theorem p1683k48 : fixed f1683 64 48=35423567113839 :=
  step p1683k40 (by decide +kernel : part f1683 64 40 8=3985634088416)

private theorem p1683k49 : fixed f1683 64 49=36113974475829 :=
  step p1683k48 (by decide +kernel : part f1683 64 48 1=690407361990)

theorem n1683 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(30417/100000)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (107/125)) 64 49=36113974475829 := f1683_eq ▸ p1683k49

private def f1684 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (15718029724386473211) 250000000000000000), (Rat.mk' (33718272) 390625), (Rat.mk' (30417) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1684_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1684 := by decide +kernel

private theorem p1684k8 : fixed f1684 64 8=350534799454 :=
  step (rfl : fixed f1684 64 0=0) (by decide +kernel : part f1684 64 0 8=350534799454)

private theorem p1684k16 : fixed f1684 64 16=3517673864586 :=
  step p1684k8 (by decide +kernel : part f1684 64 8 8=3167139065132)

private theorem p1684k24 : fixed f1684 64 24=9645393326005 :=
  step p1684k16 (by decide +kernel : part f1684 64 16 8=6127719461419)

private theorem p1684k32 : fixed f1684 64 32=17113245415680 :=
  step p1684k24 (by decide +kernel : part f1684 64 24 8=7467852089675)

private theorem p1684k40 : fixed f1684 64 40=27187286437486 :=
  step p1684k32 (by decide +kernel : part f1684 64 32 8=10074041021806)

private theorem p1684k48 : fixed f1684 64 48=31799080868009 :=
  step p1684k40 (by decide +kernel : part f1684 64 40 8=4611794430523)

private theorem p1684k49 : fixed f1684 64 49=32599523566269 :=
  step p1684k48 (by decide +kernel : part f1684 64 48 1=800442698260)

theorem n1684 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(30417/100000),(7/20)⟩,⟨299,350⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 49=32599523566269 := f1684_eq ▸ p1684k49

private def f1685 : Frame := ⟨(Rat.mk' (1792) 3125), (Rat.mk' (367980628999014423) 5000000000000000), (Rat.mk' (38535168) 390625), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f1685_eq : frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)=f1685 := by decide +kernel

private theorem p1685k8 : fixed f1685 64 8=351084159206 :=
  step (rfl : fixed f1685 64 0=0) (by decide +kernel : part f1685 64 0 8=351084159206)

private theorem p1685k16 : fixed f1685 64 16=3563553118845 :=
  step p1685k8 (by decide +kernel : part f1685 64 8 8=3212468959639)

private theorem p1685k24 : fixed f1685 64 24=10118936027621 :=
  step p1685k16 (by decide +kernel : part f1685 64 16 8=6555382908776)

private theorem p1685k32 : fixed f1685 64 32=18913898387821 :=
  step p1685k24 (by decide +kernel : part f1685 64 24 8=8794962360200)

private theorem p1685k40 : fixed f1685 64 40=27671914492622 :=
  step p1685k32 (by decide +kernel : part f1685 64 32 8=8758016104801)

private theorem p1685k48 : fixed f1685 64 48=29857263186187 :=
  step p1685k40 (by decide +kernel : part f1685 64 40 8=2185348693565)

private theorem p1685k49 : fixed f1685 64 49=30232497000182 :=
  step p1685k48 (by decide +kernel : part f1685 64 48 1=375233813995)

theorem n1685 : fixed (frame ⟨⟨(27227/50000),(1792/3125)⟩,⟨(11/16),(3/4)⟩,⟨(25833/100000),(7/20)⟩,⟨350,400⟩,⟨(1/2),1⟩⟩ (8421/10000)) 64 49=30232497000182 := f1685_eq ▸ p1685k49

private def f1696 : Frame := ⟨(Rat.mk' (101) 160), (Rat.mk' (20146906348462911771) 250000000000000000), (Rat.mk' (30603) 256), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (4437) 6400)⟩

private theorem f1696_eq : frame ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (8619/10000)=f1696 := by decide +kernel

private theorem p1696k8 : fixed f1696 128 8=396907962496 :=
  step (rfl : fixed f1696 128 0=0) (by decide +kernel : part f1696 128 0 8=396907962496)

private theorem p1696k16 : fixed f1696 128 16=5716571887692 :=
  step p1696k8 (by decide +kernel : part f1696 128 8 8=5319663925196)

private theorem p1696k24 : fixed f1696 128 24=24385019794578 :=
  step p1696k16 (by decide +kernel : part f1696 128 16 8=18668447906886)

private theorem p1696k32 : fixed f1696 128 32=61455884402483 :=
  step p1696k24 (by decide +kernel : part f1696 128 24 8=37070864607905)

private theorem p1696k40 : fixed f1696 128 40=114747089530526 :=
  step p1696k32 (by decide +kernel : part f1696 128 32 8=53291205128043)

private theorem p1696k48 : fixed f1696 128 48=177134447727490 :=
  step p1696k40 (by decide +kernel : part f1696 128 40 8=62387358196964)

private theorem p1696k56 : fixed f1696 128 56=241073494520135 :=
  step p1696k48 (by decide +kernel : part f1696 128 48 8=63939046792645)

private theorem p1696k64 : fixed f1696 128 64=301301398150847 :=
  step p1696k56 (by decide +kernel : part f1696 128 56 8=60227903630712)

private theorem p1696k72 : fixed f1696 128 72=354902042150257 :=
  step p1696k64 (by decide +kernel : part f1696 128 64 8=53600643999410)

private theorem p1696k80 : fixed f1696 128 80=389660379175651 :=
  step p1696k72 (by decide +kernel : part f1696 128 72 8=34758337025394)

private theorem p1696k88 : fixed f1696 128 88=400348217108872 :=
  step p1696k80 (by decide +kernel : part f1696 128 80 8=10687837933221)

private theorem p1696k96 : fixed f1696 128 96=410941440042814 :=
  step p1696k88 (by decide +kernel : part f1696 128 88 8=10593222933942)

private theorem p1696k101 : fixed f1696 128 101=419603294078873 :=
  step p1696k96 (by decide +kernel : part f1696 128 96 5=8661854036059)

theorem n1696 : fixed (frame ⟨⟨(30117/50000),(101/160)⟩,⟨(11/16),(3/4)⟩,⟨(9479/50000),(17/80)⟩,⟨299,400⟩,⟨0,1⟩⟩ (8619/10000)) 128 101=419603294078873 := f1696_eq ▸ p1696k101

private def f1703 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (275723759840256) 3814697265625), (Rat.mk' (19047707469) 200000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (2069662461) 2500000000)⟩

private theorem f1703_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4287/5000)=f1703 := by decide +kernel

private theorem p1703k8 : fixed f1703 128 8=396828032128 :=
  step (rfl : fixed f1703 128 0=0) (by decide +kernel : part f1703 128 0 8=396828032128)

private theorem p1703k16 : fixed f1703 128 16=5715346075766 :=
  step p1703k8 (by decide +kernel : part f1703 128 8 8=5318518043638)

private theorem p1703k24 : fixed f1703 128 24=24408657925548 :=
  step p1703k16 (by decide +kernel : part f1703 128 16 8=18693311849782)

private theorem p1703k32 : fixed f1703 128 32=61777685610534 :=
  step p1703k24 (by decide +kernel : part f1703 128 24 8=37369027684986)

private theorem p1703k40 : fixed f1703 128 40=116473813635865 :=
  step p1703k32 (by decide +kernel : part f1703 128 32 8=54696128025331)

private theorem p1703k48 : fixed f1703 128 48=182839843254343 :=
  step p1703k40 (by decide +kernel : part f1703 128 40 8=66366029618478)

private theorem p1703k56 : fixed f1703 128 56=255150517788659 :=
  step p1703k48 (by decide +kernel : part f1703 128 48 8=72310674534316)

private theorem p1703k64 : fixed f1703 128 64=330007880645472 :=
  step p1703k56 (by decide +kernel : part f1703 128 56 8=74857362856813)

private theorem p1703k72 : fixed f1703 128 72=406234302042060 :=
  step p1703k64 (by decide +kernel : part f1703 128 64 8=76226421396588)

private theorem p1703k80 : fixed f1703 128 80=456726102610937 :=
  step p1703k72 (by decide +kernel : part f1703 128 72 8=50491800568877)

private theorem p1703k88 : fixed f1703 128 88=473986257334629 :=
  step p1703k80 (by decide +kernel : part f1703 128 80 8=17260154723692)

private theorem p1703k96 : fixed f1703 128 96=491206639931603 :=
  step p1703k88 (by decide +kernel : part f1703 128 88 8=17220382596974)

private theorem p1703k100 : fixed f1703 128 100=504033604468659 :=
  step p1703k96 (by decide +kernel : part f1703 128 96 4=12826964537056)

theorem n1703 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨299,350⟩,⟨0,1⟩⟩ (4287/5000)) 128 100=504033604468659 := f1703_eq ▸ p1703k100

private def f1704 : Frame := ⟨(Rat.mk' (30117) 50000), (Rat.mk' (12910142601216) 152587890625), (Rat.mk' (2721101067) 25000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (2069662461) 2500000000)⟩

private theorem f1704_eq : frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4287/5000)=f1704 := by decide +kernel

private theorem p1704k8 : fixed f1704 32 8=241394208353 :=
  step (rfl : fixed f1704 32 0=0) (by decide +kernel : part f1704 32 0 8=241394208353)

private theorem p1704k16 : fixed f1704 32 16=1248327103349 :=
  step p1704k8 (by decide +kernel : part f1704 32 8 8=1006932894996)

private theorem p1704k24 : fixed f1704 32 24=1804433911053 :=
  step p1704k16 (by decide +kernel : part f1704 32 16 8=556106807704)

private theorem p1704k25 : fixed f1704 32 25=1850010107593 :=
  step p1704k24 (by decide +kernel : part f1704 32 24 1=45576196540)

theorem n1704 : fixed (frame ⟨⟨(1792/3125),(30117/50000)⟩,⟨(36719/50000),(3/4)⟩,⟨(17/80),(25833/100000)⟩,⟨350,400⟩,⟨0,1⟩⟩ (4287/5000)) 32 25=1850010107593 := f1704_eq ▸ p1704k25

end Borcea.HighDrift.Light.Remaining299
