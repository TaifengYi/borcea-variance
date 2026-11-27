import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f50 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (1981473) 40000), (Rat.mk' (1393) 16), (Rat.mk' (7) 20), (Rat.mk' (11) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f50_eq : frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f50 := by decide +kernel

private theorem p50k8 : fixed f50 64 8=355383466358 :=
  step (rfl : fixed f50 64 0=0) (by decide +kernel : part f50 64 0 8=355383466358)

private theorem p50k16 : fixed f50 64 16=3692674867471 :=
  step p50k8 (by decide +kernel : part f50 64 8 8=3337291401113)

private theorem p50k24 : fixed f50 64 24=10410640565870 :=
  step p50k16 (by decide +kernel : part f50 64 16 8=6717965698399)

private theorem p50k32 : fixed f50 64 32=18340497279398 :=
  step p50k24 (by decide +kernel : part f50 64 24 8=7929856713528)

private theorem p50k40 : fixed f50 64 40=29111438525310 :=
  step p50k32 (by decide +kernel : part f50 64 32 8=10770941245912)

private theorem p50k47 : fixed f50 64 47=37279880120621 :=
  step p50k40 (by decide +kernel : part f50 64 40 7=8168441595311)

theorem n50 : fixed (frame ((⟨⟨⟨(47/100),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(7/20),(11/20)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 64 47=37279880120621 := f50_eq ▸ p50k47

private def f51 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (108537) 2500), (Rat.mk' (1393) 16), (Rat.mk' (11) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f51_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0=f51 := by decide +kernel

private theorem p51k6 : fixed f51 8 6=6564294037 :=
  step (rfl : fixed f51 8 0=0) (by decide +kernel : part f51 8 0 6=6564294037)

theorem n51 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,398⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0) 8 6=6564294037 := f51_eq ▸ p51k6

private def f55 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (755573) 20000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f55_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ : Slab).box) 0=f55 := by decide +kernel

private theorem p55k8 : fixed f55 32 8=266816153520 :=
  step (rfl : fixed f55 32 0=0) (by decide +kernel : part f55 32 0 8=266816153520)

private theorem p55k16 : fixed f55 32 16=1254513438819 :=
  step p55k8 (by decide +kernel : part f55 32 8 8=987697285299)

private theorem p55k24 : fixed f55 32 24=1641198340253 :=
  step p55k16 (by decide +kernel : part f55 32 16 8=386684901434)

private theorem p55k31 : fixed f55 32 31=1945719923430 :=
  step p55k24 (by decide +kernel : part f55 32 24 7=304521583177)

theorem n55 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ : Slab).box) 0) 32 31=1945719923430 := f55_eq ▸ p55k31

private def f56 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (755573) 20000), (Rat.mk' (48158) 625), (Rat.mk' (7) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f56_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ : Slab).box) 0=f56 := by decide +kernel

private theorem p56k8 : fixed f56 128 8=398425751064 :=
  step (rfl : fixed f56 128 0=0) (by decide +kernel : part f56 128 0 8=398425751064)

private theorem p56k16 : fixed f56 128 16=5805597517182 :=
  step p56k8 (by decide +kernel : part f56 128 8 8=5407171766118)

private theorem p56k24 : fixed f56 128 24=25130671367169 :=
  step p56k16 (by decide +kernel : part f56 128 16 8=19325073849987)

private theorem p56k32 : fixed f56 128 32=64060695684432 :=
  step p56k24 (by decide +kernel : part f56 128 24 8=38930024317263)

private theorem p56k40 : fixed f56 128 40=119824976347600 :=
  step p56k32 (by decide +kernel : part f56 128 32 8=55764280663168)

private theorem p56k48 : fixed f56 128 48=182553199236522 :=
  step p56k40 (by decide +kernel : part f56 128 40 8=62728222888922)

private theorem p56k56 : fixed f56 128 56=241085106380573 :=
  step p56k48 (by decide +kernel : part f56 128 48 8=58531907144051)

private theorem p56k64 : fixed f56 128 64=288167760410626 :=
  step p56k56 (by decide +kernel : part f56 128 56 8=47082654030053)

private theorem p56k72 : fixed f56 128 72=321970273325770 :=
  step p56k64 (by decide +kernel : part f56 128 64 8=33802512915144)

private theorem p56k80 : fixed f56 128 80=344487866274773 :=
  step p56k72 (by decide +kernel : part f56 128 72 8=22517592949003)

private theorem p56k88 : fixed f56 128 88=359119778952629 :=
  step p56k80 (by decide +kernel : part f56 128 80 8=14631912677856)

private theorem p56k96 : fixed f56 128 96=369063513808880 :=
  step p56k88 (by decide +kernel : part f56 128 88 8=9943734856251)

private theorem p56k104 : fixed f56 128 104=376887325121870 :=
  step p56k96 (by decide +kernel : part f56 128 96 8=7823811312990)

private theorem p56k112 : fixed f56 128 112=385198479789192 :=
  step p56k104 (by decide +kernel : part f56 128 104 8=8311154667322)

private theorem p56k120 : fixed f56 128 120=400378414515463 :=
  step p56k112 (by decide +kernel : part f56 128 112 8=15179934726271)

private theorem p56k123 : fixed f56 128 123=412938979407487 :=
  step p56k120 (by decide +kernel : part f56 128 120 3=12560564892024)

theorem n56 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ : Slab).box) 0) 128 123=412938979407487 := f56_eq ▸ p56k123

private def f58 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (253253) 5000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f58_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ : Slab).box) 0=f58 := by decide +kernel

private theorem p58k8 : fixed f58 32 8=231222411735 :=
  step (rfl : fixed f58 32 0=0) (by decide +kernel : part f58 32 0 8=231222411735)

private theorem p58k16 : fixed f58 32 16=802375163996 :=
  step p58k8 (by decide +kernel : part f58 32 8 8=571152752261)

private theorem p58k24 : fixed f58 32 24=910998595506 :=
  step p58k16 (by decide +kernel : part f58 32 16 8=108623431510)

private theorem p58k30 : fixed f58 32 30=992443504203 :=
  step p58k24 (by decide +kernel : part f58 32 24 6=81444908697)

theorem n58 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,1,2⟩ : Slab).box) 0) 32 30=992443504203 := f58_eq ▸ p58k30

private def f59 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (253253) 5000), (Rat.mk' (199) 2), (Rat.mk' (7) 20), (Rat.mk' (3) 4), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f59_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ : Slab).box) 0=f59 := by decide +kernel

private theorem p59k8 : fixed f59 32 8=231222411735 :=
  step (rfl : fixed f59 32 0=0) (by decide +kernel : part f59 32 0 8=231222411735)

private theorem p59k16 : fixed f59 32 16=802375163996 :=
  step p59k8 (by decide +kernel : part f59 32 8 8=571152752261)

private theorem p59k24 : fixed f59 32 24=910998595506 :=
  step p59k16 (by decide +kernel : part f59 32 16 8=108623431510)

private theorem p59k31 : fixed f59 32 31=1186467240227 :=
  step p59k24 (by decide +kernel : part f59 32 24 7=275468644721)

theorem n59 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),1⟩,⟨(7/20),(3/4)⟩,⟨299,398⟩,⟨0,(1/2)⟩⟩,2,0⟩ : Slab).box) 0) 32 31=1186467240227 := f59_eq ▸ p59k31

private def f66 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (755573) 20000), (Rat.mk' (1760007) 32000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f66_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f66 := by decide +kernel

private theorem p66k8 : fixed f66 128 8=398443582333 :=
  step (rfl : fixed f66 128 0=0) (by decide +kernel : part f66 128 0 8=398443582333)

private theorem p66k16 : fixed f66 128 16=5816558686003 :=
  step p66k8 (by decide +kernel : part f66 128 8 8=5418115103670)

private theorem p66k24 : fixed f66 128 24=25386825102685 :=
  step p66k16 (by decide +kernel : part f66 128 16 8=19570266416682)

private theorem p66k32 : fixed f66 128 32=66100824584814 :=
  step p66k24 (by decide +kernel : part f66 128 24 8=40713999482129)

private theorem p66k40 : fixed f66 128 40=128822885712883 :=
  step p66k32 (by decide +kernel : part f66 128 32 8=62722061128069)

private theorem p66k48 : fixed f66 128 48=209785725032615 :=
  step p66k40 (by decide +kernel : part f66 128 40 8=80962839319732)

private theorem p66k56 : fixed f66 128 56=304960548836907 :=
  step p66k48 (by decide +kernel : part f66 128 48 8=95174823804292)

private theorem p66k64 : fixed f66 128 64=414223391568070 :=
  step p66k56 (by decide +kernel : part f66 128 56 8=109262842731163)

private theorem p66k72 : fixed f66 128 72=545204768661067 :=
  step p66k64 (by decide +kernel : part f66 128 64 8=130981377092997)

private theorem p66k80 : fixed f66 128 80=717210341672112 :=
  step p66k72 (by decide +kernel : part f66 128 72 8=172005573011045)

private theorem p66k88 : fixed f66 128 88=848710762416304 :=
  step p66k80 (by decide +kernel : part f66 128 80 8=131500420744192)

private theorem p66k89 : fixed f66 128 89=862910827258384 :=
  step p66k88 (by decide +kernel : part f66 128 88 1=14200064842080)

theorem n66 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 128 89=862910827258384 := f66_eq ▸ p66k89

private def f67 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (881923) 20000), (Rat.mk' (1003557) 16000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f67_eq : frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f67 := by decide +kernel

private theorem p67k8 : fixed f67 32 8=257094715221 :=
  step (rfl : fixed f67 32 0=0) (by decide +kernel : part f67 32 0 8=257094715221)

private theorem p67k16 : fixed f67 32 16=1474723239706 :=
  step p67k8 (by decide +kernel : part f67 32 8 8=1217628524485)

private theorem p67k22 : fixed f67 32 22=2924928022736 :=
  step p67k16 (by decide +kernel : part f67 32 16 6=1450204783030)

theorem n67 : fixed (frame ((⟨⟨⟨(19/50),(41/100)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 22=2924928022736 := f67_eq ▸ p67k22

private def f69 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (3518333) 80000), (Rat.mk' (126687) 2000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f69_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f69 := by decide +kernel

private theorem p69k8 : fixed f69 64 8=361019529043 :=
  step (rfl : fixed f69 64 0=0) (by decide +kernel : part f69 64 0 8=361019529043)

private theorem p69k16 : fixed f69 64 16=3928199887937 :=
  step p69k8 (by decide +kernel : part f69 64 8 8=3567180358894)

private theorem p69k24 : fixed f69 64 24=11738585122823 :=
  step p69k16 (by decide +kernel : part f69 64 16 8=7810385234886)

private theorem p69k32 : fixed f69 64 32=21849968144842 :=
  step p69k24 (by decide +kernel : part f69 64 24 8=10111383022019)

private theorem p69k40 : fixed f69 64 40=36164909587623 :=
  step p69k32 (by decide +kernel : part f69 64 32 8=14314941442781)

private theorem p69k45 : fixed f69 64 45=43603991845400 :=
  step p69k40 (by decide +kernel : part f69 64 40 5=7439082257777)

theorem n69 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 45=43603991845400 := f69_eq ▸ p69k45

private def f70 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (4106683) 80000), (Rat.mk' (72237) 1000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f70_eq : frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f70 := by decide +kernel

private theorem p70k8 : fixed f70 32 8=238513843173 :=
  step (rfl : fixed f70 32 0=0) (by decide +kernel : part f70 32 0 8=238513843173)

private theorem p70k16 : fixed f70 32 16=1180546081658 :=
  step p70k8 (by decide +kernel : part f70 32 8 8=942032238485)

private theorem p70k22 : fixed f70 32 22=2160620398768 :=
  step p70k16 (by decide +kernel : part f70 32 16 6=980074317110)

theorem n70 : fixed (frame ((⟨⟨⟨(41/100),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 22=2160620398768 := f70_eq ▸ p70k22

private def f71 : Frame := ⟨(Rat.mk' (11) 25), (Rat.mk' (755573) 20000), (Rat.mk' (72237) 1000), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f71_eq : frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f71 := by decide +kernel

private theorem p71k8 : fixed f71 32 8=243340419483 :=
  step (rfl : fixed f71 32 0=0) (by decide +kernel : part f71 32 0 8=243340419483)

private theorem p71k16 : fixed f71 32 16=1151582150865 :=
  step p71k8 (by decide +kernel : part f71 32 8 8=908241731382)

private theorem p71k22 : fixed f71 32 22=1900547157227 :=
  step p71k16 (by decide +kernel : part f71 32 16 6=748965006362)

theorem n71 : fixed (frame ((⟨⟨⟨(19/50),(11/25)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 22=1900547157227 := f71_eq ▸ p71k22

private def f74 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (253253) 5000), (Rat.mk' (5235) 64), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f74_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f74 := by decide +kernel

private theorem p74k8 : fixed f74 128 8=394664185042 :=
  step (rfl : fixed f74 128 0=0) (by decide +kernel : part f74 128 0 8=394664185042)

private theorem p74k16 : fixed f74 128 16=5584261699859 :=
  step p74k8 (by decide +kernel : part f74 128 8 8=5189597514817)

private theorem p74k24 : fixed f74 128 24=23198555026819 :=
  step p74k16 (by decide +kernel : part f74 128 16 8=17614293326960)

private theorem p74k32 : fixed f74 128 32=56747336080145 :=
  step p74k24 (by decide +kernel : part f74 128 24 8=33548781053326)

private theorem p74k40 : fixed f74 128 40=103148903065443 :=
  step p74k32 (by decide +kernel : part f74 128 32 8=46401566985298)

private theorem p74k48 : fixed f74 128 48=156364893393066 :=
  step p74k40 (by decide +kernel : part f74 128 40 8=53215990327623)

private theorem p74k56 : fixed f74 128 56=212010421187170 :=
  step p74k48 (by decide +kernel : part f74 128 48 8=55645527794104)

private theorem p74k64 : fixed f74 128 64=269718554177439 :=
  step p74k56 (by decide +kernel : part f74 128 56 8=57708132990269)

private theorem p74k72 : fixed f74 128 72=334279042344364 :=
  step p74k64 (by decide +kernel : part f74 128 64 8=64560488166925)

private theorem p74k80 : fixed f74 128 80=418373144117380 :=
  step p74k72 (by decide +kernel : part f74 128 72 8=84094101773016)

private theorem p74k88 : fixed f74 128 88=479401536458746 :=
  step p74k80 (by decide +kernel : part f74 128 80 8=61028392341366)

private theorem p74k95 : fixed f74 128 95=531530317609380 :=
  step p74k88 (by decide +kernel : part f74 128 88 7=52128781150634)

theorem n74 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 128 95=531530317609380 := f74_eq ▸ p74k95

private def f75 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (295603) 5000), (Rat.mk' (2985) 32), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f75_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f75 := by decide +kernel

private theorem p75k8 : fixed f75 32 8=220525867915 :=
  step (rfl : fixed f75 32 0=0) (by decide +kernel : part f75 32 0 8=220525867915)

private theorem p75k16 : fixed f75 32 16=942630079716 :=
  step p75k8 (by decide +kernel : part f75 32 8 8=722104211801)

private theorem p75k24 : fixed f75 32 24=1830133993018 :=
  step p75k16 (by decide +kernel : part f75 32 16 8=887503913302)

theorem n75 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(7/20),(9/20)⟩,⟨349,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 32 24=1830133993018 := f75_eq ▸ p75k24

private def f76 : Frame := ⟨(Rat.mk' (1) 2), (Rat.mk' (253253) 5000), (Rat.mk' (2985) 32), (Rat.mk' (9) 20), (Rat.mk' (11) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f76_eq : frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f76 := by decide +kernel

private theorem p76k8 : fixed f76 16 8=54876017353 :=
  step (rfl : fixed f76 16 0=0) (by decide +kernel : part f76 16 0 8=54876017353)

private theorem p76k12 : fixed f76 16 12=93459649872 :=
  step p76k8 (by decide +kernel : part f76 16 8 4=38583632519)

theorem n76 : fixed (frame ((⟨⟨⟨(11/25),(1/2)⟩,⟨(7/8),(15/16)⟩,⟨(9/20),(11/20)⟩,⟨299,398⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 16 12=93459649872 := f76_eq ▸ p76k12

private def f85 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (323817) 8000), (Rat.mk' (207602103117) 4000000000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f85_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f85 := by decide +kernel

private theorem p85k8 : fixed f85 64 8=364594674464 :=
  step (rfl : fixed f85 64 0=0) (by decide +kernel : part f85 64 0 8=364594674464)

private theorem p85k16 : fixed f85 64 16=4084285988009 :=
  step p85k8 (by decide +kernel : part f85 64 8 8=3719691313545)

private theorem p85k24 : fixed f85 64 24=12669427705126 :=
  step p85k16 (by decide +kernel : part f85 64 16 8=8585141717117)

private theorem p85k32 : fixed f85 64 32=24440345107257 :=
  step p85k24 (by decide +kernel : part f85 64 24 8=11770917402131)

private theorem p85k40 : fixed f85 64 40=41526601279251 :=
  step p85k32 (by decide +kernel : part f85 64 32 8=17086256171994)

private theorem p85k47 : fixed f85 64 47=53900294594039 :=
  step p85k40 (by decide +kernel : part f85 64 40 7=12373693314788)

theorem n85 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 47=53900294594039 := f85_eq ▸ p85k47

private def f86 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (5598177) 128000), (Rat.mk' (55917182397) 1000000000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f86_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0=f86 := by decide +kernel

private theorem p86k8 : fixed f86 64 8=361153502922 :=
  step (rfl : fixed f86 64 0=0) (by decide +kernel : part f86 64 0 8=361153502922)

private theorem p86k16 : fixed f86 64 16=3934311085992 :=
  step p86k8 (by decide +kernel : part f86 64 8 8=3573157583070)

private theorem p86k24 : fixed f86 64 24=11772542714466 :=
  step p86k16 (by decide +kernel : part f86 64 16 8=7838231628474)

private theorem p86k32 : fixed f86 64 32=21930758631921 :=
  step p86k24 (by decide +kernel : part f86 64 24 8=10158215917455)

private theorem p86k40 : fixed f86 64 40=36220190502071 :=
  step p86k32 (by decide +kernel : part f86 64 32 8=14289431870150)

private theorem p86k47 : fixed f86 64 47=46220945973079 :=
  step p86k40 (by decide +kernel : part f86 64 40 7=10000755471008)

theorem n86 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(15/16),(95313/100000)⟩,⟨(7/20),(2/5)⟩,⟨299,349⟩,⟨(1/2),1⟩⟩,1,0⟩ : Slab).box) 0) 64 47=46220945973079 := f86_eq ▸ p86k47

end Borcea.HighDrift.Light.Ninety299
