import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.L299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3826 : Frame := frame ((⟨⟨⟨(6211/12500),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3826k8 : fixed f3826 16 8=30623906214 :=
  step (rfl : fixed f3826 16 0=0) (by decide +kernel : part f3826 16 0 8=30623906214)

private theorem p3826k13 : fixed f3826 16 13=35942258971 :=
  step p3826k8 (by decide +kernel : part f3826 16 8 5=5318352757)

theorem n3826 : priced ⟨⟨⟨(6211/12500),(491/800)⟩,⟨(3/4),(7/8)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,13,0,1,(931/10000),0,1⟩ :=
  of_fixed p3826k13 (by decide +kernel)

private def f3829 : Frame := frame ((⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3829k8 : fixed f3829 16 8=59550749668 :=
  step (rfl : fixed f3829 16 0=0) (by decide +kernel : part f3829 16 0 8=59550749668)

private theorem p3829k12 : fixed f3829 16 12=86064908125 :=
  step p3829k8 (by decide +kernel : part f3829 16 8 4=26514158457)

theorem n3829 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(7/8),(15/16)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,12,0,1,(831/10000),0,1⟩ :=
  of_fixed p3829k12 (by decide +kernel)

private def f3831 : Frame := frame ((⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ : Slab).box) 0

private theorem p3831k8 : fixed f3831 16 8=53078711469 :=
  step (rfl : fixed f3831 16 0=0) (by decide +kernel : part f3831 16 0 8=53078711469)

private theorem p3831k14 : fixed f3831 16 14=98895707505 :=
  step p3831k8 (by decide +kernel : part f3831 16 8 6=45816996036)

theorem n3831 : priced ⟨⟨⟨(19/50),(6211/12500)⟩,⟨(15/16),(31/32)⟩,⟨(11/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,0⟩ ⟨.gaussian,16,14,0,1,(89/1000),0,1⟩ :=
  of_fixed p3831k14 (by decide +kernel)

private def f3835 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3835k8 : fixed f3835 64 8=338136016430 :=
  step (rfl : fixed f3835 64 0=0) (by decide +kernel : part f3835 64 0 8=338136016430)

private theorem p3835k16 : fixed f3835 64 16=3006578732710 :=
  step p3835k8 (by decide +kernel : part f3835 64 8 8=2668442716280)

private theorem p3835k24 : fixed f3835 64 24=6763050332024 :=
  step p3835k16 (by decide +kernel : part f3835 64 16 8=3756471599314)

private theorem p3835k32 : fixed f3835 64 32=9168374665954 :=
  step p3835k24 (by decide +kernel : part f3835 64 24 8=2405324333930)

private theorem p3835k40 : fixed f3835 64 40=10410329465989 :=
  step p3835k32 (by decide +kernel : part f3835 64 32 8=1241954800035)

private theorem p3835k48 : fixed f3835 64 48=11363461457239 :=
  step p3835k40 (by decide +kernel : part f3835 64 40 8=953131991250)

private theorem p3835k56 : fixed f3835 64 56=13762699530446 :=
  step p3835k48 (by decide +kernel : part f3835 64 48 8=2399238073207)

private theorem p3835k59 : fixed f3835 64 59=17519172972811 :=
  step p3835k56 (by decide +kernel : part f3835 64 56 3=3756473442365)

theorem n3835 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(11/20),(13/20)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.split,64,59,0,1,(1263/10000),(21/100),(359/1000)⟩ :=
  of_fixed p3835k59 (by decide +kernel)

private def f3836 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(13/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ : Slab).box) 0

private theorem p3836k8 : fixed f3836 16 8=35333256997 :=
  step (rfl : fixed f3836 16 0=0) (by decide +kernel : part f3836 16 0 8=35333256997)

private theorem p3836k15 : fixed f3836 16 15=43274870857 :=
  step p3836k8 (by decide +kernel : part f3836 16 8 7=7941613860)

theorem n3836 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(13/20),(3/4)⟩,⟨299,500⟩,⟨0,1⟩⟩,1,2⟩ ⟨.split,16,15,0,1,(23/250),(9/50),(379/1000)⟩ :=
  of_fixed p3836k15 (by decide +kernel)

private def f3838 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3838k8 : fixed f3838 128 8=390060829801 :=
  step (rfl : fixed f3838 128 0=0) (by decide +kernel : part f3838 128 0 8=390060829801)

private theorem p3838k16 : fixed f3838 128 16=5308493099531 :=
  step p3838k8 (by decide +kernel : part f3838 128 8 8=4918432269730)

private theorem p3838k24 : fixed f3838 128 24=20686894221525 :=
  step p3838k16 (by decide +kernel : part f3838 128 16 8=15378401121994)

private theorem p3838k32 : fixed f3838 128 32=46463454928530 :=
  step p3838k24 (by decide +kernel : part f3838 128 24 8=25776560707005)

private theorem p3838k40 : fixed f3838 128 40=76278513288275 :=
  step p3838k32 (by decide +kernel : part f3838 128 32 8=29815058359745)

private theorem p3838k48 : fixed f3838 128 48=103267049143779 :=
  step p3838k40 (by decide +kernel : part f3838 128 40 8=26988535855504)

private theorem p3838k56 : fixed f3838 128 56=124107503401446 :=
  step p3838k48 (by decide +kernel : part f3838 128 48 8=20840454257667)

private theorem p3838k64 : fixed f3838 128 64=138882076913521 :=
  step p3838k56 (by decide +kernel : part f3838 128 56 8=14774573512075)

private theorem p3838k72 : fixed f3838 128 72=149206964337423 :=
  step p3838k64 (by decide +kernel : part f3838 128 64 8=10324887423902)

private theorem p3838k80 : fixed f3838 128 80=156863679764108 :=
  step p3838k72 (by decide +kernel : part f3838 128 72 8=7656715426685)

private theorem p3838k88 : fixed f3838 128 88=163385032068513 :=
  step p3838k80 (by decide +kernel : part f3838 128 80 8=6521352304405)

private theorem p3838k96 : fixed f3838 128 96=170339423206881 :=
  step p3838k88 (by decide +kernel : part f3838 128 88 8=6954391138368)

private theorem p3838k104 : fixed f3838 128 104=180549884067700 :=
  step p3838k96 (by decide +kernel : part f3838 128 96 8=10210460860819)

private theorem p3838k112 : fixed f3838 128 112=203469583438366 :=
  step p3838k104 (by decide +kernel : part f3838 128 104 8=22919699370666)

private theorem p3838k120 : fixed f3838 128 120=291758607952113 :=
  step p3838k112 (by decide +kernel : part f3838 128 112 8=88289024513747)

private theorem p3838k121 : fixed f3838 128 121=317852438000079 :=
  step p3838k120 (by decide +kernel : part f3838 128 120 1=26093830047966)

theorem n3838 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨299,400⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,128,121,0,1,(23/250),0,1⟩ :=
  of_fixed p3838k121 (by decide +kernel)

private def f3839 : Frame := frame ((⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,0⟩ : Slab).box) 0

private theorem p3839k8 : fixed f3839 32 8=160710282051 :=
  step (rfl : fixed f3839 32 0=0) (by decide +kernel : part f3839 32 0 8=160710282051)

private theorem p3839k16 : fixed f3839 32 16=362944263303 :=
  step p3839k8 (by decide +kernel : part f3839 32 8 8=202233981252)

private theorem p3839k24 : fixed f3839 32 24=393756239702 :=
  step p3839k16 (by decide +kernel : part f3839 32 16 8=30811976399)

private theorem p3839k30 : fixed f3839 32 30=570544021093 :=
  step p3839k24 (by decide +kernel : part f3839 32 24 6=176787781391)

theorem n3839 : priced ⟨⟨⟨(19/50),(10961/25000)⟩,⟨(31/32),1⟩,⟨(11/20),(3/4)⟩,⟨400,500⟩,⟨0,1⟩⟩,2,0⟩ ⟨.radial,32,30,0,1,(23/250),0,1⟩ :=
  of_fixed p3839k30 (by decide +kernel)

end Borcea.HighDrift.Light.L299
