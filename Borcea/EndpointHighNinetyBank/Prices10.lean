import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Ninety299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f312 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (436449) 10000), (Rat.mk' (505521) 10000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f312_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0=f312 := by decide +kernel

private theorem p312k8 : fixed f312 128 8=396650577759 :=
  step (rfl : fixed f312 128 0=0) (by decide +kernel : part f312 128 0 8=396650577759)

private theorem p312k16 : fixed f312 128 16=5705808542570 :=
  step p312k8 (by decide +kernel : part f312 128 8 8=5309157964811)

private theorem p312k24 : fixed f312 128 24=24328934273523 :=
  step p312k16 (by decide +kernel : part f312 128 16 8=18623125730953)

private theorem p312k32 : fixed f312 128 32=61492076549123 :=
  step p312k24 (by decide +kernel : part f312 128 24 8=37163142275600)

private theorem p312k40 : fixed f312 128 40=115895025853614 :=
  step p312k32 (by decide +kernel : part f312 128 32 8=54402949304491)

private theorem p312k48 : fixed f312 128 48=182273453539068 :=
  step p312k40 (by decide +kernel : part f312 128 40 8=66378427685454)

private theorem p312k56 : fixed f312 128 56=256026215275209 :=
  step p312k48 (by decide +kernel : part f312 128 48 8=73752761736141)

private theorem p312k64 : fixed f312 128 64=336566028167024 :=
  step p312k56 (by decide +kernel : part f312 128 56 8=80539812891815)

private theorem p312k72 : fixed f312 128 72=429703170225488 :=
  step p312k64 (by decide +kernel : part f312 128 64 8=93137142058464)

private theorem p312k80 : fixed f312 128 80=549635247394579 :=
  step p312k72 (by decide +kernel : part f312 128 72 8=119932077169091)

private theorem p312k88 : fixed f312 128 88=631961284686552 :=
  step p312k80 (by decide +kernel : part f312 128 80 8=82326037291973)

private theorem p312k96 : fixed f312 128 96=708394429107939 :=
  step p312k88 (by decide +kernel : part f312 128 88 8=76433144421387)

private theorem p312k102 : fixed f312 128 102=794373356172590 :=
  step p312k96 (by decide +kernel : part f312 128 96 6=85978927064651)

theorem n312 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨312,324⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0) 128 102=794373356172590 := f312_eq ▸ p312k102

private def f314 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f314_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f314 := by decide +kernel

private theorem p314k8 : fixed f314 128 8=395388145541 :=
  step (rfl : fixed f314 128 0=0) (by decide +kernel : part f314 128 0 8=395388145541)

private theorem p314k16 : fixed f314 128 16=5627481046778 :=
  step p314k8 (by decide +kernel : part f314 128 8 8=5232092901237)

private theorem p314k24 : fixed f314 128 24=23575492711975 :=
  step p314k16 (by decide +kernel : part f314 128 16 8=17948011665197)

private theorem p314k32 : fixed f314 128 32=58177564952348 :=
  step p314k24 (by decide +kernel : part f314 128 24 8=34602072240373)

private theorem p314k40 : fixed f314 128 40=106467922436282 :=
  step p314k32 (by decide +kernel : part f314 128 32 8=48290357483934)

private theorem p314k48 : fixed f314 128 48=161817016067668 :=
  step p314k40 (by decide +kernel : part f314 128 40 8=55349093631386)

private theorem p314k56 : fixed f314 128 56=218639081484070 :=
  step p314k48 (by decide +kernel : part f314 128 48 8=56822065416402)

private theorem p314k64 : fixed f314 128 64=274903814221547 :=
  step p314k56 (by decide +kernel : part f314 128 56 8=56264732737477)

private theorem p314k72 : fixed f314 128 72=332646337674026 :=
  step p314k64 (by decide +kernel : part f314 128 64 8=57742523452479)

private theorem p314k80 : fixed f314 128 80=398830846779493 :=
  step p314k72 (by decide +kernel : part f314 128 72 8=66184509105467)

private theorem p314k88 : fixed f314 128 88=478607479551913 :=
  step p314k80 (by decide +kernel : part f314 128 80 8=79776632772420)

private theorem p314k96 : fixed f314 128 96=567825513962668 :=
  step p314k88 (by decide +kernel : part f314 128 88 8=89218034410755)

private theorem p314k104 : fixed f314 128 104=712952709374041 :=
  step p314k96 (by decide +kernel : part f314 128 96 8=145127195411373)

private theorem p314k107 : fixed f314 128 107=800007218285590 :=
  step p314k104 (by decide +kernel : part f314 128 104 3=87054508911549)

theorem n314 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=800007218285590 := f314_eq ▸ p314k107

private def f315 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (3346109) 80000), (Rat.mk' (505521) 10000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f315_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ : Slab).box) 0=f315 := by decide +kernel

private theorem p315k8 : fixed f315 128 8=395388145541 :=
  step (rfl : fixed f315 128 0=0) (by decide +kernel : part f315 128 0 8=395388145541)

private theorem p315k16 : fixed f315 128 16=5627481046778 :=
  step p315k8 (by decide +kernel : part f315 128 8 8=5232092901237)

private theorem p315k24 : fixed f315 128 24=23575492711975 :=
  step p315k16 (by decide +kernel : part f315 128 16 8=17948011665197)

private theorem p315k32 : fixed f315 128 32=58177564952348 :=
  step p315k24 (by decide +kernel : part f315 128 24 8=34602072240373)

private theorem p315k40 : fixed f315 128 40=106467922436282 :=
  step p315k32 (by decide +kernel : part f315 128 32 8=48290357483934)

private theorem p315k48 : fixed f315 128 48=161817016067668 :=
  step p315k40 (by decide +kernel : part f315 128 40 8=55349093631386)

private theorem p315k56 : fixed f315 128 56=218639081484070 :=
  step p315k48 (by decide +kernel : part f315 128 48 8=56822065416402)

private theorem p315k64 : fixed f315 128 64=274903814221547 :=
  step p315k56 (by decide +kernel : part f315 128 56 8=56264732737477)

private theorem p315k72 : fixed f315 128 72=332646337674026 :=
  step p315k64 (by decide +kernel : part f315 128 64 8=57742523452479)

private theorem p315k80 : fixed f315 128 80=398830846779493 :=
  step p315k72 (by decide +kernel : part f315 128 72 8=66184509105467)

private theorem p315k88 : fixed f315 128 88=478607479551913 :=
  step p315k80 (by decide +kernel : part f315 128 80 8=79776632772420)

private theorem p315k96 : fixed f315 128 96=567825513962668 :=
  step p315k88 (by decide +kernel : part f315 128 88 8=89218034410755)

private theorem p315k104 : fixed f315 128 104=712952709374041 :=
  step p315k96 (by decide +kernel : part f315 128 96 8=145127195411373)

theorem n315 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,64,0⟩ : Slab).box) 0) 128 104=712952709374041 := f315_eq ▸ p315k104

private def f318 : Frame := ⟨(Rat.mk' (31) 80), (Rat.mk' (906471) 20000), (Rat.mk' (335389) 6400), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f318_eq : frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f318 := by decide +kernel

private theorem p318k8 : fixed f318 128 8=396135735579 :=
  step (rfl : fixed f318 128 0=0) (by decide +kernel : part f318 128 0 8=396135735579)

private theorem p318k16 : fixed f318 128 16=5674361955351 :=
  step p318k8 (by decide +kernel : part f318 128 8 8=5278226219772)

private theorem p318k24 : fixed f318 128 24=24033716826523 :=
  step p318k16 (by decide +kernel : part f318 128 16 8=18359354871172)

private theorem p318k32 : fixed f318 128 32=60234273927308 :=
  step p318k24 (by decide +kernel : part f318 128 24 8=36200557100785)

private theorem p318k40 : fixed f318 128 40=112454872073259 :=
  step p318k32 (by decide +kernel : part f318 128 32 8=52220598145951)

private theorem p318k48 : fixed f318 128 48=175143617831410 :=
  step p318k40 (by decide +kernel : part f318 128 40 8=62688745758151)

private theorem p318k56 : fixed f318 128 56=243670650865994 :=
  step p318k48 (by decide +kernel : part f318 128 48 8=68527033034584)

private theorem p318k64 : fixed f318 128 64=317424388094704 :=
  step p318k56 (by decide +kernel : part f318 128 56 8=73753737228710)

private theorem p318k72 : fixed f318 128 72=401818344081012 :=
  step p318k64 (by decide +kernel : part f318 128 64 8=84393955986308)

private theorem p318k80 : fixed f318 128 80=509747782308400 :=
  step p318k72 (by decide +kernel : part f318 128 72 8=107929438227388)

private theorem p318k88 : fixed f318 128 88=581238170531984 :=
  step p318k80 (by decide +kernel : part f318 128 80 8=71490388223584)

private theorem p318k96 : fixed f318 128 96=645816610028859 :=
  step p318k88 (by decide +kernel : part f318 128 88 8=64578439496875)

private theorem p318k104 : fixed f318 128 104=752558439305327 :=
  step p318k96 (by decide +kernel : part f318 128 96 8=106741829276468)

private theorem p318k107 : fixed f318 128 107=818100823706779 :=
  step p318k104 (by decide +kernel : part f318 128 104 3=65542384401452)

theorem n318 : fixed (frame ((⟨⟨⟨(19/50),(31/80)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=818100823706779 := f318_eq ▸ p318k107

private def f319 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (2413071) 51200), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f319_eq : frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f319 := by decide +kernel

private theorem p319k8 : fixed f319 128 8=395599307795 :=
  step (rfl : fixed f319 128 0=0) (by decide +kernel : part f319 128 0 8=395599307795)

private theorem p319k16 : fixed f319 128 16=5641710292519 :=
  step p319k8 (by decide +kernel : part f319 128 8 8=5246110984724)

private theorem p319k24 : fixed f319 128 24=23729299917493 :=
  step p319k16 (by decide +kernel : part f319 128 16 8=18087589624974)

private theorem p319k32 : fixed f319 128 32=58950753495255 :=
  step p319k24 (by decide +kernel : part f319 128 24 8=35221453577762)

private theorem p319k40 : fixed f319 128 40=108987697534120 :=
  step p319k32 (by decide +kernel : part f319 128 32 8=50036944038865)

private theorem p319k48 : fixed f319 128 48=168053286125064 :=
  step p319k40 (by decide +kernel : part f319 128 40 8=59065588590944)

private theorem p319k56 : fixed f319 128 56=231548975049392 :=
  step p319k48 (by decide +kernel : part f319 128 48 8=63495688924328)

private theorem p319k64 : fixed f319 128 64=298895152304338 :=
  step p319k56 (by decide +kernel : part f319 128 56 8=67346177254946)

private theorem p319k72 : fixed f319 128 72=375178869592207 :=
  step p319k64 (by decide +kernel : part f319 128 64 8=76283717287869)

private theorem p319k80 : fixed f319 128 80=472532987594939 :=
  step p319k72 (by decide +kernel : part f319 128 72 8=97354118002732)

private theorem p319k88 : fixed f319 128 88=535915862997717 :=
  step p319k80 (by decide +kernel : part f319 128 80 8=63382875402778)

private theorem p319k96 : fixed f319 128 96=592745366340316 :=
  step p319k88 (by decide +kernel : part f319 128 88 8=56829503342599)

private theorem p319k104 : fixed f319 128 104=687472302716323 :=
  step p319k96 (by decide +kernel : part f319 128 96 8=94726936376007)

private theorem p319k107 : fixed f319 128 107=746278869338360 :=
  step p319k104 (by decide +kernel : part f319 128 104 3=58806566622037)

theorem n319 : fixed (frame ((⟨⟨⟨(31/80),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 128 107=746278869338360 := f319_eq ▸ p319k107

private def f321 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f321_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ : Slab).box) 0=f321 := by decide +kernel

private theorem p321k8 : fixed f321 64 8=358935568499 :=
  step (rfl : fixed f321 64 0=0) (by decide +kernel : part f321 64 0 8=358935568499)

private theorem p321k16 : fixed f321 64 16=3787805844973 :=
  step p321k8 (by decide +kernel : part f321 64 8 8=3428870276474)

private theorem p321k24 : fixed f321 64 24=10469457438024 :=
  step p321k16 (by decide +kernel : part f321 64 16 8=6681651593051)

private theorem p321k32 : fixed f321 64 32=16912657046942 :=
  step p321k24 (by decide +kernel : part f321 64 24 8=6443199608918)

private theorem p321k40 : fixed f321 64 40=22046844604356 :=
  step p321k32 (by decide +kernel : part f321 64 32 8=5134187557414)

private theorem p321k48 : fixed f321 64 48=28490504452633 :=
  step p321k40 (by decide +kernel : part f321 64 40 8=6443659848277)

private theorem p321k54 : fixed f321 64 54=43257484264863 :=
  step p321k48 (by decide +kernel : part f321 64 48 6=14766979812230)

theorem n321 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨324,349⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ : Slab).box) 0) 64 54=43257484264863 := f321_eq ▸ p321k54

private def f324 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f324_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f324 := by decide +kernel

private theorem p324k8 : fixed f324 128 8=396144540233 :=
  step (rfl : fixed f324 128 0=0) (by decide +kernel : part f324 128 0 8=396144540233)

private theorem p324k16 : fixed f324 128 16=5674831243885 :=
  step p324k8 (by decide +kernel : part f324 128 8 8=5278686703652)

private theorem p324k24 : fixed f324 128 24=24038010829194 :=
  step p324k16 (by decide +kernel : part f324 128 16 8=18363179585309)

private theorem p324k32 : fixed f324 128 32=60252715957780 :=
  step p324k24 (by decide +kernel : part f324 128 24 8=36214705128586)

private theorem p324k40 : fixed f324 128 40=112506685017027 :=
  step p324k32 (by decide +kernel : part f324 128 32 8=52253969059247)

private theorem p324k48 : fixed f324 128 48=175255530111285 :=
  step p324k40 (by decide +kernel : part f324 128 40 8=62748845094258)

private theorem p324k56 : fixed f324 128 56=243875589778910 :=
  step p324k48 (by decide +kernel : part f324 128 48 8=68620059667625)

private theorem p324k64 : fixed f324 128 64=317765450880340 :=
  step p324k56 (by decide +kernel : part f324 128 56 8=73889861101430)

private theorem p324k72 : fixed f324 128 72=402365028589095 :=
  step p324k64 (by decide +kernel : part f324 128 64 8=84599577708755)

private theorem p324k80 : fixed f324 128 80=510834326492102 :=
  step p324k72 (by decide +kernel : part f324 128 72 8=108469297903007)

private theorem p324k88 : fixed f324 128 88=583412562885630 :=
  step p324k80 (by decide +kernel : part f324 128 80 8=72578236393528)

private theorem p324k96 : fixed f324 128 96=649678271103689 :=
  step p324k88 (by decide +kernel : part f324 128 88 8=66265708218059)

private theorem p324k104 : fixed f324 128 104=759217509575161 :=
  step p324k96 (by decide +kernel : part f324 128 96 8=109539238471472)

private theorem p324k107 : fixed f324 128 107=826429921793479 :=
  step p324k104 (by decide +kernel : part f324 128 104 3=67212412218318)

theorem n324 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 107=826429921793479 := f324_eq ▸ p324k107

private def f326 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f326_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0=f326 := by decide +kernel

private theorem p326k8 : fixed f326 128 8=396144540233 :=
  step (rfl : fixed f326 128 0=0) (by decide +kernel : part f326 128 0 8=396144540233)

private theorem p326k16 : fixed f326 128 16=5674831243885 :=
  step p326k8 (by decide +kernel : part f326 128 8 8=5278686703652)

private theorem p326k24 : fixed f326 128 24=24038010829194 :=
  step p326k16 (by decide +kernel : part f326 128 16 8=18363179585309)

private theorem p326k32 : fixed f326 128 32=60252715957780 :=
  step p326k24 (by decide +kernel : part f326 128 24 8=36214705128586)

private theorem p326k40 : fixed f326 128 40=112506685017027 :=
  step p326k32 (by decide +kernel : part f326 128 32 8=52253969059247)

private theorem p326k48 : fixed f326 128 48=175255530111285 :=
  step p326k40 (by decide +kernel : part f326 128 40 8=62748845094258)

private theorem p326k56 : fixed f326 128 56=243875589778910 :=
  step p326k48 (by decide +kernel : part f326 128 48 8=68620059667625)

private theorem p326k64 : fixed f326 128 64=317765450880340 :=
  step p326k56 (by decide +kernel : part f326 128 56 8=73889861101430)

private theorem p326k72 : fixed f326 128 72=402365028589095 :=
  step p326k64 (by decide +kernel : part f326 128 64 8=84599577708755)

private theorem p326k80 : fixed f326 128 80=510834326492102 :=
  step p326k72 (by decide +kernel : part f326 128 72 8=108469297903007)

private theorem p326k88 : fixed f326 128 88=583412562885630 :=
  step p326k80 (by decide +kernel : part f326 128 80 8=72578236393528)

private theorem p326k96 : fixed f326 128 96=649678271103689 :=
  step p326k88 (by decide +kernel : part f326 128 88 8=66265708218059)

private theorem p326k104 : fixed f326 128 104=759217509575161 :=
  step p326k96 (by decide +kernel : part f326 128 96 8=109539238471472)

private theorem p326k107 : fixed f326 128 107=826429921793479 :=
  step p326k104 (by decide +kernel : part f326 128 104 3=67212412218318)

theorem n326 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,64,128⟩ : Slab).box) 0) 128 107=826429921793479 := f326_eq ▸ p326k107

private def f327 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f327_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0=f327 := by decide +kernel

private theorem p327k8 : fixed f327 128 8=396144540233 :=
  step (rfl : fixed f327 128 0=0) (by decide +kernel : part f327 128 0 8=396144540233)

private theorem p327k16 : fixed f327 128 16=5674831243885 :=
  step p327k8 (by decide +kernel : part f327 128 8 8=5278686703652)

private theorem p327k24 : fixed f327 128 24=24038010829194 :=
  step p327k16 (by decide +kernel : part f327 128 16 8=18363179585309)

private theorem p327k32 : fixed f327 128 32=60252715957780 :=
  step p327k24 (by decide +kernel : part f327 128 24 8=36214705128586)

private theorem p327k40 : fixed f327 128 40=112506685017027 :=
  step p327k32 (by decide +kernel : part f327 128 32 8=52253969059247)

private theorem p327k48 : fixed f327 128 48=175255530111285 :=
  step p327k40 (by decide +kernel : part f327 128 40 8=62748845094258)

private theorem p327k56 : fixed f327 128 56=243875589778910 :=
  step p327k48 (by decide +kernel : part f327 128 48 8=68620059667625)

private theorem p327k64 : fixed f327 128 64=317765450880340 :=
  step p327k56 (by decide +kernel : part f327 128 56 8=73889861101430)

private theorem p327k72 : fixed f327 128 72=402365028589095 :=
  step p327k64 (by decide +kernel : part f327 128 64 8=84599577708755)

private theorem p327k80 : fixed f327 128 80=510834326492102 :=
  step p327k72 (by decide +kernel : part f327 128 72 8=108469297903007)

private theorem p327k88 : fixed f327 128 88=583412562885630 :=
  step p327k80 (by decide +kernel : part f327 128 80 8=72578236393528)

private theorem p327k96 : fixed f327 128 96=649678271103689 :=
  step p327k88 (by decide +kernel : part f327 128 88 8=66265708218059)

private theorem p327k103 : fixed f327 128 103=741108193897561 :=
  step p327k96 (by decide +kernel : part f327 128 96 7=91429922793872)

theorem n327 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,128,0⟩ : Slab).box) 0) 128 103=741108193897561 := f327_eq ▸ p327k103

private def f328 : Frame := ⟨(Rat.mk' (79) 200), (Rat.mk' (906471) 20000), (Rat.mk' (2178109) 40000), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f328_eq : frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0=f328 := by decide +kernel

private theorem p328k8 : fixed f328 128 8=394187806738 :=
  step (rfl : fixed f328 128 0=0) (by decide +kernel : part f328 128 0 8=394187806738)

private theorem p328k16 : fixed f328 128 16=5555055525585 :=
  step p328k8 (by decide +kernel : part f328 128 8 8=5160867718847)

private theorem p328k24 : fixed f328 128 24=22910506617886 :=
  step p328k16 (by decide +kernel : part f328 128 16 8=17355451092301)

private theorem p328k32 : fixed f328 128 32=55431258703220 :=
  step p328k24 (by decide +kernel : part f328 128 24 8=32520752085334)

private theorem p328k40 : fixed f328 128 40=99241568294738 :=
  step p328k32 (by decide +kernel : part f328 128 32 8=43810309591518)

private theorem p328k48 : fixed f328 128 48=147498069457641 :=
  step p328k40 (by decide +kernel : part f328 128 40 8=48256501162903)

private theorem p328k56 : fixed f328 128 56=195042881063285 :=
  step p328k48 (by decide +kernel : part f328 128 48 8=47544811605644)

private theorem p328k64 : fixed f328 128 64=240335502468644 :=
  step p328k56 (by decide +kernel : part f328 128 56 8=45292621405359)

private theorem p328k72 : fixed f328 128 72=285368053247413 :=
  step p328k64 (by decide +kernel : part f328 128 64 8=45032550778769)

private theorem p328k80 : fixed f328 128 80=335994861072565 :=
  step p328k72 (by decide +kernel : part f328 128 72 8=50626807825152)

private theorem p328k88 : fixed f328 128 88=396303047497783 :=
  step p328k80 (by decide +kernel : part f328 128 80 8=60308186425218)

private theorem p328k96 : fixed f328 128 96=462568755715842 :=
  step p328k88 (by decide +kernel : part f328 128 88 8=66265708218059)

private theorem p328k104 : fixed f328 128 104=572107994187314 :=
  step p328k96 (by decide +kernel : part f328 128 96 8=109539238471472)

private theorem p328k107 : fixed f328 128 107=639320406405632 :=
  step p328k104 (by decide +kernel : part f328 128 104 3=67212412218318)

theorem n328 : fixed (frame ((⟨⟨⟨(19/50),(79/200)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨324,349⟩,⟨(3/4),1⟩⟩,32,0⟩ : Slab).box) 0) 128 107=639320406405632 := f328_eq ▸ p328k107

private def f333 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f333_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ : Slab).box) 0=f333 := by decide +kernel

private theorem p333k8 : fixed f333 64 8=359139301299 :=
  step (rfl : fixed f333 64 0=0) (by decide +kernel : part f333 64 0 8=359139301299)

private theorem p333k16 : fixed f333 64 16=3796177494984 :=
  step p333k8 (by decide +kernel : part f333 64 8 8=3437038193685)

private theorem p333k24 : fixed f333 64 24=10517503606817 :=
  step p333k16 (by decide +kernel : part f333 64 16 8=6721326111833)

private theorem p333k32 : fixed f333 64 32=17039957806780 :=
  step p333k24 (by decide +kernel : part f333 64 24 8=6522454199963)

private theorem p333k40 : fixed f333 64 40=22305516330669 :=
  step p333k32 (by decide +kernel : part f333 64 32 8=5265558523889)

private theorem p333k48 : fixed f333 64 48=29143867933228 :=
  step p333k40 (by decide +kernel : part f333 64 40 8=6838351602559)

private theorem p333k54 : fixed f333 64 54=44913972078217 :=
  step p333k48 (by decide +kernel : part f333 64 48 6=15770104144989)

theorem n333 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,16,32⟩ : Slab).box) 0) 64 54=44913972078217 := f333_eq ▸ p333k54

private def f335 : Frame := ⟨(Rat.mk' (161) 400), (Rat.mk' (57847829) 1280000), (Rat.mk' (2099601) 40000), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f335_eq : frame ((⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f335 := by decide +kernel

private theorem p335k8 : fixed f335 128 8=396192458751 :=
  step (rfl : fixed f335 128 0=0) (by decide +kernel : part f335 128 0 8=396192458751)

private theorem p335k16 : fixed f335 128 16=5677699742527 :=
  step p335k8 (by decide +kernel : part f335 128 8 8=5281507283776)

private theorem p335k24 : fixed f335 128 24=24064668928945 :=
  step p335k16 (by decide +kernel : part f335 128 16 8=18386969186418)

private theorem p335k32 : fixed f335 128 32=60366098907455 :=
  step p335k24 (by decide +kernel : part f335 128 24 8=36301429978510)

private theorem p335k40 : fixed f335 128 40=112816839088561 :=
  step p335k32 (by decide +kernel : part f335 128 32 8=52450740181106)

private theorem p335k48 : fixed f335 128 48=175899885585863 :=
  step p335k40 (by decide +kernel : part f335 128 40 8=63083046497302)

private theorem p335k56 : fixed f335 128 56=244997767078992 :=
  step p335k48 (by decide +kernel : part f335 128 48 8=69097881493129)

private theorem p335k64 : fixed f335 128 64=319519462279952 :=
  step p335k56 (by decide +kernel : part f335 128 56 8=74521695200960)

private theorem p335k72 : fixed f335 128 72=404958888601033 :=
  step p335k64 (by decide +kernel : part f335 128 64 8=85439426321081)

private theorem p335k80 : fixed f335 128 80=514822479499741 :=
  step p335k72 (by decide +kernel : part f335 128 72 8=109863590898708)

private theorem p335k88 : fixed f335 128 88=589222024846479 :=
  step p335k80 (by decide +kernel : part f335 128 80 8=74399545346738)

private theorem p335k96 : fixed f335 128 96=657956884148323 :=
  step p335k88 (by decide +kernel : part f335 128 88 8=68734859301844)

private theorem p335k104 : fixed f335 128 104=771522386924532 :=
  step p335k96 (by decide +kernel : part f335 128 96 8=113565502776209)

private theorem p335k108 : fixed f335 128 108=870100112432276 :=
  step p335k104 (by decide +kernel : part f335 128 104 4=98577725507744)

theorem n335 : fixed (frame ((⟨⟨⟨(79/200),(161/400)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 108=870100112432276 := f335_eq ▸ p335k108

private def f336 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (240261749) 5120000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f336_eq : frame ((⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0=f336 := by decide +kernel

private theorem p336k8 : fixed f336 128 8=395678901782 :=
  step (rfl : fixed f336 128 0=0) (by decide +kernel : part f336 128 0 8=395678901782)

private theorem p336k16 : fixed f336 128 16=5646369963332 :=
  step p336k8 (by decide +kernel : part f336 128 8 8=5250691061550)

private theorem p336k24 : fixed f336 128 24=23772469459239 :=
  step p336k16 (by decide +kernel : part f336 128 16 8=18126099495907)

private theorem p336k32 : fixed f336 128 32=59132416689081 :=
  step p336k24 (by decide +kernel : part f336 128 24 8=35359947229842)

private theorem p336k40 : fixed f336 128 40=109479403621935 :=
  step p336k32 (by decide +kernel : part f336 128 32 8=50346986932854)

private theorem p336k48 : fixed f336 128 48=169064238330461 :=
  step p336k40 (by decide +kernel : part f336 128 40 8=59584834708526)

private theorem p336k56 : fixed f336 128 56=233293376998007 :=
  step p336k48 (by decide +kernel : part f336 128 48 8=64229138667546)

private theorem p336k64 : fixed f336 128 64=301600986101909 :=
  step p336k56 (by decide +kernel : part f336 128 56 8=68307609103902)

private theorem p336k72 : fixed f336 128 72=379159821589250 :=
  step p336k64 (by decide +kernel : part f336 128 64 8=77558835487341)

private theorem p336k80 : fixed f336 128 80=478714584438447 :=
  step p336k72 (by decide +kernel : part f336 128 72 8=99554762849197)

private theorem p336k88 : fixed f336 128 88=545086095404962 :=
  step p336k80 (by decide +kernel : part f336 128 80 8=66371510966515)

private theorem p336k96 : fixed f336 128 96=606023999058228 :=
  step p336k88 (by decide +kernel : part f336 128 88 8=60937903653266)

private theorem p336k104 : fixed f336 128 104=707519627278170 :=
  step p336k96 (by decide +kernel : part f336 128 96 8=101495628219942)

private theorem p336k108 : fixed f336 128 108=796683929785672 :=
  step p336k104 (by decide +kernel : part f336 128 104 4=89164302507502)

theorem n336 : fixed (frame ((⟨⟨⟨(161/400),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,324⟩,⟨(3/4),1⟩⟩,16,32⟩ : Slab).box) 0) 128 108=796683929785672 := f336_eq ▸ p336k108

private def f337 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (2) 5), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f337_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0=f337 := by decide +kernel

private theorem p337k8 : fixed f337 64 8=352669418103 :=
  step (rfl : fixed f337 64 0=0) (by decide +kernel : part f337 64 0 8=352669418103)

private theorem p337k16 : fixed f337 64 16=3570892567019 :=
  step p337k8 (by decide +kernel : part f337 64 8 8=3218223148916)

private theorem p337k24 : fixed f337 64 24=9627082680137 :=
  step p337k16 (by decide +kernel : part f337 64 16 8=6056190113118)

private theorem p337k32 : fixed f337 64 32=15866227286141 :=
  step p337k24 (by decide +kernel : part f337 64 24 8=6239144606004)

private theorem p337k40 : fixed f337 64 40=22442006983926 :=
  step p337k32 (by decide +kernel : part f337 64 32 8=6575779697785)

private theorem p337k48 : fixed f337 64 48=32004846825824 :=
  step p337k40 (by decide +kernel : part f337 64 40 8=9562839841898)

private theorem p337k54 : fixed f337 64 54=48011051465089 :=
  step p337k48 (by decide +kernel : part f337 64 48 6=16006204639265)

theorem n337 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(2/5),(9/20)⟩,⟨299,324⟩,⟨(1/2),1⟩⟩,16,32⟩ : Slab).box) 0) 64 54=48011051465089 := f337_eq ▸ p337k54

private def f339 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (136161) 2500), (Rat.mk' (7) 20), (Rat.mk' (9) 20), (Rat.mk' (1) 2), (Rat.mk' (3) 4)⟩

private theorem f339_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ : Slab).box) 0=f339 := by decide +kernel

private theorem p339k8 : fixed f339 128 8=396169002762 :=
  step (rfl : fixed f339 128 0=0) (by decide +kernel : part f339 128 0 8=396169002762)

private theorem p339k16 : fixed f339 128 16=5670700826675 :=
  step p339k8 (by decide +kernel : part f339 128 8 8=5274531823913)

private theorem p339k24 : fixed f339 128 24=23915984817141 :=
  step p339k16 (by decide +kernel : part f339 128 16 8=18245283990466)

private theorem p339k32 : fixed f339 128 32=59255988972575 :=
  step p339k24 (by decide +kernel : part f339 128 24 8=35340004155434)

private theorem p339k40 : fixed f339 128 40=108192345601694 :=
  step p339k32 (by decide +kernel : part f339 128 32 8=48936356629119)

private theorem p339k48 : fixed f339 128 48=162574712980199 :=
  step p339k40 (by decide +kernel : part f339 128 40 8=54382367378505)

private theorem p339k56 : fixed f339 128 56=214880673682461 :=
  step p339k48 (by decide +kernel : part f339 128 48 8=52305960702262)

private theorem p339k64 : fixed f339 128 64=261300408819057 :=
  step p339k56 (by decide +kernel : part f339 128 56 8=46419735136596)

private theorem p339k72 : fixed f339 128 72=301882884431367 :=
  step p339k64 (by decide +kernel : part f339 128 64 8=40582475612310)

private theorem p339k80 : fixed f339 128 80=339574636045994 :=
  step p339k72 (by decide +kernel : part f339 128 72 8=37691751614627)

private theorem p339k88 : fixed f339 128 88=380422918559927 :=
  step p339k80 (by decide +kernel : part f339 128 80 8=40848282513933)

private theorem p339k96 : fixed f339 128 96=438808297801414 :=
  step p339k88 (by decide +kernel : part f339 128 88 8=58385379241487)

private theorem p339k104 : fixed f339 128 104=554000946013696 :=
  step p339k96 (by decide +kernel : part f339 128 96 8=115192648212282)

private theorem p339k108 : fixed f339 128 108=655043935285688 :=
  step p339k104 (by decide +kernel : part f339 128 104 4=101042989271992)

theorem n339 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(9/20)⟩,⟨299,324⟩,⟨(1/2),(3/4)⟩⟩,32,0⟩ : Slab).box) 0) 128 108=655043935285688 := f339_eq ▸ p339k108

private def f343 : Frame := ⟨(Rat.mk' (41) 100), (Rat.mk' (57847829) 1280000), (Rat.mk' (65559) 1250), (Rat.mk' (7) 20), (Rat.mk' (2) 5), (Rat.mk' (3) 4), (Rat.mk' (1) 1)⟩

private theorem f343_eq : frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0=f343 := by decide +kernel

private theorem p343k8 : fixed f343 128 8=396201265470 :=
  step (rfl : fixed f343 128 0=0) (by decide +kernel : part f343 128 0 8=396201265470)

private theorem p343k16 : fixed f343 128 16=5678169437411 :=
  step p343k8 (by decide +kernel : part f343 128 8 8=5281968171941)

private theorem p343k24 : fixed f343 128 24=24068971009296 :=
  step p343k16 (by decide +kernel : part f343 128 16 8=18390801571885)

private theorem p343k32 : fixed f343 128 32=60384600786061 :=
  step p343k24 (by decide +kernel : part f343 128 24 8=36315629776765)

private theorem p343k40 : fixed f343 128 40=112868904321507 :=
  step p343k32 (by decide +kernel : part f343 128 32 8=52484303535446)

private theorem p343k48 : fixed f343 128 48=176012549509547 :=
  step p343k40 (by decide +kernel : part f343 128 40 8=63143645188040)

private theorem p343k56 : fixed f343 128 56=245204493691246 :=
  step p343k48 (by decide +kernel : part f343 128 48 8=69191944181699)

private theorem p343k64 : fixed f343 128 64=319864248580084 :=
  step p343k56 (by decide +kernel : part f343 128 56 8=74659754888838)

private theorem p343k72 : fixed f343 128 72=405512877967319 :=
  step p343k64 (by decide +kernel : part f343 128 64 8=85648629387235)

private theorem p343k80 : fixed f343 128 80=515927646505934 :=
  step p343k72 (by decide +kernel : part f343 128 72 8=110414768538615)

private theorem p343k88 : fixed f343 128 88=591450642906928 :=
  step p343k80 (by decide +kernel : part f343 128 80 8=75522996400994)

private theorem p343k96 : fixed f343 128 96=661949822411613 :=
  step p343k88 (by decide +kernel : part f343 128 88 8=70499179504685)

private theorem p343k104 : fixed f343 128 104=778446072215100 :=
  step p343k96 (by decide +kernel : part f343 128 96 8=116496249803487)

private theorem p343k108 : fixed f343 128 108=879489061487092 :=
  step p343k104 (by decide +kernel : part f343 128 104 4=101042989271992)

theorem n343 : fixed (frame ((⟨⟨⟨(79/200),(41/100)⟩,⟨(31/32),1⟩,⟨(7/20),(2/5)⟩,⟨299,312⟩,⟨(3/4),1⟩⟩,32,64⟩ : Slab).box) 0) 128 108=879489061487092 := f343_eq ▸ p343k108

end Borcea.HighDrift.Light.Ninety299
