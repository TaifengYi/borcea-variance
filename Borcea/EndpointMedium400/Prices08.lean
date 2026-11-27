import Borcea.EndpointHighDriftLightCache

namespace Borcea.HighDrift.Light.Medium400

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f2869 : Frame := ⟨(Rat.mk' (190313) 100000), (Rat.mk' (343915392249) 1600000000), (Rat.mk' (108657113907) 320000000), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2869_eq : frame ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (4101/10000)=f2869 := by decide +kernel

private theorem p2869k8 : fixed f2869 32 8=143372808123 :=
  step (rfl : fixed f2869 32 0=0) (by decide +kernel : part f2869 32 0 8=143372808123)

private theorem p2869k16 : fixed f2869 32 16=315394186327 :=
  step p2869k8 (by decide +kernel : part f2869 32 8 8=172021378204)

private theorem p2869k19 : fixed f2869 32 19=403552724512 :=
  step p2869k16 (by decide +kernel : part f2869 32 16 3=88158538185)

theorem n2869 : fixed (frame ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (4101/10000)) 32 19=403552724512 := f2869_eq ▸ p2869k19

private def f2874 : Frame := ⟨(Rat.mk' (46133) 25000), (Rat.mk' (3763454409) 16000000), (Rat.mk' (6384761067) 20000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2874_eq : frame ⟨⟨(143/80),(46133/25000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (429/1000)=f2874 := by decide +kernel

private theorem p2874k8 : fixed f2874 64 8=302902746275 :=
  step (rfl : fixed f2874 64 0=0) (by decide +kernel : part f2874 64 0 8=302902746275)

private theorem p2874k16 : fixed f2874 64 16=2160470293651 :=
  step p2874k8 (by decide +kernel : part f2874 64 8 8=1857567547376)

private theorem p2874k24 : fixed f2874 64 24=4778792232148 :=
  step p2874k16 (by decide +kernel : part f2874 64 16 8=2618321938497)

private theorem p2874k32 : fixed f2874 64 32=8663360536445 :=
  step p2874k24 (by decide +kernel : part f2874 64 24 8=3884568304297)

private theorem p2874k36 : fixed f2874 64 36=9141455270795 :=
  step p2874k32 (by decide +kernel : part f2874 64 32 4=478094734350)

theorem n2874 : fixed (frame ⟨⟨(143/80),(46133/25000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (429/1000)) 64 36=9141455270795 := f2874_eq ▸ p2874k36

private def f2875 : Frame := ⟨(Rat.mk' (190313) 100000), (Rat.mk' (9269755791944041) 39062500000000), (Rat.mk' (108657113907) 320000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2875_eq : frame ⟨⟨(46133/25000),(190313/100000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2087/5000)=f2875 := by decide +kernel

private theorem p2875k8 : fixed f2875 64 8=302255959380 :=
  step (rfl : fixed f2875 64 0=0) (by decide +kernel : part f2875 64 0 8=302255959380)

private theorem p2875k16 : fixed f2875 64 16=2144758553074 :=
  step p2875k8 (by decide +kernel : part f2875 64 8 8=1842502593694)

private theorem p2875k24 : fixed f2875 64 24=4725471519275 :=
  step p2875k16 (by decide +kernel : part f2875 64 16 8=2580712966201)

private theorem p2875k32 : fixed f2875 64 32=8666432262898 :=
  step p2875k24 (by decide +kernel : part f2875 64 24 8=3940960743623)

private theorem p2875k37 : fixed f2875 64 37=9205262159971 :=
  step p2875k32 (by decide +kernel : part f2875 64 32 5=538829897073)

theorem n2875 : fixed (frame ⟨⟨(46133/25000),(190313/100000)⟩,⟨(4297/25000),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (2087/5000)) 64 37=9205262159971 := f2875_eq ▸ p2875k37

private def f2876 : Frame := ⟨(Rat.mk' (190313) 100000), (Rat.mk' (343915392249) 1600000000), (Rat.mk' (108657113907) 320000000), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2876_eq : frame ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4101/10000)=f2876 := by decide +kernel

private theorem p2876k8 : fixed f2876 64 8=298865539957 :=
  step (rfl : fixed f2876 64 0=0) (by decide +kernel : part f2876 64 0 8=298865539957)

private theorem p2876k16 : fixed f2876 64 16=2030505723868 :=
  step p2876k8 (by decide +kernel : part f2876 64 8 8=1731640183911)

private theorem p2876k24 : fixed f2876 64 24=4081646169608 :=
  step p2876k16 (by decide +kernel : part f2876 64 16 8=2051140445740)

private theorem p2876k32 : fixed f2876 64 32=7289078570974 :=
  step p2876k24 (by decide +kernel : part f2876 64 24 8=3207432401366)

private theorem p2876k37 : fixed f2876 64 37=8203174479511 :=
  step p2876k32 (by decide +kernel : part f2876 64 32 5=914095908537)

theorem n2876 : fixed (frame ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (4101/10000)) 64 37=8203174479511 := f2876_eq ▸ p2876k37

private def f2877 : Frame := ⟨(Rat.mk' (190313) 100000), (Rat.mk' (322132299489) 1600000000), (Rat.mk' (108657113907) 320000000), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2877_eq : frame ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3969/10000)=f2877 := by decide +kernel

private theorem p2877k8 : fixed f2877 32 8=133569795995 :=
  step (rfl : fixed f2877 32 0=0) (by decide +kernel : part f2877 32 0 8=133569795995)

private theorem p2877k16 : fixed f2877 32 16=417115037301 :=
  step p2877k8 (by decide +kernel : part f2877 32 8 8=283545241306)

private theorem p2877k19 : fixed f2877 32 19=537684581046 :=
  step p2877k16 (by decide +kernel : part f2877 32 16 3=120569543745)

theorem n2877 : fixed (frame ⟨⟨(143/80),(190313/100000)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (3969/10000)) 32 19=537684581046 := f2877_eq ▸ p2877k19

private def f2880 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (5480701044507049) 25000000000000), (Rat.mk' (1564935) 4096), (Rat.mk' (1) 6), (Rat.mk' (17) 80), (Rat.mk' (0) 1), (Rat.mk' (1) 2)⟩

private theorem f2880_eq : frame ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (389/1000)=f2880 := by decide +kernel

private theorem p2880k8 : fixed f2880 32 8=141302812847 :=
  step (rfl : fixed f2880 32 0=0) (by decide +kernel : part f2880 32 0 8=141302812847)

private theorem p2880k16 : fixed f2880 32 16=323571584613 :=
  step p2880k8 (by decide +kernel : part f2880 32 8 8=182268771766)

private theorem p2880k20 : fixed f2880 32 20=427222179257 :=
  step p2880k16 (by decide +kernel : part f2880 32 16 4=103650594644)

theorem n2880 : fixed (frame ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (389/1000)) 32 20=427222179257 := f2880_eq ▸ p2880k20

private def f2885 : Frame := ⟨(Rat.mk' (98047) 50000), (Rat.mk' (584176863402001) 2441406250000), (Rat.mk' (28839642627) 80000000), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2885_eq : frame ⟨⟨(190313/100000),(98047/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (254/625)=f2885 := by decide +kernel

private theorem p2885k8 : fixed f2885 128 8=377965164579 :=
  step (rfl : fixed f2885 128 0=0) (by decide +kernel : part f2885 128 0 8=377965164579)

private theorem p2885k16 : fixed f2885 128 16=4669608519880 :=
  step p2885k8 (by decide +kernel : part f2885 128 8 8=4291643355301)

private theorem p2885k24 : fixed f2885 128 24=16024558967434 :=
  step p2885k16 (by decide +kernel : part f2885 128 16 8=11354950447554)

private theorem p2885k32 : fixed f2885 128 32=32127909316667 :=
  step p2885k24 (by decide +kernel : part f2885 128 24 8=16103350349233)

private theorem p2885k40 : fixed f2885 128 40=49654049253820 :=
  step p2885k32 (by decide +kernel : part f2885 128 32 8=17526139937153)

private theorem p2885k48 : fixed f2885 128 48=68954754354581 :=
  step p2885k40 (by decide +kernel : part f2885 128 40 8=19300705100761)

private theorem p2885k56 : fixed f2885 128 56=97661227553345 :=
  step p2885k48 (by decide +kernel : part f2885 128 48 8=28706473198764)

private theorem p2885k64 : fixed f2885 128 64=124021866206857 :=
  step p2885k56 (by decide +kernel : part f2885 128 56 8=26360638653512)

private theorem p2885k72 : fixed f2885 128 72=130836030412532 :=
  step p2885k64 (by decide +kernel : part f2885 128 64 8=6814164205675)

private theorem p2885k77 : fixed f2885 128 77=131745552699346 :=
  step p2885k72 (by decide +kernel : part f2885 128 72 5=909522286814)

theorem n2885 : fixed (frame ⟨⟨(190313/100000),(98047/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (254/625)) 128 77=131745552699346 := f2885_eq ▸ p2885k77

private def f2886 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (150674452896533329) 625000000000000), (Rat.mk' (1564935) 4096), (Rat.mk' (1) 6), (Rat.mk' (9479) 50000), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2886_eq : frame ⟨⟨(98047/50000),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (3959/10000)=f2886 := by decide +kernel

private theorem p2886k8 : fixed f2886 128 8=377785207497 :=
  step (rfl : fixed f2886 128 0=0) (by decide +kernel : part f2886 128 0 8=377785207497)

private theorem p2886k16 : fixed f2886 128 16=4660211120615 :=
  step p2886k8 (by decide +kernel : part f2886 128 8 8=4282425913118)

private theorem p2886k24 : fixed f2886 128 24=15957856195533 :=
  step p2886k16 (by decide +kernel : part f2886 128 16 8=11297645074918)

private theorem p2886k32 : fixed f2886 128 32=31922950509245 :=
  step p2886k24 (by decide +kernel : part f2886 128 24 8=15965094313712)

private theorem p2886k40 : fixed f2886 128 40=49244829549412 :=
  step p2886k32 (by decide +kernel : part f2886 128 32 8=17321879040167)

private theorem p2886k48 : fixed f2886 128 48=68303349451593 :=
  step p2886k40 (by decide +kernel : part f2886 128 40 8=19058519902181)

private theorem p2886k56 : fixed f2886 128 56=96761501657998 :=
  step p2886k48 (by decide +kernel : part f2886 128 48 8=28458152206405)

private theorem p2886k64 : fixed f2886 128 64=123858001189023 :=
  step p2886k56 (by decide +kernel : part f2886 128 56 8=27096499531025)

private theorem p2886k72 : fixed f2886 128 72=131041258976138 :=
  step p2886k64 (by decide +kernel : part f2886 128 64 8=7183257787115)

private theorem p2886k78 : fixed f2886 128 78=132087985324627 :=
  step p2886k72 (by decide +kernel : part f2886 128 72 6=1046726348489)

theorem n2886 : fixed (frame ⟨⟨(98047/50000),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(9479/50000)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (3959/10000)) 128 78=132087985324627 := f2886_eq ▸ p2886k78

private def f2887 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (5480701044507049) 25000000000000), (Rat.mk' (1564935) 4096), (Rat.mk' (9479) 50000), (Rat.mk' (17) 80), (Rat.mk' (1) 2), (Rat.mk' (1) 1)⟩

private theorem f2887_eq : frame ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (389/1000)=f2887 := by decide +kernel

private theorem p2887k8 : fixed f2887 64 8=297312356842 :=
  step (rfl : fixed f2887 64 0=0) (by decide +kernel : part f2887 64 0 8=297312356842)

private theorem p2887k16 : fixed f2887 64 16=1994422684519 :=
  step p2887k8 (by decide +kernel : part f2887 64 8 8=1697110327677)

private theorem p2887k24 : fixed f2887 64 24=3967383631976 :=
  step p2887k16 (by decide +kernel : part f2887 64 16 8=1972960947457)

private theorem p2887k32 : fixed f2887 64 32=7152174184262 :=
  step p2887k24 (by decide +kernel : part f2887 64 24 8=3184790552286)

private theorem p2887k39 : fixed f2887 64 39=8231632419654 :=
  step p2887k32 (by decide +kernel : part f2887 64 32 7=1079458235392)

theorem n2887 : fixed (frame ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (389/1000)) 64 39=8231632419654 := f2887_eq ▸ p2887k39

private def f2888 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (128421444517265641) 625000000000000), (Rat.mk' (1564935) 4096), (Rat.mk' (17) 80), (Rat.mk' (25833) 100000), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2888_eq : frame ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1883/5000)=f2888 := by decide +kernel

private theorem p2888k8 : fixed f2888 64 8=291914382401 :=
  step (rfl : fixed f2888 64 0=0) (by decide +kernel : part f2888 64 0 8=291914382401)

private theorem p2888k16 : fixed f2888 64 16=1849021340633 :=
  step p2888k8 (by decide +kernel : part f2888 64 8 8=1557106958232)

private theorem p2888k24 : fixed f2888 64 24=3364118049917 :=
  step p2888k16 (by decide +kernel : part f2888 64 16 8=1515096709284)

private theorem p2888k32 : fixed f2888 64 32=5199425210232 :=
  step p2888k24 (by decide +kernel : part f2888 64 24 8=1835307160315)

private theorem p2888k39 : fixed f2888 64 39=6705132200114 :=
  step p2888k32 (by decide +kernel : part f2888 64 32 7=1505706989882)

theorem n2888 : fixed (frame ⟨⟨(190313/100000),(323/160)⟩,⟨(1/8),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1883/5000)) 64 39=6705132200114 := f2888_eq ▸ p2888k39

private def f2890 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (77533111054971) 640000000000), (Rat.mk' (2608225) 8192), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2890_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(5/32)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f2890 := by decide +kernel

private theorem p2890k8 : fixed f2890 64 8=322431693442 :=
  step (rfl : fixed f2890 64 0=0) (by decide +kernel : part f2890 64 0 8=322431693442)

private theorem p2890k16 : fixed f2890 64 16=2586981797881 :=
  step p2890k8 (by decide +kernel : part f2890 64 8 8=2264550104439)

private theorem p2890k24 : fixed f2890 64 24=5714944726495 :=
  step p2890k16 (by decide +kernel : part f2890 64 16 8=3127962928614)

private theorem p2890k32 : fixed f2890 64 32=9269277114877 :=
  step p2890k24 (by decide +kernel : part f2890 64 24 8=3554332388382)

private theorem p2890k33 : fixed f2890 64 33=9938666291632 :=
  step p2890k32 (by decide +kernel : part f2890 64 32 1=669389176755)

theorem n2890 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(1/8),(5/32)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 64 33=9938666291632 := f2890_eq ▸ p2890k33

private def f2891 : Frame := ⟨(Rat.mk' (323) 160), (Rat.mk' (6114251) 40960), (Rat.mk' (1564935) 4096), (Rat.mk' (25833) 100000), (Rat.mk' (7) 20), (Rat.mk' (0) 1), (Rat.mk' (1) 1)⟩

private theorem f2891_eq : frame ⟨⟨(143/80),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)=f2891 := by decide +kernel

private theorem p2891k8 : fixed f2891 128 8=378989880025 :=
  step (rfl : fixed f2891 128 0=0) (by decide +kernel : part f2891 128 0 8=378989880025)

private theorem p2891k16 : fixed f2891 128 16=4705554213872 :=
  step p2891k8 (by decide +kernel : part f2891 128 8 8=4326564333847)

private theorem p2891k24 : fixed f2891 128 24=16093062085068 :=
  step p2891k16 (by decide +kernel : part f2891 128 16 8=11387507871196)

private theorem p2891k32 : fixed f2891 128 32=31512628571474 :=
  step p2891k24 (by decide +kernel : part f2891 128 24 8=15419566486406)

private theorem p2891k40 : fixed f2891 128 40=46160411036066 :=
  step p2891k32 (by decide +kernel : part f2891 128 32 8=14647782464592)

private theorem p2891k48 : fixed f2891 128 48=58167387303191 :=
  step p2891k40 (by decide +kernel : part f2891 128 40 8=12006976267125)

private theorem p2891k56 : fixed f2891 128 56=68481708953921 :=
  step p2891k48 (by decide +kernel : part f2891 128 48 8=10314321650730)

private theorem p2891k64 : fixed f2891 128 64=79996716787782 :=
  step p2891k56 (by decide +kernel : part f2891 128 56 8=11515007833861)

private theorem p2891k72 : fixed f2891 128 72=101708320881180 :=
  step p2891k64 (by decide +kernel : part f2891 128 64 8=21711604093398)

private theorem p2891k78 : fixed f2891 128 78=122541363377593 :=
  step p2891k72 (by decide +kernel : part f2891 128 72 6=20833042496413)

theorem n2891 : fixed (frame ⟨⟨(143/80),(323/160)⟩,⟨(5/32),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨299,500⟩,⟨0,1⟩⟩ (3561/10000)) 128 78=122541363377593 := f2891_eq ▸ p2891k78

end Borcea.HighDrift.Light.Medium400
