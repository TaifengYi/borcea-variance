import Borcea.EndpointHighDriftLightRange

namespace Borcea.HighDrift.Light.Medium299

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def f3153 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (3699/10000)

private theorem p3153k8 : fixed f3153 32 8=139585384169 :=
  step (rfl : fixed f3153 32 0=0) (by decide +kernel : part f3153 32 0 8=139585384169)

private theorem p3153k16 : fixed f3153 32 16=341941060918 :=
  step p3153k8 (by decide +kernel : part f3153 32 8 8=202355676749)

private theorem p3153k18 : fixed f3153 32 18=433366569973 :=
  step p3153k16 (by decide +kernel : part f3153 32 16 2=91425509055)

theorem n3153 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (3699/10000)) 32 18=433366569973 := p3153k18

private def f3158 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (753/2000)

private theorem p3158k8 : fixed f3158 128 8=379271603516 :=
  step (rfl : fixed f3158 128 0=0) (by decide +kernel : part f3158 128 0 8=379271603516)

private theorem p3158k16 : fixed f3158 128 16=4735377659112 :=
  step p3158k8 (by decide +kernel : part f3158 128 8 8=4356106055596)

private theorem p3158k24 : fixed f3158 128 24=16501352236015 :=
  step p3158k16 (by decide +kernel : part f3158 128 16 8=11765974576903)

private theorem p3158k32 : fixed f3158 128 32=33666247771444 :=
  step p3158k24 (by decide +kernel : part f3158 128 24 8=17164895535429)

private theorem p3158k40 : fixed f3158 128 40=52965289739203 :=
  step p3158k32 (by decide +kernel : part f3158 128 32 8=19299041967759)

private theorem p3158k48 : fixed f3158 128 48=74911267871232 :=
  step p3158k40 (by decide +kernel : part f3158 128 40 8=21945978132029)

private theorem p3158k56 : fixed f3158 128 56=108410851044144 :=
  step p3158k48 (by decide +kernel : part f3158 128 48 8=33499583172912)

private theorem p3158k64 : fixed f3158 128 64=143610396802181 :=
  step p3158k56 (by decide +kernel : part f3158 128 56 8=35199545758037)

private theorem p3158k70 : fixed f3158 128 70=153066969988937 :=
  step p3158k64 (by decide +kernel : part f3158 128 64 6=9456573186756)

theorem n3158 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (753/2000)) 128 70=153066969988937 := p3158k70

private def f3159 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (753/2000)

private theorem p3159k8 : fixed f3159 64 8=294001612005 :=
  step (rfl : fixed f3159 64 0=0) (by decide +kernel : part f3159 64 0 8=294001612005)

private theorem p3159k16 : fixed f3159 64 16=1951250808645 :=
  step p3159k8 (by decide +kernel : part f3159 64 8 8=1657249196640)

private theorem p3159k24 : fixed f3159 64 24=4045948446471 :=
  step p3159k16 (by decide +kernel : part f3159 64 16 8=2094697637826)

private theorem p3159k32 : fixed f3159 64 32=7372894233747 :=
  step p3159k24 (by decide +kernel : part f3159 64 24 8=3326945787276)

private theorem p3159k35 : fixed f3159 64 35=7761216916158 :=
  step p3159k32 (by decide +kernel : part f3159 64 32 3=388322682411)

theorem n3159 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (753/2000)) 64 35=7761216916158 := p3159k35

private def f3160 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (3699/10000)

private theorem p3160k8 : fixed f3160 64 8=295978676133 :=
  step (rfl : fixed f3160 64 0=0) (by decide +kernel : part f3160 64 0 8=295978676133)

private theorem p3160k16 : fixed f3160 64 16=1963944553792 :=
  step p3160k8 (by decide +kernel : part f3160 64 8 8=1667965877659)

private theorem p3160k24 : fixed f3160 64 24=3873373156616 :=
  step p3160k16 (by decide +kernel : part f3160 64 16 8=1909428602824)

private theorem p3160k32 : fixed f3160 64 32=7071581071040 :=
  step p3160k24 (by decide +kernel : part f3160 64 24 8=3198207914424)

private theorem p3160k35 : fixed f3160 64 35=7930309165479 :=
  step p3160k32 (by decide +kernel : part f3160 64 32 3=858728094439)

theorem n3160 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (3699/10000)) 64 35=7930309165479 := p3160k35

private def f3161 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1791/5000)

private theorem p3161k8 : fixed f3161 32 8=129341875747 :=
  step (rfl : fixed f3161 32 0=0) (by decide +kernel : part f3161 32 0 8=129341875747)

private theorem p3161k16 : fixed f3161 32 16=394904534267 :=
  step p3161k8 (by decide +kernel : part f3161 32 8 8=265562658520)

private theorem p3161k18 : fixed f3161 32 18=517209069872 :=
  step p3161k16 (by decide +kernel : part f3161 32 16 2=122304535605)

theorem n3161 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (1791/5000)) 32 18=517209069872 := p3161k18

private def f3164 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (1763/5000)

private theorem p3164k8 : fixed f3164 32 8=137308425551 :=
  step (rfl : fixed f3164 32 0=0) (by decide +kernel : part f3164 32 0 8=137308425551)

private theorem p3164k16 : fixed f3164 32 16=372253326985 :=
  step p3164k8 (by decide +kernel : part f3164 32 8 8=234944901434)

private theorem p3164k19 : fixed f3164 32 19=482250117670 :=
  step p3164k16 (by decide +kernel : part f3164 32 16 3=109996790685)

theorem n3164 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (1763/5000)) 32 19=482250117670 := p3164k19

private def f3168 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (897/2500)

private theorem p3168k8 : fixed f3168 128 8=378924668292 :=
  step (rfl : fixed f3168 128 0=0) (by decide +kernel : part f3168 128 0 8=378924668292)

private theorem p3168k16 : fixed f3168 128 16=4716921662666 :=
  step p3168k8 (by decide +kernel : part f3168 128 8 8=4337996994374)

private theorem p3168k24 : fixed f3168 128 24=16368321552058 :=
  step p3168k16 (by decide +kernel : part f3168 128 16 8=11651399889392)

private theorem p3168k32 : fixed f3168 128 32=33250457996784 :=
  step p3168k24 (by decide +kernel : part f3168 128 24 8=16882136444726)

private theorem p3168k40 : fixed f3168 128 40=52122399168364 :=
  step p3168k32 (by decide +kernel : part f3168 128 32 8=18871941171580)

private theorem p3168k48 : fixed f3168 128 48=73557666940674 :=
  step p3168k40 (by decide +kernel : part f3168 128 40 8=21435267772310)

private theorem p3168k56 : fixed f3168 128 56=106575746435414 :=
  step p3168k48 (by decide +kernel : part f3168 128 48 8=33018079494740)

private theorem p3168k64 : fixed f3168 128 64=143520030904397 :=
  step p3168k56 (by decide +kernel : part f3168 128 56 8=36944284468983)

private theorem p3168k67 : fixed f3168 128 67=150006614891313 :=
  step p3168k64 (by decide +kernel : part f3168 128 64 3=6486583986916)

theorem n3168 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨400,450⟩,⟨(1/2),1⟩⟩ (897/2500)) 128 67=150006614891313 := p3168k67

private def f3169 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (897/2500)

private theorem p3169k8 : fixed f3169 64 8=292846770160 :=
  step (rfl : fixed f3169 64 0=0) (by decide +kernel : part f3169 64 0 8=292846770160)

private theorem p3169k16 : fixed f3169 64 16=1925658962852 :=
  step p3169k8 (by decide +kernel : part f3169 64 8 8=1632812192692)

private theorem p3169k24 : fixed f3169 64 24=3967123961890 :=
  step p3169k16 (by decide +kernel : part f3169 64 16 8=2041464999038)

private theorem p3169k32 : fixed f3169 64 32=7368291206914 :=
  step p3169k24 (by decide +kernel : part f3169 64 24 8=3401167245024)

private theorem p3169k34 : fixed f3169 64 34=7706464592989 :=
  step p3169k32 (by decide +kernel : part f3169 64 32 2=338173386075)

theorem n3169 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(1/6),(9479/50000)⟩,⟨450,500⟩,⟨(1/2),1⟩⟩ (897/2500)) 64 34=7706464592989 := p3169k34

private def f3170 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1763/5000)

private theorem p3170k8 : fixed f3170 64 8=294240406706 :=
  step (rfl : fixed f3170 64 0=0) (by decide +kernel : part f3170 64 0 8=294240406706)

private theorem p3170k16 : fixed f3170 64 16=1924799048281 :=
  step p3170k8 (by decide +kernel : part f3170 64 8 8=1630558641575)

private theorem p3170k24 : fixed f3170 64 24=3751989475690 :=
  step p3170k16 (by decide +kernel : part f3170 64 16 8=1827190427409)

private theorem p3170k32 : fixed f3170 64 32=6915950111633 :=
  step p3170k24 (by decide +kernel : part f3170 64 24 8=3163960635943)

private theorem p3170k34 : fixed f3170 64 34=7620730510698 :=
  step p3170k32 (by decide +kernel : part f3170 64 32 2=704780399065)

theorem n3170 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(14063/100000)⟩,⟨(9479/50000),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1763/5000)) 64 34=7620730510698 := p3170k34

private def f3171 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1763/5000)

private theorem p3171k8 : fixed f3171 128 8=375995465550 :=
  step (rfl : fixed f3171 128 0=0) (by decide +kernel : part f3171 128 0 8=375995465550)

private theorem p3171k16 : fixed f3171 128 16=4569018042742 :=
  step p3171k8 (by decide +kernel : part f3171 128 8 8=4193022577192)

private theorem p3171k24 : fixed f3171 128 24=15316834166836 :=
  step p3171k16 (by decide +kernel : part f3171 128 16 8=10747816124094)

private theorem p3171k32 : fixed f3171 128 32=29953483102181 :=
  step p3171k24 (by decide +kernel : part f3171 128 24 8=14636648935345)

private theorem p3171k40 : fixed f3171 128 40=45262064448538 :=
  step p3171k32 (by decide +kernel : part f3171 128 32 8=15308581346357)

private theorem p3171k48 : fixed f3171 128 48=61715712342741 :=
  step p3171k40 (by decide +kernel : part f3171 128 40 8=16453647894203)

private theorem p3171k56 : fixed f3171 128 56=86513490738553 :=
  step p3171k48 (by decide +kernel : part f3171 128 48 8=24797778395812)

private theorem p3171k64 : fixed f3171 128 64=113172139773100 :=
  step p3171k56 (by decide +kernel : part f3171 128 56 8=26658649034547)

private theorem p3171k72 : fixed f3171 128 72=120576083907832 :=
  step p3171k64 (by decide +kernel : part f3171 128 64 8=7403944134732)

private theorem p3171k75 : fixed f3171 128 75=121234662385027 :=
  step p3171k72 (by decide +kernel : part f3171 128 72 3=658578477195)

theorem n3171 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(14063/100000),(5/32)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1763/5000)) 128 75=121234662385027 := p3171k75

private def f3172 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (683/2000)

private theorem p3172k8 : fixed f3172 32 8=117693054595 :=
  step (rfl : fixed f3172 32 0=0) (by decide +kernel : part f3172 32 0 8=117693054595)

private theorem p3172k16 : fixed f3172 32 16=319106239217 :=
  step p3172k8 (by decide +kernel : part f3172 32 8 8=201413184622)

private theorem p3172k19 : fixed f3172 32 19=429103029902 :=
  step p3172k16 (by decide +kernel : part f3172 32 16 3=109996790685)

theorem n3172 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(1/8),(5/32)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (683/2000)) 32 19=429103029902 := p3172k19

private def f3175 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (1763/5000)

private theorem p3175k8 : fixed f3175 32 8=121161999173 :=
  step (rfl : fixed f3175 32 0=0) (by decide +kernel : part f3175 32 0 8=121161999173)

private theorem p3175k16 : fixed f3175 32 16=274818788079 :=
  step p3175k8 (by decide +kernel : part f3175 32 8 8=153656788906)

private theorem p3175k21 : fixed f3175 32 21=345513238578 :=
  step p3175k16 (by decide +kernel : part f3175 32 16 5=70694450499)

theorem n3175 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨0,(1/2)⟩⟩ (1763/5000)) 32 21=345513238578 := p3175k21

private def f3177 : Frame := frame ⟨⟨(323/160),(106719/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (3699/10000)

private theorem p3177k8 : fixed f3177 128 8=376076254687 :=
  step (rfl : fixed f3177 128 0=0) (by decide +kernel : part f3177 128 0 8=376076254687)

private theorem p3177k16 : fixed f3177 128 16=4573628501850 :=
  step p3177k8 (by decide +kernel : part f3177 128 8 8=4197552247163)

private theorem p3177k24 : fixed f3177 128 24=15347862144138 :=
  step p3177k16 (by decide +kernel : part f3177 128 16 8=10774233642288)

private theorem p3177k32 : fixed f3177 128 32=30038161285255 :=
  step p3177k24 (by decide +kernel : part f3177 128 24 8=14690299141117)

private theorem p3177k40 : fixed f3177 128 40=45399127738214 :=
  step p3177k32 (by decide +kernel : part f3177 128 32 8=15360966452959)

private theorem p3177k48 : fixed f3177 128 48=61846278530545 :=
  step p3177k40 (by decide +kernel : part f3177 128 40 8=16447150792331)

private theorem p3177k56 : fixed f3177 128 56=86361369039134 :=
  step p3177k48 (by decide +kernel : part f3177 128 48 8=24515090508589)

private theorem p3177k64 : fixed f3177 128 64=110918667044704 :=
  step p3177k56 (by decide +kernel : part f3177 128 56 8=24557298005570)

private theorem p3177k72 : fixed f3177 128 72=117282192596578 :=
  step p3177k64 (by decide +kernel : part f3177 128 64 8=6363525551874)

private theorem p3177k80 : fixed f3177 128 80=118243493311357 :=
  step p3177k72 (by decide +kernel : part f3177 128 72 8=961300714779)

private theorem p3177k82 : fixed f3177 128 82=118362553541551 :=
  step p3177k80 (by decide +kernel : part f3177 128 80 2=119060230194)

theorem n3177 : fixed (frame ⟨⟨(323/160),(106719/50000)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (3699/10000)) 128 82=118362553541551 := p3177k82

private def f3178 : Frame := frame ⟨⟨(106719/50000),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1763/5000)

private theorem p3178k8 : fixed f3178 64 8=284823082036 :=
  step (rfl : fixed f3178 64 0=0) (by decide +kernel : part f3178 64 0 8=284823082036)

private theorem p3178k16 : fixed f3178 64 16=1753448498792 :=
  step p3178k8 (by decide +kernel : part f3178 64 8 8=1468625416756)

private theorem p3178k24 : fixed f3178 64 24=3392290184620 :=
  step p3178k16 (by decide +kernel : part f3178 64 16 8=1638841685828)

private theorem p3178k32 : fixed f3178 64 32=5957293014420 :=
  step p3178k24 (by decide +kernel : part f3178 64 24 8=2565002829800)

private theorem p3178k40 : fixed f3178 64 40=6309117147496 :=
  step p3178k32 (by decide +kernel : part f3178 64 32 8=351824133076)

private theorem p3178k43 : fixed f3178 64 43=6324949278859 :=
  step p3178k40 (by decide +kernel : part f3178 64 40 3=15832131363)

theorem n3178 : fixed (frame ⟨⟨(106719/50000),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(1/6),(17/80)⟩,⟨400,500⟩,⟨(1/2),1⟩⟩ (1763/5000)) 64 43=6324949278859 := p3178k43

private def f3179 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (683/2000)

private theorem p3179k8 : fixed f3179 32 8=102317625903 :=
  step (rfl : fixed f3179 32 0=0) (by decide +kernel : part f3179 32 0 8=102317625903)

private theorem p3179k16 : fixed f3179 32 16=231386865386 :=
  step p3179k8 (by decide +kernel : part f3179 32 8 8=129069239483)

private theorem p3179k21 : fixed f3179 32 21=302081315885 :=
  step p3179k16 (by decide +kernel : part f3179 32 16 5=70694450499)

theorem n3179 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(5/32),(3/16)⟩,⟨(17/80),(25833/100000)⟩,⟨400,500⟩,⟨0,1⟩⟩ (683/2000)) 32 21=302081315885 := p3179k21

private def f3180 : Frame := frame ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)

private theorem p3180k8 : fixed f3180 32 8=103117871582 :=
  step (rfl : fixed f3180 32 0=0) (by decide +kernel : part f3180 32 0 8=103117871582)

private theorem p3180k16 : fixed f3180 32 16=190577589121 :=
  step p3180k8 (by decide +kernel : part f3180 32 8 8=87459717539)

private theorem p3180k21 : fixed f3180 32 21=293116471482 :=
  step p3180k16 (by decide +kernel : part f3180 32 16 5=102538882361)

theorem n3180 : fixed (frame ⟨⟨(323/160),(9/4)⟩,⟨(1/8),(3/16)⟩,⟨(25833/100000),(7/20)⟩,⟨400,500⟩,⟨0,1⟩⟩ (323/1000)) 32 21=293116471482 := p3180k21

end Borcea.HighDrift.Light.Medium299
