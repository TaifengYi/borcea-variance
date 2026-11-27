import Borcea.EndpointGaussianCubicCell

namespace Borcea.GaussianCubic.Bernstein
open Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 80000

/-- Nonnegative Bernstein coefficients on the unit intervals up to four, followed by the power basis at four, certify the cubic Gaussian comparison on the full ray. -/
private theorem ray280 (t : ℝ) (ht : 0≤t) :
    let H := ((1/2)+(11/25)*t)*((803/200)+(981/500)*t+(-77/250)*t^2+(549/1000)*t^3)-((981/500)+2*(-77/250)*t+3*(549/1000)*t^2)
    0≤H ∧ t^2*(9-6*(11/25)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤2275*(4-4*t)^4+177280*(4*t-0)*(4-4*t)^3+471304*(4*t-0)^2*(4-4*t)^2+426817*(4*t-0)^3*(4-4*t)+142596*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤5175625*(4-4*t)^8+806624000*(4*t-0)*(4-4*t)^7+11072631600*(4*t-0)^2*(4-4*t)^6+34047563590*(4*t-0)^3*(4-4*t)^5+43208507736*(4*t-0)^4*(4-4*t)^4+29279956496*(4*t-0)^5*(4-4*t)^3+16184881857*(4*t-0)^6*(4-4*t)^2+8124793864*(4*t-0)^7*(4-4*t)+1933619216*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤142596*(8-4*t)^4+713951*(4*t-4)*(8-4*t)^3+1332706*(4*t-4)^2*(8-4*t)^2+1149204*(4*t-4)^3*(8-4*t)+399931*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤1933619216*(8-4*t)^8+22813113592*(4*t-4)*(8-4*t)^7+119003119953*(4*t-4)^2*(8-4*t)^6+348717349980*(4*t-4)^3*(8-4*t)^5+612213094196*(4*t-4)^4*(8-4*t)^4+645164406810*(4*t-4)^5*(8-4*t)^3+390950720188*(4*t-4)^6*(8-4*t)^2+122804609848*(4*t-4)^7*(8-4*t)+15544804761*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤399931*(12-4*t)^4+2050244*(4*t-8)*(12-4*t)^3+4035826*(4*t-8)^2*(12-4*t)^2+3624217*(4*t-8)^3*(12-4*t)+1250782*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤15544804761*(12-4*t)^8+125912266328*(4*t-8)*(12-4*t)^7+412704315548*(4*t-8)^2*(12-4*t)^6+694729541142*(4*t-8)^3*(12-4*t)^5+642502812256*(4*t-8)^4*(12-4*t)^4+380234978100*(4*t-8)^5*(12-4*t)^3+266425894953*(4*t-8)^6*(12-4*t)^2+210210775388*(4*t-8)^7*(12-4*t)+74055611524*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤1250782*(16-4*t)^4+6382039*(4*t-12)*(16-4*t)^3+12309292*(4*t-12)^2*(16-4*t)^2+10627480*(4*t-12)^3*(16-4*t)+3461523*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤74055611524*(16-4*t)^8+974679008996*(4*t-12)*(16-4*t)^7+5617703530209*(4*t-12)^2*(16-4*t)^6+18336084591496*(4*t-12)^3*(16-4*t)^5+36908974526676*(4*t-12)^4*(16-4*t)^4+46853658659114*(4*t-12)^5*(16-4*t)^3+36633825893832*(4*t-12)^6*(16-4*t)^2+16141732904080*(4*t-12)^7*(16-4*t)+3071741479529*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤3461523+3218612*(t-4)+1195990*(t-4)^2+200197*(t-4)^3+12078*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤3071741479529+8432198932152*(t-4)+9650456992084*(t-4)^2+5990428571822*(t-4)^3+2209321562816*(t-4)^4+496616011532*(t-4)^5+66469173249*(t-4)^6+4835958732*(t-4)^7+145878084*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass280 (L c : ℂ) (gr : (1/2)≤L.re) (cr : (11/25)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(1/2)) (u:=(7/25)) (v:=(6237/10000)) (d:=(417/5000)) (T:=(3747/625))
      (K:=(803/200)) (B:=(981/500)) (U:=(-77/250)) (E:=(549/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray280 t ht
  norm_num at H ⊢
  exact H

private theorem ray320 (t : ℝ) (ht : 0≤t) :
    let H := ((1/2)+(9/25)*t)*((2559/500)+(1257/500)*t+(-23/200)*t^2+(583/1000)*t^3)-((1257/500)+2*(-23/200)*t+3*(583/1000)*t^2)
    0≤H ∧ t^2*(9-6*(9/25)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤2250*(4-4*t)^4+175474*(4*t-0)*(4-4*t)^3+467849*(4*t-0)^2*(4-4*t)^2+430781*(4*t-0)^3*(4-4*t)+146650*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤5062500*(4-4*t)^8+789633000*(4*t-0)*(4-4*t)^7+10396445176*(4*t-0)^2*(4-4*t)^6+31129185352*(4*t-0)^3*(4-4*t)^5+38624342189*(4*t-0)^4*(4-4*t)^4+26147444338*(4*t-0)^5*(4-4*t)^3+15192381661*(4*t-0)^6*(4-4*t)^2+7948067300*(4*t-0)^7*(4-4*t)+1906222500*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤146650*(8-4*t)^4+742419*(4*t-4)*(8-4*t)^3+1402763*(4*t-4)^2*(8-4*t)^2+1219350*(4*t-4)^3*(8-4*t)+422850*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤1906222500*(8-4*t)^8+22551492700*(4*t-4)*(8-4*t)^7+117416359461*(4*t-4)^2*(8-4*t)^6+342511162394*(4*t-4)^3*(8-4*t)^5+598203154469*(4*t-4)^4*(8-4*t)^4+627781876400*(4*t-4)^5*(8-4*t)^3+379831091600*(4*t-4)^6*(8-4*t)^2+119604295000*(4*t-4)^7*(8-4*t)+15202122500*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤422850*(12-4*t)^4+2163450*(4*t-8)*(12-4*t)^3+4235063*(4*t-8)^2*(12-4*t)^2+3767633*(4*t-8)^3*(12-4*t)+1283664*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤15202122500*(12-4*t)^8+123629665000*(4*t-8)*(12-4*t)^7+408008681600*(4*t-8)^2*(12-4*t)^6+693981322800*(4*t-8)^3*(12-4*t)^5+647424486469*(4*t-8)^4*(12-4*t)^4+368611993358*(4*t-8)^5*(12-4*t)^3+224254244353*(4*t-8)^6*(12-4*t)^2+168749694624*(4*t-8)^7*(12-4*t)+60193264896*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤1283664*(16-4*t)^4+6501679*(4*t-12)*(16-4*t)^3+12437201*(4*t-12)^2*(16-4*t)^2+10642454*(4*t-12)^3*(16-4*t)+3433762*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤60193264896*(16-4*t)^8+794342543712*(4*t-12)*(16-4*t)^7+4603404187969*(4*t-12)^2*(16-4*t)^6+15114047263870*(4*t-12)^3*(16-4*t)^5+30583101402869*(4*t-12)^4*(16-4*t)^4+38988115635304*(4*t-12)^5*(16-4*t)^3+30580903502440*(4*t-12)^6*(16-4*t)^2+13504108263896*(4*t-12)^7*(16-4*t)+2573121472644*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤3433762+3092594*(t-4)+1112411*(t-4)^2+180409*(t-4)^3+10494*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤2573121472644+7080863517256*(t-4)+8099546889200*(t-4)^2+5005834305584*(t-4)^3+1830789611669*(t-4)^4+406285275070*(t-4)^5+53394689349*(t-4)^6+3786424092*(t-4)^7+110124036*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass320 (L c : ℂ) (gr : (1/2)≤L.re) (cr : (9/25)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(1/2)) (u:=(8/25)) (v:=(343/500)) (d:=(247/2500)) (T:=(50607/10000))
      (K:=(2559/500)) (B:=(1257/500)) (U:=(-23/200)) (E:=(583/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray320 t ht
  norm_num at H ⊢
  exact H

private theorem ray340 (t : ℝ) (ht : 0≤t) :
    let H := ((139/250)+(8/25)*t)*((5199/1000)+(71/25)*t+(-41/1000)*t^2+(599/1000)*t^3)-((71/25)+2*(-41/1000)*t+3*(599/1000)*t^2)
    0≤H ∧ t^2*(9-6*(8/25)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤12661*(4-4*t)^4+881824*(4*t-0)*(4-4*t)^3+2341757*(4*t-0)^2*(4-4*t)^2+2168667*(4*t-0)^3*(4-4*t)+743993*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤160300921*(4-4*t)^8+22329547328*(4*t-0)*(4-4*t)^7+274411537730*(4*t-0)^2*(4-4*t)^6+809950035310*(4*t-0)^3*(4-4*t)^5+1009930455011*(4*t-0)^4*(4-4*t)^4+699124022302*(4*t-0)^5*(4-4*t)^3+407618188291*(4*t-0)^6*(4-4*t)^2+206946134662*(4*t-0)^7*(4-4*t)+48525584049*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤743993*(8-4*t)^4+3783277*(4*t-4)*(8-4*t)^3+7185587*(4*t-4)^2*(8-4*t)^2+6268976*(4*t-4)^3*(8-4*t)+2170593*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤48525584049*(8-4*t)^8+569463210122*(4*t-4)*(8-4*t)^7+2945237716511*(4*t-4)^2*(8-4*t)^6+8548280579534*(4*t-4)^3*(8-4*t)^5+14879517958971*(4*t-4)^4*(8-4*t)^4+15591454044346*(4*t-4)^5*(8-4*t)^3+9441529774758*(4*t-4)^6*(8-4*t)^2+2984790845536*(4*t-4)^7*(8-4*t)+381473971649*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤2170593*(12-4*t)^4+11095768*(4*t-8)*(12-4*t)^3+21665963*(4*t-8)^2*(12-4*t)^2+19190335*(4*t-8)^3*(12-4*t)+6497467*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤381473971649*(12-4*t)^8+3118792700848*(4*t-8)*(12-4*t)^7+10379542761942*(4*t-8)^2*(12-4*t)^6+17884811526478*(4*t-8)^3*(12-4*t)^5+16966175497791*(4*t-8)^4*(12-4*t)^4+9592948974522*(4*t-8)^5*(12-4*t)^3+5236716643667*(4*t-8)^6*(12-4*t)^2+3677136762890*(4*t-8)^7*(12-4*t)+1312077416089*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤6497467*(16-4*t)^4+32789401*(4*t-12)*(16-4*t)^3+62463161*(4*t-12)^2*(16-4*t)^2+53203008*(4*t-12)^3*(16-4*t)+17079701*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤1312077416089*(16-4*t)^8+17316101894534*(4*t-12)*(16-4*t)^7+100709472565175*(4*t-12)^2*(16-4*t)^6+332178845074594*(4*t-12)^3*(16-4*t)^5+675168096783071*(4*t-12)^4*(16-4*t)^4+864047438874778*(4*t-12)^5*(16-4*t)^3+679841787037786*(4*t-12)^6*(16-4*t)^2+300922937881216*(4*t-12)^7*(16-4*t)+57436186249401*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤17079701+15115796*(t-4)+5332343*(t-4)^2+846701*(t-4)^3+47920*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤57436186249401+158566552113992*(t-4)+181594436852502*(t-4)^2+112048017812858*(t-4)^3+40787919591481*(t-4)^4+8978498189526*(t-4)^5+1165454336521*(t-4)^6+81147823840*(t-4)^7+2296326400*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass340 (L c : ℂ) (gr : (139/250)≤L.re) (cr : (8/25)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(139/250)) (u:=(17/50)) (v:=(3589/5000)) (d:=(301/2500)) (T:=(46179/10000))
      (K:=(5199/1000)) (B:=(71/25)) (U:=(-41/1000)) (E:=(599/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray340 t ht
  norm_num at H ⊢
  exact H

private theorem ray350 (t : ℝ) (ht : 0≤t) :
    let H := ((599/1000)+(3/10)*t)*((1269/250)+(1493/500)*t+(-3/1000)*t^2+(601/1000)*t^3)-((1493/500)+2*(-3/1000)*t+3*(601/1000)*t^2)
    0≤H ∧ t^2*(9-6*(3/10)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤54524*(4-4*t)^4+3535510*(4*t-0)*(4-4*t)^3+9370389*(4*t-0)^2*(4-4*t)^2+8711443*(4*t-0)^3*(4-4*t)+3002340*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤2972866576*(4-4*t)^8+385540294480*(4*t-0)*(4-4*t)^7+4521653139772*(4*t-0)^2*(4-4*t)^6+13208173463044*(4*t-0)^3*(4-4*t)^5+16530376865501*(4*t-0)^4*(4-4*t)^4+11688825509454*(4*t-0)^5*(4-4*t)^3+6955426562769*(4*t-0)^6*(4-4*t)^2+3509427553240*(4*t-0)^7*(4-4*t)+814045475600*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3002340*(8-4*t)^4+15307277*(4*t-4)*(8-4*t)^3+29157891*(4*t-4)^2*(8-4*t)^2+25483610*(4*t-4)^3*(8-4*t)+8810956*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤814045475600*(8-4*t)^8+9515300056360*(4*t-4)*(8-4*t)^7+48996534084609*(4*t-4)^2*(8-4*t)^6+141676751840414*(4*t-4)^3*(8-4*t)^5+246058933301901*(4*t-4)^4*(8-4*t)^4+257840133586644*(4*t-4)^5*(8-4*t)^3+156632167939692*(4*t-4)^6*(8-4*t)^2+49869932862320*(4*t-4)^7*(8-4*t)+6432945633936*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤8810956*(12-4*t)^4+45004038*(4*t-8)*(12-4*t)^3+87719175*(4*t-8)^2*(12-4*t)^2+77471559*(4*t-8)^3*(12-4*t)+26125766*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6432945633936*(12-4*t)^8+53057197280656*(4*t-8)*(12-4*t)^7+178943018868044*(4*t-8)^2*(12-4*t)^6+314631165258108*(4*t-8)^3*(12-4*t)^5+306905582375701*(4*t-8)^4*(12-4*t)^4+175012414573866*(4*t-8)^5*(12-4*t)^3+84103733416581*(4*t-8)^6*(12-4*t)^2+52007644178388*(4*t-8)^7*(12-4*t)+18355649086756*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26125766*(16-4*t)^4+131534569*(4*t-12)*(16-4*t)^3+249908205*(4*t-12)^2*(16-4*t)^2+212238466*(4*t-12)^3*(16-4*t)+67919364*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤18355649086756*(16-4*t)^8+241682741209708*(4*t-12)*(16-4*t)^7+1411829412635821*(4*t-12)^2*(16-4*t)^6+4688921066307202*(4*t-12)^3*(16-4*t)^5+9599192048849981*(4*t-12)^4*(16-4*t)^4+12365756681015292*(4*t-12)^5*(16-4*t)^3+9784979133996396*(4*t-12)^6*(16-4*t)^2+4351803254111248*(4*t-12)^7*(16-4*t)+833840006164496*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤67919364+59438990*(t-4)+20708991*(t-4)^2+3243899*(t-4)^3+180300*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤833840006164496+2318916795204720*(t-4)+2669876527823548*(t-4)^2+1651290131838652*(t-4)^3+600782191340501*(t-4)^4+131789450185818*(t-4)^5+16990542876801*(t-4)^6+1169749979400*(t-4)^7+32508090000*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass350 (L c : ℂ) (gr : (599/1000)≤L.re) (cr : (3/10)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(599/1000)) (u:=(7/20)) (v:=(3669/5000)) (d:=(131/1000)) (T:=(1829/400))
      (K:=(1269/250)) (B:=(1493/500)) (U:=(-3/1000)) (E:=(601/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray350 t ht
  norm_num at H ⊢
  exact H

end Borcea.GaussianCubic.Bernstein
