import Borcea.EndpointGaussianCubicCell

namespace Borcea.GaussianCubic.Bernstein
open Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 80000

/-- Nonnegative Bernstein coefficients on the unit intervals up to four, followed by the power basis at four, certify the cubic Gaussian comparison on the full ray. -/
private theorem ray360 (t : ℝ) (ht : 0≤t) :
    let H := ((641/1000)+(7/25)*t)*((621/125)+(781/250)*t+(23/1000)*t^2+(621/1000)*t^3)-((781/250)+2*(23/1000)*t+3*(621/1000)*t^2)
    0≤H ∧ t^2*(9-6*(7/25)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤60488*(4-4*t)^4+3589476*(4*t-0)*(4-4*t)^3+9431963*(4*t-0)^2*(4-4*t)^2+8741951*(4*t-0)^3*(4-4*t)+3012856*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤3658798144*(4-4*t)^8+434240448576*(4*t-0)*(4-4*t)^7+5025379110464*(4*t-0)^2*(4-4*t)^6+14769175906952*(4*t-0)^3*(4-4*t)^5+18764455916177*(4*t-0)^4*(4-4*t)^4+13256665366538*(4*t-0)^5*(4-4*t)^3+7335999919057*(4*t-0)^6*(4-4*t)^2+3396479044112*(4*t-0)^7*(4-4*t)+757301276736*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3012856*(8-4*t)^4+15360897*(4*t-4)*(8-4*t)^3+29288801*(4*t-4)^2*(8-4*t)^2+25646356*(4*t-4)^3*(8-4*t)+8879476*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤757301276736*(8-4*t)^8+8720341383664*(4*t-4)*(8-4*t)^7+44603036295921*(4*t-4)^2*(8-4*t)^6+128742065934466*(4*t-4)^3*(8-4*t)^5+223521094987177*(4*t-4)^4*(8-4*t)^4+233895467018256*(4*t-4)^5*(8-4*t)^3+141513987175288*(4*t-4)^6*(8-4*t)^2+44732405178912*(4*t-4)^7*(8-4*t)+5725094034576*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤8879476*(12-4*t)^4+45389452*(4*t-8)*(12-4*t)^3+88518089*(4*t-8)^2*(12-4*t)^2+78181267*(4*t-8)^3*(12-4*t)+26347034*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤5725094034576*(12-4*t)^8+46869099374304*(4*t-8)*(12-4*t)^7+156470846543032*(4*t-8)^2*(12-4*t)^6+271592471546640*(4*t-8)^3*(12-4*t)^5+262437523951657*(4*t-8)^4*(12-4*t)^4+155067571048262*(4*t-8)^5*(12-4*t)^3+87568710721341*(4*t-8)^6*(12-4*t)^2+58888999624156*(4*t-8)^7*(12-4*t)+20246200597156*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26347034*(16-4*t)^4+132595005*(4*t-12)*(16-4*t)^3+251759303*(4*t-12)^2*(16-4*t)^2+213612788*(4*t-12)^3*(16-4*t)+68275336*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤20246200597156*(16-4*t)^8+265050209930340*(4*t-12)*(16-4*t)^7+1530697182864629*(4*t-12)^2*(16-4*t)^6+5019378856704614*(4*t-12)^3*(16-4*t)^5+10152709230800537*(4*t-12)^4*(16-4*t)^4+12939550274126888*(4*t-12)^5*(16-4*t)^3+10144285204034560*(4*t-12)^6*(16-4*t)^2+4475529749193536*(4*t-12)^7*(16-4*t)+851601505912896*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤68275336+59488556*(t-4)+20572955*(t-4)^2+3186581*(t-4)^3+173880*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤851601505912896+2337282298109632*(t-4)+2660419125240896*(t-4)^2+1629720548138392*(t-4)^3+587800112813457*(t-4)^4+127802515268270*(t-4)^5+16308749300361*(t-4)^6+1108165408560*(t-4)^7+30234254400*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass360 (L c : ℂ) (gr : (641/1000)≤L.re) (cr : (7/25)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(641/1000)) (u:=(9/25)) (v:=(3/4)) (d:=(177/1250)) (T:=(11317/2500))
      (K:=(621/125)) (B:=(781/250)) (U:=(23/1000)) (E:=(621/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray360 t ht
  norm_num at H ⊢
  exact H

private theorem ray370 (t : ℝ) (ht : 0≤t) :
    let H := ((683/1000)+(13/50)*t)*((4861/1000)+(1629/500)*t+(81/1000)*t^2+(617/1000)*t^3)-((1629/500)+2*(81/1000)*t+3*(617/1000)*t^2)
    0≤H ∧ t^2*(9-6*(13/50)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤62063*(4-4*t)^4+3575326*(4*t-0)*(4-4*t)^3+9405003*(4*t-0)^2*(4-4*t)^2+8774751*(4*t-0)^3*(4-4*t)+3043431*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤3851815969*(4-4*t)^8+443790915076*(4*t-0)*(4-4*t)^7+4950361408654*(4*t-0)^2*(4-4*t)^6+14341078254582*(4*t-0)^3*(4-4*t)^5+18137041133967*(4*t-0)^4*(4-4*t)^4+13055634925518*(4*t-0)^5*(4-4*t)^3+7603210482587*(4*t-0)^6*(4-4*t)^2+3650698421362*(4*t-0)^7*(4-4*t)+822472251761*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3043431*(8-4*t)^4+15572697*(4*t-4)*(8-4*t)^3+29798841*(4*t-4)^2*(8-4*t)^2+26137466*(4*t-4)^3*(8-4*t)+9028311*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤822472251761*(8-4*t)^8+9508857606814*(4*t-4)*(8-4*t)^7+48610324780751*(4*t-4)^2*(8-4*t)^6+139991792260046*(4*t-4)^3*(8-4*t)^5+242746684824967*(4*t-4)^4*(8-4*t)^4+254522690203346*(4*t-4)^5*(8-4*t)^3+155113536876258*(4*t-4)^6*(8-4*t)^2+49714343599852*(4*t-4)^7*(8-4*t)+6470399512721*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤9028311*(12-4*t)^4+46089022*(4*t-8)*(12-4*t)^3+89653509*(4*t-8)^2*(12-4*t)^2+78879027*(4*t-8)^3*(12-4*t)+26446649*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6470399512721*(12-4*t)^8+53812048603684*(4*t-8)*(12-4*t)^7+183797471903082*(4*t-8)^2*(12-4*t)^6+329573871623190*(4*t-8)^3*(12-4*t)^5+331163241655947*(4*t-8)^4*(12-4*t)^4+194163489286042*(4*t-8)^5*(12-4*t)^3+86930668749411*(4*t-8)^6*(12-4*t)^2+46571881061046*(4*t-8)^7*(12-4*t)+15785243329201*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26446649*(16-4*t)^4+132694165*(4*t-12)*(16-4*t)^3+251098923*(4*t-12)^2*(16-4*t)^2+212269458*(4*t-12)^3*(16-4*t)+67578471*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤15785243329201*(16-4*t)^8+205992012206170*(4*t-12)*(16-4*t)^7+1202871586765279*(4*t-12)^2*(16-4*t)^6+4008755538061074*(4*t-12)^3*(16-4*t)^5+8244714305372427*(4*t-12)^4*(16-4*t)^4+10669002141830898*(4*t-12)^5*(16-4*t)^3+8475405371787230*(4*t-12)^6*(16-4*t)^2+3781210823277436*(4*t-12)^7*(16-4*t)+726209742697841*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤67578471+58044426*(t-4)+19761375*(t-4)^2+3009191*(t-4)^3+160420*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤726209742697841+2028467118305292*(t-4)+2340802404384726*(t-4)^2+1445748391145422*(t-4)^3+523087347164997*(t-4)^4+113554477233090*(t-4)^5+14395470029481*(t-4)^6+965468840440*(t-4)^7+25734576400*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass370 (L c : ℂ) (gr : (683/1000)≤L.re) (cr : (13/50)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(683/1000)) (u:=(37/100)) (v:=(479/625)) (d:=(1523/10000)) (T:=(8969/2000))
      (K:=(4861/1000)) (B:=(1629/500)) (U:=(81/1000)) (E:=(617/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray370 t ht
  norm_num at H ⊢
  exact H

private theorem ray375 (t : ℝ) (ht : 0≤t) :
    let H := ((703/1000)+(1/4)*t)*((241/50)+(133/40)*t+(27/250)*t^2+(31/50)*t^3)-((133/40)+2*(27/250)*t+3*(31/50)*t^2)
    0≤H ∧ t^2*(9-6*(1/4)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤63460*(4-4*t)^4+3580315*(4*t-0)*(4-4*t)^3+9407359*(4*t-0)^2*(4-4*t)^2+8790473*(4*t-0)^3*(4-4*t)+3054969*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤4027171600*(4-4*t)^8+454413579800*(4*t-0)*(4-4*t)^7+5012637503505*(4*t-0)^2*(4-4*t)^6+14478303909330*(4*t-0)^3*(4-4*t)^5+18331464698351*(4*t-0)^4*(4-4*t)^4+13265773252084*(4*t-0)^5*(4-4*t)^3+7750795797471*(4*t-0)^6*(4-4*t)^2+3709245020674*(4*t-0)^7*(4-4*t)+832835590961*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3054969*(8-4*t)^4+15649279*(4*t-4)*(8-4*t)^3+29983777*(4*t-4)^2*(8-4*t)^2+26322453*(4*t-4)^3*(8-4*t)+9087986*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤832835590961*(8-4*t)^8+9616124434702*(4*t-4)*(8-4*t)^7+49098951695667*(4*t-4)^2*(8-4*t)^6+141277539331480*(4*t-4)^3*(8-4*t)^5+244908736113371*(4*t-4)^4*(8-4*t)^4+256933978614150*(4*t-4)^5*(8-4*t)^3+156855823143453*(4*t-4)^6*(8-4*t)^2+50436168699316*(4*t-4)^7*(8-4*t)+6591489536196*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤9087986*(12-4*t)^4+46381435*(4*t-8)*(12-4*t)^3+90160723*(4*t-8)^2*(12-4*t)^2+79231945*(4*t-8)^3*(12-4*t)+26519671*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6591489536196*(12-4*t)^8+55027663879820*(4*t-8)*(12-4*t)^7+188996289406981*(4*t-8)^2*(12-4*t)^6+341685040580550*(4*t-8)^3*(12-4*t)^5+347259383310091*(4*t-8)^4*(12-4*t)^4+205259685208240*(4*t-8)^5*(12-4*t)^3+88766530647291*(4*t-8)^6*(12-4*t)^2+44410228180190*(4*t-8)^7*(12-4*t)+14792949948241*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26519671*(16-4*t)^4+132925423*(4*t-12)*(16-4*t)^3+251241157*(4*t-12)^2*(16-4*t)^2+212107589*(4*t-12)^3*(16-4*t)+67427184*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤14792949948241*(16-4*t)^8+192276970991666*(4*t-12)*(16-4*t)^7+1123833730327623*(4*t-12)^2*(16-4*t)^6+3756721092235260*(4*t-12)^3*(16-4*t)^5+7753894421641871*(4*t-12)^4*(16-4*t)^4+10067886047478610*(4*t-12)^5*(16-4*t)^3+8021596754216697*(4*t-12)^6*(16-4*t)^2+3587634862598752*(4*t-12)^7*(16-4*t)+690425142169856*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤67427184+57601147*(t-4)+19481494*(t-4)^2+2942860*(t-4)^3+155000*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤690425142169856+1935766274760096*(t-4)+2240056696781401*(t-4)^2+1385170324759716*(t-4)^3+500955258432876*(t-4)^4+108518974435680*(t-4)^5+13699688119600*(t-4)^6+912286600000*(t-4)^7+24025000000*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass375 (L c : ℂ) (gr : (703/1000)≤L.re) (cr : (1/4)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(703/1000)) (u:=(3/8)) (v:=(3873/5000)) (d:=(197/1250)) (T:=(22303/5000))
      (K:=(241/50)) (B:=(133/40)) (U:=(27/250)) (E:=(31/50)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray375 t ht
  norm_num at H ⊢
  exact H

private theorem ray380 (t : ℝ) (ht : 0≤t) :
    let H := ((723/1000)+(6/25)*t)*((239/50)+(3391/1000)*t+(27/200)*t^2+(5/8)*t^3)-((3391/1000)+2*(27/200)*t+3*(5/8)*t^2)
    0≤H ∧ t^2*(9-6*(6/25)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤64940*(4-4*t)^4+3588653*(4*t-0)*(4-4*t)^3+9412764*(4*t-0)^2*(4-4*t)^2+8803604*(4*t-0)^3*(4-4*t)+3064553*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤4217203600*(4-4*t)^8+466094251640*(4*t-0)*(4-4*t)^7+5100960142729*(4*t-0)^2*(4-4*t)^6+14701699621304*(4*t-0)^3*(4-4*t)^5+18624310074160*(4*t-0)^4*(4-4*t)^4+13487728237130*(4*t-0)^5*(4-4*t)^3+7835271697800*(4*t-0)^6*(4-4*t)^2+3718222098024*(4*t-0)^7*(4-4*t)+831485089809*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3064553*(8-4*t)^4+15712820*(4*t-4)*(8-4*t)^3+30140412*(4*t-4)^2*(8-4*t)^2+26484851*(4*t-4)^3*(8-4*t)+9142706*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤831485089809*(8-4*t)^8+9585539338920*(4*t-4)*(8-4*t)^7+48906492384072*(4*t-4)^2*(8-4*t)^6+140710196136886*(4*t-4)^3*(8-4*t)^5+244024442710220*(4*t-4)^4*(8-4*t)^4+256244029179064*(4*t-4)^5*(8-4*t)^3+156697183761945*(4*t-4)^6*(8-4*t)^2+50526412293612*(4*t-4)^7*(8-4*t)+6629073002436*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤9142706*(12-4*t)^4+46656797*(4*t-8)*(12-4*t)^3+90656250*(4*t-8)^2*(12-4*t)^2+79597208*(4*t-8)^3*(12-4*t)+26605049*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6629073002436*(12-4*t)^8+55538755745364*(4*t-8)*(12-4*t)^7+191783587924209*(4*t-8)^2*(12-4*t)^6+349728248392196*(4*t-8)^3*(12-4*t)^5+360581497153240*(4*t-8)^4*(12-4*t)^4+217781516236106*(4*t-8)^5*(12-4*t)^3+94583468207764*(4*t-8)^6*(12-4*t)^2+44975238206384*(4*t-8)^7*(12-4*t)+14468632292401*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26605049*(16-4*t)^4+133243184*(4*t-12)*(16-4*t)^3+251594178*(4*t-12)^2*(16-4*t)^2+212163275*(4*t-12)^3*(16-4*t)+67357232*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤14468632292401*(16-4*t)^8+186522878472032*(4*t-12)*(16-4*t)^7+1085416950067300*(4*t-12)^2*(16-4*t)^6+3621247359916454*(4*t-12)^3*(16-4*t)^5+7469575896959620*(4*t-12)^4*(16-4*t)^4+9698673665039276*(4*t-12)^5*(16-4*t)^3+7729310093516217*(4*t-12)^6*(16-4*t)^2+3457941872109600*(4*t-12)^7*(16-4*t)+665636702701824*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤67357232+57265653*(t-4)+19247745*(t-4)^2+2884275*(t-4)^3+150000*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤665636702701824+1867151749504992*(t-4)+2161544664400089*(t-4)^2+1336062933058570*(t-4)^3+482462639798175*(t-4)^4+104211275319750*(t-4)^5+13093365775625*(t-4)^6+865282500000*(t-4)^7+22500000000*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass380 (L c : ℂ) (gr : (723/1000)≤L.re) (cr : (6/25)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(723/1000)) (u:=(19/50)) (v:=(7829/10000)) (d:=(407/2500)) (T:=(4441/1000))
      (K:=(239/50)) (B:=(3391/1000)) (U:=(27/200)) (E:=(5/8)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray380 t ht
  norm_num at H ⊢
  exact H

private theorem ray385 (t : ℝ) (ht : 0≤t) :
    let H := ((743/1000)+(23/100)*t)*((4741/1000)+(691/200)*t+(41/250)*t^2+(629/1000)*t^3)-((691/200)+2*(41/250)*t+3*(629/1000)*t^2)
    0≤H ∧ t^2*(9-6*(23/100)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤67563*(4-4*t)^4+3599747*(4*t-0)*(4-4*t)^3+9423365*(4*t-0)^2*(4-4*t)^2+8822808*(4*t-0)^3*(4-4*t)+3076297*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤4564758969*(4-4*t)^8+486419413122*(4*t-0)*(4-4*t)^7+5231520082999*(4*t-0)^2*(4-4*t)^6+15035650531118*(4*t-0)^3*(4-4*t)^5+19115248890799*(4*t-0)^4*(4-4*t)^4+13948862011558*(4*t-0)^5*(4-4*t)^3+8100079963674*(4*t-0)^6*(4-4*t)^2+3803155563952*(4*t-0)^7*(4-4*t)+843603232209*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3076297*(8-4*t)^4+15787568*(4*t-4)*(8-4*t)^3+30317645*(4*t-4)^2*(8-4*t)^2+26661521*(4*t-4)^3*(8-4*t)+9199817*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤843603232209*(8-4*t)^8+9694496151392*(4*t-4)*(8-4*t)^7+49339464075754*(4*t-4)^2*(8-4*t)^6+141721278210194*(4*t-4)^3*(8-4*t)^5+245583488763179*(4*t-4)^4*(8-4*t)^4+257914530626202*(4*t-4)^5*(8-4*t)^3+157910273775371*(4*t-4)^6*(8-4*t)^2+51042228283314*(4*t-4)^7*(8-4*t)+6716632833489*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤9199817*(12-4*t)^4+46937015*(4*t-8)*(12-4*t)^3+91144127*(4*t-8)^2*(12-4*t)^2+79938904*(4*t-8)^3*(12-4*t)+26676645*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6716632833489*(12-4*t)^8+56423897052510*(4*t-8)*(12-4*t)^7+195581955159743*(4*t-8)^2*(12-4*t)^6+358513088282946*(4*t-8)^3*(12-4*t)^5+371859463203179*(4*t-8)^4*(12-4*t)^4+224567409862966*(4*t-8)^5*(12-4*t)^3+94147412349046*(4*t-8)^6*(12-4*t)^2+42203527394160*(4*t-8)^7*(12-4*t)+13423388456025*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26676645*(16-4*t)^4+133474256*(4*t-12)*(16-4*t)^3+251750183*(4*t-12)^2*(16-4*t)^2+212025285*(4*t-12)^3*(16-4*t)+67217383*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤13423388456025*(16-4*t)^8+172570687902240*(4*t-12)*(16-4*t)^7+1006717535905606*(4*t-12)^2*(16-4*t)^6+3373783265515346*(4*t-12)^3*(16-4*t)^5+6992237505899479*(4*t-12)^4*(16-4*t)^4+9117988971138406*(4*t-12)^5*(16-4*t)^3+7293058421393403*(4*t-12)^6*(16-4*t)^2+3272529575058310*(4*t-12)^7*(16-4*t)+631456577368689*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤67217383+56844247*(t-4)+18978626*(t-4)^2+2819787*(t-4)^3+144670*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤631456577368689+1779123043891202*(t-4)+2066135562308525*(t-4)^2+1278808813644086*(t-4)^3+461594259875874*(t-4)^4+99478680172304*(t-4)^5+12442474372209*(t-4)^6+815877170580*(t-4)^7+20929408900*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass385 (L c : ℂ) (gr : (743/1000)≤L.re) (cr : (23/100)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(743/1000)) (u:=(77/200)) (v:=(7913/10000)) (d:=(841/5000)) (T:=(44173/10000))
      (K:=(4741/1000)) (B:=(691/200)) (U:=(41/250)) (E:=(629/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray385 t ht
  norm_num at H ⊢
  exact H

end Borcea.GaussianCubic.Bernstein
