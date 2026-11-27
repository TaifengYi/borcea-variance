import Borcea.EndpointGaussianCubicCell

namespace Borcea.GaussianCubic.Bernstein
open Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 80000

/-- Nonnegative Bernstein coefficients on the unit intervals up to four, followed by the power basis at four, certify the cubic Gaussian comparison on the full ray. -/
private theorem rayE5 (t : ℝ) (ht : 0≤t) :
    let H := ((159/200)+(49/250)*t)*((2377/500)+(3731/1000)*t+(293/1000)*t^2+(161/250)*t^3)-((3731/1000)+2*(293/1000)*t+3*(161/250)*t^2)
    0≤H ∧ t^2*(9-6*(49/250)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤48430*(4-4*t)^4+3505649*(4*t-0)*(4-4*t)^3+9258578*(4*t-0)^2*(4-4*t)^2+8763337*(4*t-0)^3*(4-4*t)+3088202*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤2345464900*(4-4*t)^8+339557162140*(4*t-0)*(4-4*t)^7+4186360776281*(4*t-0)^2*(4-4*t)^6+11763466236064*(4*t-0)^3*(4-4*t)^5+13638757009230*(4*t-0)^4*(4-4*t)^4+8628382815768*(4*t-0)^5*(4-4*t)^3+5036793569081*(4*t-0)^6*(4-4*t)^2+2829909700148*(4*t-0)^7*(4-4*t)+712991592804*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤3088202*(8-4*t)^4+15942279*(4*t-4)*(8-4*t)^3+30795404*(4*t-4)^2*(8-4*t)^2+27191083*(4*t-4)^3*(8-4*t)+9375980*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤712991592804*(8-4*t)^8+8577955784716*(4*t-4)*(8-4*t)^7+45273116161057*(4*t-4)^2*(8-4*t)^6+133520958776964*(4*t-4)^3*(8-4*t)^5+235738410895450*(4*t-4)^4*(8-4*t)^4+251029750481904*(4*t-4)^5*(8-4*t)^3+155477178704729*(4*t-4)^6*(8-4*t)^2+50782100772680*(4*t-4)^7*(8-4*t)+6725000960400*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤9375980*(12-4*t)^4+47816757*(4*t-8)*(12-4*t)^3+92672426*(4*t-8)^2*(12-4*t)^2+80977701*(4*t-8)^3*(12-4*t)+26872276*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6725000960400*(12-4*t)^8+56817914593720*(4*t-8)*(12-4*t)^7+197727875452009*(4*t-8)^2*(12-4*t)^6+361800359328924*(4*t-8)^3*(12-4*t)^5+367084487657750*(4*t-8)^4*(12-4*t)^4+200770190203116*(4*t-8)^5*(12-4*t)^3+59642077368553*(4*t-8)^6*(12-4*t)^2+19150262234952*(4*t-8)^7*(12-4*t)+7375217420176*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤26872276*(16-4*t)^4+134000507*(4*t-12)*(16-4*t)^3+251740844*(4*t-12)^2*(16-4*t)^2+211053367*(4*t-12)^3*(16-4*t)+66566978*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤7375217420176*(16-4*t)^8+98853216487864*(4*t-12)*(16-4*t)^7+617562757138937*(4*t-12)^2*(16-4*t)^6+2210410114722400*(4*t-12)^3*(16-4*t)^5+4836077312550330*(4*t-12)^4*(16-4*t)^4+6579043078159188*(4*t-12)^5*(16-4*t)^3+5436850170535553*(4*t-12)^6*(16-4*t)^2+2501761675829852*(4*t-12)^7*(16-4*t)+492218560052484*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤66566978+55214545*(t-4)+17982611*(t-4)^2+2588992*(t-4)^3+126224*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤492218560052484+1435986804590020*(t-4)+1706638121196141*(t-4)^2+1069302115566342*(t-4)^3+387255029416745*(t-4)^4+83052473492384*(t-4)^5+10242553757792*(t-4)^6+653585852416*(t-4)^7+15932498176*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem massE5 (L c : ℂ) (gr : (159/200)≤L.re) (cr : (49/250)≤c.re) (cn : ‖c‖≤1) :
    ((211/250):ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(159/200)) (u:=(201/500)) (v:=(41/50)) (d:=(1861/10000)) (T:=(21359/5000))
      (K:=(2377/500)) (B:=(3731/1000)) (U:=(293/1000)) (E:=(161/250)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := rayE5 t ht
  norm_num at H ⊢
  exact H

private theorem rayE6 (t : ℝ) (ht : 0≤t) :
    let H := ((4/5)+(24/125)*t)*((1193/250)+(3769/1000)*t+(38/125)*t^2+(653/1000)*t^3)-((3769/1000)+2*(38/125)*t+3*(653/1000)*t^2)
    0≤H ∧ t^2*(9-6*(24/125)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤6075*(4-4*t)^4+439728*(4*t-0)*(4-4*t)^3+1158715*(4*t-0)^2*(4-4*t)^2+1095142*(4*t-0)^3*(4-4*t)+385752*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤36905625*(4-4*t)^8+5342695200*(4*t-0)*(4-4*t)^7+66814101234*(4*t-0)^2*(4-4*t)^6+188594834340*(4*t-0)^3*(4-4*t)^5+219061540777*(4*t-0)^4*(4-4*t)^4+136666835972*(4*t-0)^5*(4-4*t)^3+76289257524*(4*t-0)^6*(4-4*t)^2+41906433568*(4*t-0)^7*(4-4*t)+10554605504*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤385752*(8-4*t)^4+1990874*(4*t-4)*(8-4*t)^3+3845911*(4*t-4)^2*(8-4*t)^2+3397492*(4*t-4)^3*(8-4*t)+1172375*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤10554605504*(8-4*t)^8+126967254496*(4*t-4)*(8-4*t)^7+671715004020*(4*t-4)^2*(8-4*t)^6+1987127100396*(4*t-4)^3*(8-4*t)^5+3517105397937*(4*t-4)^4*(8-4*t)^4+3749755521924*(4*t-4)^5*(8-4*t)^3+2321526707314*(4*t-4)^6*(8-4*t)^2+756769367000*(4*t-4)^7*(8-4*t)+99963140625*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤1172375*(12-4*t)^4+5981508*(4*t-8)*(12-4*t)^3+11597959*(4*t-8)^2*(12-4*t)^2+10138866*(4*t-8)^3*(12-4*t)+3365712*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤99963140625*(12-4*t)^8+842640883000*(4*t-8)*(12-4*t)^7+2922627319314*(4*t-8)^2*(12-4*t)^6+5323425137844*(4*t-8)^3*(12-4*t)^5+5374447357537*(4*t-8)^4*(12-4*t)^4+2946870856380*(4*t-8)^5*(12-4*t)^3+930383329572*(4*t-8)^6*(12-4*t)^2+344005925184*(4*t-8)^7*(12-4*t)+129767266944*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤3365712*(16-4*t)^4+16786830*(4*t-12)*(16-4*t)^3+31541851*(4*t-12)^2*(16-4*t)^2+26446720*(4*t-12)^3*(16-4*t)+8341659*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤129767266944*(16-4*t)^8+1732270345920*(4*t-12)*(16-4*t)^7+10648234274724*(4*t-12)^2*(16-4*t)^6+37456966973940*(4*t-12)^3*(16-4*t)^5+80746418493817*(4*t-12)^4*(16-4*t)^4+108558276459380*(4*t-12)^5*(16-4*t)^3+88882104300018*(4*t-12)^6*(16-4*t)^2+40600039816960*(4*t-12)^7*(16-4*t)+7941274872281*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤8341659+6919916*(t-4)+2251645*(t-4)^2+323348*(t-4)^3+15672*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤7941274872281+22930159161288*(t-4)+27037522005166*(t-4)^2+16844906032304*(t-4)^3+6074448163257*(t-4)^4+1298027662024*(t-4)^5+159504489984*(t-4)^6+10135019712*(t-4)^7+245611584*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem massE6 (L c : ℂ) (gr : (4/5)≤L.re) (cr : (24/125)≤c.re) (cn : ‖c‖≤1) :
    ((21/25):ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(4/5)) (u:=(101/250)) (v:=(4117/5000)) (d:=(941/5000)) (T:=(42507/10000))
      (K:=(1193/250)) (B:=(3769/1000)) (U:=(38/125)) (E:=(653/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := rayE6 t ht
  norm_num at H ⊢
  exact H

private theorem rayE9 (t : ℝ) (ht : 0≤t) :
    let H := ((41/50)+(9/50)*t)*((4773/1000)+(773/200)*t+(351/1000)*t^2+(331/500)*t^3)-((773/200)+2*(351/1000)*t+3*(331/500)*t^2)
    0≤H ∧ t^2*(9-6*(9/50)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤2443*(4-4*t)^4+176094*(4*t-0)*(4-4*t)^3+463500*(4*t-0)^2*(4-4*t)^2+438791*(4*t-0)^3*(4-4*t)+154900*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤5968249*(4-4*t)^8+860395284*(4*t-0)*(4-4*t)^7+10773757836*(4*t-0)^2*(4-4*t)^6+30383070826*(4*t-0)^3*(4-4*t)^5+35326016108*(4*t-0)^4*(4-4*t)^4+22113178200*(4*t-0)^5*(4-4*t)^3+12329841681*(4*t-0)^6*(4-4*t)^2+6737451800*(4*t-0)^7*(4-4*t)+1694010000*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤154900*(8-4*t)^4+800409*(4*t-4)*(8-4*t)^3+1548354*(4*t-4)^2*(8-4*t)^2+1369214*(4*t-4)^3*(8-4*t)+472327*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤1694010000*(8-4*t)^8+20366708200*(4*t-4)*(8-4*t)^7+107734636481*(4*t-4)^2*(8-4*t)^6+318815450772*(4*t-4)^3*(8-4*t)^5+564789430968*(4*t-4)^4*(8-4*t)^4+603165510998*(4*t-4)^5*(8-4*t)^3+374505777312*(4*t-4)^6*(8-4*t)^2+122633481956*(4*t-4)^7*(8-4*t)+16292794929*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤472327*(12-4*t)^4+2409402*(4*t-8)*(12-4*t)^3+4668918*(4*t-8)^2*(12-4*t)^2+4076903*(4*t-8)^3*(12-4*t)+1351018*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤16292794929*(12-4*t)^8+138051236908*(4*t-8)*(12-4*t)^7+482430061976*(4*t-8)^2*(12-4*t)^6+888863460634*(4*t-8)^3*(12-4*t)^5+914036332508*(4*t-8)^4*(12-4*t)^4+515742544380*(4*t-8)^5*(12-4*t)^3+164922588457*(4*t-8)^6*(12-4*t)^2+53938674508*(4*t-8)^7*(12-4*t)+18949636324*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤1351018*(16-4*t)^4+6731241*(4*t-12)*(16-4*t)^3+12631932*(4*t-12)^2*(16-4*t)^2+10576010*(4*t-12)^3*(16-4*t)+3330259*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤18949636324*(16-4*t)^8+249255506676*(4*t-12)*(16-4*t)^7+1532140413633*(4*t-12)^2*(16-4*t)^6+5421916931584*(4*t-12)^3*(16-4*t)^5+11772730016768*(4*t-12)^4*(16-4*t)^4+15933430145478*(4*t-12)^5*(16-4*t)^3+13119097980876*(4*t-12)^6*(16-4*t)^2+6020104973180*(4*t-12)^7*(16-4*t)+1181825007081*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤3330259+2745026*(t-4)+885456*(t-4)^2+125629*(t-4)^3+5958*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤1181825007081+3434495083468*(t-4)+4069463366884*(t-4)^2+2541153699534*(t-4)^3+916125436888*(t-4)^4+195187633464*(t-4)^5+23833739337*(t-4)^6+1496995164*(t-4)^7+35497764*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem massE9 (L c : ℂ) (gr : (41/50)≤L.re) (cr : (9/50)≤c.re) (cn : ‖c‖≤1) :
    ((167/200):ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(41/50)) (u:=(41/100)) (v:=(8337/10000)) (d:=(973/5000)) (T:=(42137/10000))
      (K:=(4773/1000)) (B:=(773/200)) (U:=(351/1000)) (E:=(331/500)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := rayE9 t ht
  norm_num at H ⊢
  exact H

end Borcea.GaussianCubic.Bernstein
