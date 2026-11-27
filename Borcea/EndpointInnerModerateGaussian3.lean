import Borcea.EndpointGaussianCubicCell

namespace Borcea.GaussianCubic.Bernstein
open Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 80000

/-- Nonnegative Bernstein coefficients on the unit intervals up to four, followed by the power basis at four, certify the cubic Gaussian comparison on the full ray. -/
private theorem ray410 (t : ℝ) (ht : 0≤t) :
    let H := ((169/200)+(9/50)*t)*((567/125)+(939/250)*t+(321/1000)*t^2+(33/50)*t^3)-((939/250)+2*(321/1000)*t+3*(33/50)*t^2)
    0≤H ∧ t^2*(9-6*(9/50)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤5128*(4-4*t)^4+243732*(4*t-0)*(4-4*t)^3+631583*(4*t-0)^2*(4-4*t)^2+593514*(4*t-0)^3*(4-4*t)+208455*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤236667456*(4-4*t)^8+22497438528*(4*t-0)*(4-4*t)^7+232945227648*(4*t-0)^2*(4-4*t)^6+665649495864*(4*t-0)^3*(4-4*t)^5+856365379785*(4*t-0)^4*(4-4*t)^4+634689120996*(4*t-0)^5*(4-4*t)^3+359349230534*(4*t-0)^6*(4-4*t)^2+159777295660*(4*t-0)^7*(4-4*t)+34281383225*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤208455*(8-4*t)^4+1074126*(4*t-4)*(8-4*t)^3+2073419*(4*t-4)^2*(8-4*t)^2+1830992*(4*t-4)^3*(8-4*t)+631164*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤34281383225*(8-4*t)^8+388724835940*(4*t-4)*(8-4*t)^7+1961982012494*(4*t-4)^2*(8-4*t)^6+5614268494772*(4*t-4)^3*(8-4*t)^5+9727934429065*(4*t-4)^4*(8-4*t)^4+10250538757616*(4*t-4)^5*(8-4*t)^3+6322399071464*(4*t-4)^6*(8-4*t)^2+2069012224384*(4*t-4)^7*(8-4*t)+276511954064*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤631164*(12-4*t)^4+3218320*(4*t-8)*(12-4*t)^3+6235403*(4*t-8)^2*(12-4*t)^2+5444894*(4*t-8)^3*(12-4*t)+1804567*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤276511954064*(12-4*t)^8+2355179040640*(4*t-8)*(12-4*t)^7+8325566785256*(4*t-8)^2*(12-4*t)^6+15698578672368*(4*t-8)^3*(12-4*t)^5+16936456864905*(4*t-8)^4*(12-4*t)^4+10634084094996*(4*t-8)^5*(12-4*t)^3+4212680780142*(4*t-8)^6*(12-4*t)^2+1470168556164*(4*t-8)^7*(12-4*t)+407358517401*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤1804567*(16-4*t)^4+8991642*(4*t-12)*(16-4*t)^3+16875647*(4*t-12)^2*(16-4*t)^2+14130708*(4*t-12)^3*(16-4*t)+4450056*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤407358517401*(16-4*t)^8+5047567722252*(4*t-12)*(16-4*t)^7+29254474942758*(4*t-12)^2*(16-4*t)^6+98920542344580*(4*t-12)^3*(16-4*t)^5+207950806486665*(4*t-12)^4*(16-4*t)^4+275150709000504*(4*t-12)^5*(16-4*t)^3+222958912583552*(4*t-12)^6*(16-4*t)^2+101138354553664*(4*t-12)^7*(16-4*t)+19686185628224*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤4450056+3669516*(t-4)+1183859*(t-4)^2+167752*(t-4)^3+7920*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤19686185628224+56351130472128*(t-4)+66203628298176*(t-4)^2+41123716054408*(t-4)^3+14771534834865*(t-4)^4+3137831070384*(t-4)^5+382037540576*(t-4)^6+23914725120*(t-4)^7+564537600*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass410 (L c : ℂ) (gr : (169/200)≤L.re) (cr : (9/50)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(169/200)) (u:=(41/100)) (v:=(8337/10000)) (d:=(973/5000)) (T:=(21711/5000))
      (K:=(567/125)) (B:=(939/250)) (U:=(321/1000)) (E:=(33/50)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray410 t ht
  norm_num at H ⊢
  exact H

private theorem ray420 (t : ℝ) (ht : 0≤t) :
    let H := ((177/200)+(4/25)*t)*((4469/1000)+(31/8)*t+(99/250)*t^2+(337/500)*t^3)-((31/8)+2*(99/250)*t+3*(337/500)*t^2)
    0≤H ∧ t^2*(9-6*(4/25)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤16013*(4-4*t)^4+734535*(4*t-0)*(4-4*t)^3+1897219*(4*t-0)^2*(4-4*t)^2+1786855*(4*t-0)^3*(4-4*t)+629726*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤256416169*(4-4*t)^8+23524217910*(4*t-0)*(4-4*t)^7+240302001919*(4*t-0)^2*(4-4*t)^6+684373334560*(4*t-0)^3*(4-4*t)^5+883022613687*(4*t-0)^4*(4-4*t)^4+658822087310*(4*t-0)^5*(4-4*t)^3+372707055013*(4*t-0)^6*(4-4*t)^2+164058103460*(4*t-0)^7*(4-4*t)+34954835076*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤629726*(8-4*t)^4+3250953*(4*t-4)*(8-4*t)^3+6289513*(4*t-4)^2*(8-4*t)^2+5563313*(4*t-4)^3*(8-4*t)+1916595*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤34954835076*(8-4*t)^8+395219257756*(4*t-4)*(8-4*t)^7+1990835135085*(4*t-4)^2*(8-4*t)^6+5692547996254*(4*t-4)^3*(8-4*t)^5+9870371357687*(4*t-4)^4*(8-4*t)^4+10426579403208*(4*t-4)^5*(8-4*t)^3+6462549872439*(4*t-4)^6*(8-4*t)^2+2131635758470*(4*t-4)^7*(8-4*t)+287736394025*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤1916595*(12-4*t)^4+9769447*(4*t-8)*(12-4*t)^3+18907915*(4*t-8)^2*(12-4*t)^2+16478383*(4*t-8)^3*(12-4*t)+5444888*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤287736394025*(12-4*t)^8+2472146545930*(4*t-8)*(12-4*t)^7+8846125384659*(4*t-8)^2*(12-4*t)^6+16972519877780*(4*t-8)^3*(12-4*t)^5+18764318608347*(4*t-8)^4*(12-4*t)^4+12122819676762*(4*t-8)^5*(12-4*t)^3+4774465271729*(4*t-8)^6*(12-4*t)^2+1461899712208*(4*t-8)^7*(12-4*t)+357205332544*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤5444888*(16-4*t)^4+27080721*(4*t-12)*(16-4*t)^3+50714929*(4*t-12)^2*(16-4*t)^2+42358033*(4*t-12)^3*(16-4*t)+13300505*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤357205332544*(16-4*t)^8+4253385608496*(4*t-12)*(16-4*t)^7+24314866545745*(4*t-12)^2*(16-4*t)^6+82399176738226*(4*t-12)^3*(16-4*t)^5+174742091175507*(4*t-12)^4*(16-4*t)^4+233591802477524*(4*t-12)^5*(16-4*t)^3+191116093107379*(4*t-12)^6*(16-4*t)^2+87419259413330*(4*t-12)^7*(16-4*t)+17133833255025*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤13300505+10843987*(t-4)+3443860*(t-4)^2+477058*(t-4)^3+21568*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤17133833255025+49651406626870*(t-4)+58928608354769*(t-4)^2+36794970768220*(t-4)^3+13218723783772*(t-4)^4+2793608150992*(t-4)^5+336138680324*(t-4)^6+20578373888*(t-4)^7+465178624*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass420 (L c : ℂ) (gr : (177/200)≤L.re) (cr : (4/25)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(177/200)) (u:=(21/50)) (v:=(851/1000)) (d:=(2051/10000)) (T:=(43149/10000))
      (K:=(4469/1000)) (B:=(31/8)) (U:=(99/250)) (E:=(337/500)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray420 t ht
  norm_num at H ⊢
  exact H

private theorem ray425 (t : ℝ) (ht : 0≤t) :
    let H := ((181/200)+(3/20)*t)*((4437/1000)+(1967/500)*t+(17/40)*t^2+(691/1000)*t^3)-((1967/500)+2*(17/40)*t+3*(691/1000)*t^2)
    0≤H ∧ t^2*(9-6*(3/20)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤16297*(4-4*t)^4+740352*(4*t-0)*(4-4*t)^3+1903619*(4*t-0)^2*(4-4*t)^2+1789191*(4*t-0)^3*(4-4*t)+630357*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤265592209*(4-4*t)^8+24131033088*(4*t-0)*(4-4*t)^7+250167641590*(4*t-0)^2*(4-4*t)^6+717013159230*(4*t-0)^3*(4-4*t)^5+929573423683*(4*t-0)^4*(4-4*t)^4+689248095786*(4*t-0)^5*(4-4*t)^3+377123558447*(4*t-0)^6*(4-4*t)^2+159658142374*(4*t-0)^7*(4-4*t)+33349947449*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤630357*(8-4*t)^4+3253665*(4*t-4)*(8-4*t)^3+6297041*(4*t-4)^2*(8-4*t)^2+5575256*(4*t-4)^3*(8-4*t)+1922253*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤33349947449*(8-4*t)^8+373941016810*(4*t-4)*(8-4*t)^7+1877103679499*(4*t-4)^2*(8-4*t)^6+5365727103314*(4*t-4)^3*(8-4*t)^5+9312167250803*(4*t-4)^4*(8-4*t)^4+9843965849482*(4*t-4)^5*(8-4*t)^3+6100491372282*(4*t-4)^6*(8-4*t)^2+2010105143536*(4*t-4)^7*(8-4*t)+271056596009*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤1922253*(12-4*t)^4+9802768*(4*t-8)*(12-4*t)^3+18979577*(4*t-8)^2*(12-4*t)^2+16543523*(4*t-8)^3*(12-4*t)+5465191*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤271056596009*(12-4*t)^8+2326800392608*(4*t-8)*(12-4*t)^7+8317358115786*(4*t-8)^2*(12-4*t)^6+15946453572910*(4*t-8)^3*(12-4*t)^5+17655938432903*(4*t-8)^4*(12-4*t)^4+11526136156918*(4*t-8)^5*(12-4*t)^3+4718180059943*(4*t-8)^6*(12-4*t)^2+1547026015786*(4*t-8)^7*(12-4*t)+384312666481*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤5465191*(16-4*t)^4+27178005*(4*t-12)*(16-4*t)^3+50883023*(4*t-12)^2*(16-4*t)^2+42479376*(4*t-12)^3*(16-4*t)+13329897*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤384312666481*(16-4*t)^8+4601976647910*(4*t-12)*(16-4*t)^7+26102834484811*(4*t-12)^2*(16-4*t)^6+87313913819862*(4*t-12)^3*(16-4*t)^5+182748282498943*(4*t-12)^4*(16-4*t)^4+241518146698266*(4*t-12)^5*(16-4*t)^3+195740296626638*(4*t-12)^6*(16-4*t)^2+88843413408544*(4*t-12)^7*(16-4*t)+17302154030609*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤13329897+10840212*(t-4)+3424277*(t-4)^2+469501*(t-4)^3+20730*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤17302154030609+49573818836328*(t-4)+58296715623882*(t-4)^2+36132577196242*(t-4)^3+12893311250773*(t-4)^4+2704838141074*(t-4)^5+322401713421*(t-4)^6+19465511460*(t-4)^7+429732900*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass425 (L c : ℂ) (gr : (181/200)≤L.re) (cr : (3/20)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(181/200)) (u:=(17/40)) (v:=(4299/5000)) (d:=(263/1250)) (T:=(43013/10000))
      (K:=(4437/1000)) (B:=(1967/500)) (U:=(17/40)) (E:=(691/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray425 t ht
  norm_num at H ⊢
  exact H

private theorem ray430 (t : ℝ) (ht : 0≤t) :
    let H := ((37/40)+(7/50)*t)*((881/200)+(3991/1000)*t+(233/500)*t^2+(699/1000)*t^3)-((3991/1000)+2*(233/500)*t+3*(699/1000)*t^2)
    0≤H ∧ t^2*(9-6*(7/50)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤16725*(4-4*t)^4+742175*(4*t-0)*(4-4*t)^3+1904733*(4*t-0)^2*(4-4*t)^2+1792204*(4*t-0)^3*(4-4*t)+632493*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤279725625*(4-4*t)^8+24825753750*(4*t-0)*(4-4*t)^7+254537049475*(4*t-0)^2*(4-4*t)^6+727239652350*(4*t-0)^3*(4-4*t)^5+943022699539*(4*t-0)^4*(4-4*t)^4+700581187614*(4*t-0)^5*(4-4*t)^3+383055756354*(4*t-0)^6*(4-4*t)^2+161512969144*(4*t-0)^7*(4-4*t)+33647395049*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤632493*(8-4*t)^4+3267740*(4*t-4)*(8-4*t)^3+6331341*(4*t-4)^2*(8-4*t)^2+5610085*(4*t-4)^3*(8-4*t)+1933563*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤33647395049*(8-4*t)^8+376845351640*(4*t-4)*(8-4*t)^7+1890382433826*(4*t-4)^2*(8-4*t)^6+5403031462490*(4*t-4)^3*(8-4*t)^5+9382007299199*(4*t-4)^4*(8-4*t)^4+9931484663210*(4*t-4)^5*(8-4*t)^3+6169947103191*(4*t-4)^6*(8-4*t)^2+2040505565710*(4*t-4)^7*(8-4*t)+276265874969*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤1933563*(12-4*t)^4+9858419*(4*t-8)*(12-4*t)^3+19076343*(4*t-8)^2*(12-4*t)^2+16610620*(4*t-8)^3*(12-4*t)+5478705*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤276265874969*(12-4*t)^8+2379748433794*(4*t-8)*(12-4*t)^7+8544647179779*(4*t-8)^2*(12-4*t)^6+16472525041554*(4*t-8)^3*(12-4*t)^5+18340208425039*(4*t-8)^4*(12-4*t)^4+11970508060110*(4*t-8)^5*(12-4*t)^3+4757608336030*(4*t-8)^6*(12-4*t)^2+1433373694200*(4*t-8)^7*(12-4*t)+337808477025*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤5478705*(16-4*t)^4+27219020*(4*t-12)*(16-4*t)^3+50901543*(4*t-12)^2*(16-4*t)^2+42438073*(4*t-12)^3*(16-4*t)+13296417*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤337808477025*(16-4*t)^8+3971561938200*(4*t-12)*(16-4*t)^7+22524926044030*(4*t-12)^2*(16-4*t)^6+76055599366650*(4*t-12)^3*(16-4*t)^5+161092487877739*(4*t-12)^4*(16-4*t)^4+215309675795958*(4*t-12)^5*(16-4*t)^3+176185523296191*(4*t-12)^6*(16-4*t)^2+80599830568882*(4*t-12)^7*(16-4*t)+15796305037889*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤13296417+10747595*(t-4)+3365826*(t-4)^2+455515*(t-4)^3+19572*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤15796305037889+45770609734230*(t-4)+54283250374909*(t-4)^2+33800104156450*(t-4)^3+12074241082174*(t-4)^4+2527072319460*(t-4)^5+299245808169*(t-4)^6+17830679160*(t-4)^7+383063184*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem mass430 (L c : ℂ) (gr : (37/40)≤L.re) (cr : (7/50)≤c.re) (cn : ‖c‖≤1) :
    (17/20:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(37/40)) (u:=(43/100)) (v:=(4343/5000)) (d:=(2157/10000)) (T:=(42883/10000))
      (K:=(881/200)) (B:=(3991/1000)) (U:=(233/500)) (E:=(699/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := ray430 t ht
  norm_num at H ⊢
  exact H

end Borcea.GaussianCubic.Bernstein
