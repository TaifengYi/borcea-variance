import Borcea.EndpointGaussianCubicCell

namespace Borcea.GaussianCubic.Bernstein
open Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 80000

/-- Nonnegative Bernstein coefficients on the unit intervals up to four, followed by the power basis at four, certify the cubic Gaussian comparison on the full ray. -/
private theorem rayE1 (t : ℝ) (ht : 0≤t) :
    let H := ((193/250)+(107/500)*t)*((4681/1000)+(3567/1000)*t+(107/500)*t^2+(319/500)*t^3)-((3567/1000)+2*(107/500)*t+3*(319/500)*t^2)
    0≤H ∧ t^2*(9-6*(107/500)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤23366*(4-4*t)^4+1757193*(4*t-0)*(4-4*t)^3+4638656*(4*t-0)^2*(4-4*t)^2+4368363*(4*t-0)^3*(4-4*t)+1531800*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤545969956*(4-4*t)^8+82117143276*(4*t-0)*(4-4*t)^7+1054500911441*(4*t-0)^2*(4-4*t)^6+3006170044932*(4*t-0)^3*(4-4*t)^5+3511827334054*(4*t-0)^4*(4-4*t)^4+2194002955056*(4*t-0)^5*(4-4*t)^3+1219581821369*(4*t-0)^6*(4-4*t)^2+666916886800*(4*t-0)^7*(4-4*t)+167411240000*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤1531800*(8-4*t)^4+7886037*(4*t-4)*(8-4*t)^3+15191678*(4*t-4)^2*(8-4*t)^2+13394675*(4*t-4)^3*(8-4*t)+4625500*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤167411240000*(8-4*t)^8+2011662953200*(4*t-4)*(8-4*t)^7+10632804286169*(4*t-4)^2*(8-4*t)^6+31420195930172*(4*t-4)^3*(8-4*t)^5+55510567561634*(4*t-4)^4*(8-4*t)^4+58988907316300*(4*t-4)^5*(8-4*t)^3+36313531533625*(4*t-4)^6*(8-4*t)^2+11730138425000*(4*t-4)^7*(8-4*t)+1531250250000*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤4625500*(12-4*t)^4+23609325*(4*t-8)*(12-4*t)^3+45835628*(4*t-8)^2*(12-4*t)^2+40160575*(4*t-8)^3*(12-4*t)+13377038*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤1531250250000*(12-4*t)^8+12769865575000*(4*t-8)*(12-4*t)^7+43591621583625*(4*t-8)^2*(12-4*t)^6+77441955387200*(4*t-8)^3*(12-4*t)^5+74994907416134*(4*t-8)^4*(12-4*t)^4+38396027290900*(4*t-8)^5*(12-4*t)^3+11847659350353*(4*t-8)^6*(12-4*t)^2+5799075753700*(4*t-8)^7*(12-4*t)+2446145653444*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤13377038*(16-4*t)^4+66855729*(4*t-12)*(16-4*t)^3+125921090*(4*t-12)^2*(16-4*t)^2+105871503*(4*t-12)^3*(16-4*t)+33497370*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤2446145653444*(16-4*t)^8+33339254701404*(4*t-12)*(16-4*t)^7+204628911984281*(4*t-12)^2*(16-4*t)^6+712526774345448*(4*t-12)^3*(16-4*t)^5+1517836116349594*(4*t-12)^4*(16-4*t)^4+2018312297262000*(4*t-12)^5*(16-4*t)^3+1637087832545609*(4*t-12)^6*(16-4*t)^2+742065816894220*(4*t-12)^7*(16-4*t)+144249796916900*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤33497370+28117977*(t-4)+9290801*(t-4)^2+1361422*(t-4)^3+68266*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤144249796916900+411932558440980*(t-4)+481621427959269*(t-4)^2+298821170579434*(t-4)^3+107774311109029*(t-4)^4+23136405393808*(t-4)^5+2871961504216*(t-4)^6+185877668504*(t-4)^7+4660246756*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem massE1 (L c : ℂ) (gr : (193/250)≤L.re) (cr : (107/500)≤c.re) (cn : ‖c‖≤1) :
    ((17/20):ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(193/250)) (u:=(393/1000)) (v:=(8047/10000)) (d:=(883/5000)) (T:=(21857/5000))
      (K:=(4681/1000)) (B:=(3567/1000)) (U:=(107/500)) (E:=(319/500)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := rayE1 t ht
  norm_num at H ⊢
  exact H

private theorem rayE3 (t : ℝ) (ht : 0≤t) :
    let H := ((98/125)+(51/250)*t)*((4729/1000)+(183/50)*t+(51/200)*t^2+(161/250)*t^3)-((183/50)+2*(51/200)*t+3*(161/250)*t^2)
    0≤H ∧ t^2*(9-6*(51/250)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤11884*(4-4*t)^4+878575*(4*t-0)*(4-4*t)^3+2318061*(4*t-0)^2*(4-4*t)^2+2187162*(4*t-0)^3*(4-4*t)+768636*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤141229456*(4-4*t)^8+20881970600*(4*t-0)*(4-4*t)^7+264489704473*(4*t-0)^2*(4-4*t)^6+750165352566*(4*t-0)^3*(4-4*t)^5+873847448469*(4*t-0)^4*(4-4*t)^4+546558613164*(4*t-0)^5*(4-4*t)^3+306167883836*(4*t-0)^6*(4-4*t)^2+168262902064*(4*t-0)^7*(4-4*t)+42301300496*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤768636*(8-4*t)^4+3961926*(4*t-4)*(8-4*t)^3+7642353*(4*t-4)^2*(8-4*t)^2+6744077*(4*t-4)^3*(8-4*t)+2327858*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤42301300496*(8-4*t)^8+508557905872*(4*t-4)*(8-4*t)^7+2688232910492*(4*t-4)^2*(8-4*t)^6+7944354841700*(4*t-4)^3*(8-4*t)^5+14042178324589*(4*t-4)^4*(8-4*t)^4+14941836455378*(4*t-4)^5*(8-4*t)^3+9222699721677*(4*t-4)^6*(8-4*t)^2+2992507194132*(4*t-4)^7*(8-4*t)+392922868164*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤2327858*(12-4*t)^4+11878787*(4*t-8)*(12-4*t)^3+23046483*(4*t-8)^2*(12-4*t)^2+20170018*(4*t-8)^3*(12-4*t)+6707308*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤392922868164*(12-4*t)^8+3294258696492*(4*t-8)*(12-4*t)^7+11334960238197*(4*t-8)^2*(12-4*t)^6+20389400835130*(4*t-8)^3*(12-4*t)^5+20157395058149*(4*t-8)^4*(12-4*t)^4+10665320044180*(4*t-8)^5*(12-4*t)^3+3288345715852*(4*t-8)^6*(12-4*t)^2+1383046183088*(4*t-8)^7*(12-4*t)+559480606864*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤6707308*(16-4*t)^4+33488446*(4*t-12)*(16-4*t)^3+63001767*(4*t-12)^2*(16-4*t)^2+52900785*(4*t-12)^3*(16-4*t)+16713000*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤559480606864*(16-4*t)^8+7568643526736*(4*t-12)*(16-4*t)^7+46587527121388*(4*t-12)^2*(16-4*t)^6+163266261041724*(4*t-12)^3*(16-4*t)^5+350170285990509*(4*t-12)^4*(16-4*t)^4+468475657370190*(4*t-12)^5*(16-4*t)^3+381935617358225*(4*t-12)^6*(16-4*t)^2+173849639410000*(4*t-12)^7*(16-4*t)+33908369000000*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤16713000+13951215*(t-4)+4577412*(t-4)^2+664733*(t-4)^3+32844*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤33908369000000+97417312590000*(t-4)+114422473488225*(t-4)^2+71164283169160*(t-4)^3+25674710162934*(t-4)^4+5501941032912*(t-4)^5+680051000745*(t-4)^6+43664981304*(t-4)^7+1078728336*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem massE3 (L c : ℂ) (gr : (98/125)≤L.re) (cr : (51/250)≤c.re) (cn : ‖c‖≤1) :
    ((17/20):ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(98/125)) (u:=(199/500)) (v:=(8131/10000)) (d:=(909/5000)) (T:=(10781/2500))
      (K:=(4729/1000)) (B:=(183/50)) (U:=(51/200)) (E:=(161/250)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := rayE3 t ht
  norm_num at H ⊢
  exact H

private theorem rayE4 (t : ℝ) (ht : 0≤t) :
    let H := ((79/100)+(1/5)*t)*((592/125)+(3693/1000)*t+(27/100)*t^2+(647/1000)*t^3)-((3693/1000)+2*(27/100)*t+3*(647/1000)*t^2)
    0≤H ∧ t^2*(9-6*(1/5)*t^2+t^4)≤H^2 := by
  dsimp only
  by_cases up0 : t≤1
  · have x0 : 0≤4*t-0 := by linarith only [ht]
    have y0 : 0≤4-4*t := by linarith only [up0]
    constructor
    · have cert : 0≤4844*(4-4*t)^4+351843*(4*t-0)*(4-4*t)^3+927555*(4*t-0)^2*(4-4*t)^2+875470*(4*t-0)^3*(4-4*t)+307854*(4*t-0)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤23464336*(4-4*t)^8+3408654984*(4*t-0)*(4-4*t)^7+42779649489*(4*t-0)^2*(4-4*t)^6+121189021090*(4*t-0)^3*(4-4*t)^5+141396749997*(4*t-0)^4*(4-4*t)^4+88725701544*(4*t-0)^5*(4-4*t)^3+49550754840*(4*t-0)^6*(4-4*t)^2+27033882760*(4*t-0)^7*(4-4*t)+6774085316*(4*t-0)^8 := by positivity
      nlinarith only [cert]
  by_cases up1 : t≤2
  · have x0 : 0≤4*t-4 := by linarith only [le_of_not_ge up0]
    have y0 : 0≤8-4*t := by linarith only [up1]
    constructor
    · have cert : 0≤307854*(8-4*t)^4+1587362*(4*t-4)*(8-4*t)^3+3063231*(4*t-4)^2*(8-4*t)^2+2704065*(4*t-4)^3*(8-4*t)+933282*(4*t-4)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤6774085316*(8-4*t)^8+81351482296*(4*t-4)*(8-4*t)^7+429773951592*(4*t-4)^2*(8-4*t)^6+1269827426264*(4*t-4)^3*(8-4*t)^5+2244673406077*(4*t-4)^4*(8-4*t)^4+2389264232198*(4*t-4)^5*(8-4*t)^3+1475684232509*(4*t-4)^6*(8-4*t)^2+479310382660*(4*t-4)^7*(8-4*t)+63015291524*(4*t-4)^8 := by positivity
      nlinarith only [cert]
  by_cases up2 : t≤3
  · have x0 : 0≤4*t-8 := by linarith only [le_of_not_ge up1]
    have y0 : 0≤12-4*t := by linarith only [up2]
    constructor
    · have cert : 0≤933282*(12-4*t)^4+4762191*(4*t-8)*(12-4*t)^3+9237609*(4*t-8)^2*(12-4*t)^2+8081806*(4*t-8)^3*(12-4*t)+2686046*(4*t-8)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤63015291524*(12-4*t)^8+528934281724*(4*t-8)*(12-4*t)^7+1823051525957*(4*t-8)^2*(12-4*t)^6+3287725017222*(4*t-8)^3*(12-4*t)^5+3263304396717*(4*t-8)^4*(12-4*t)^4+1736055857280*(4*t-8)^5*(12-4*t)^3+532873629664*(4*t-8)^6*(12-4*t)^2+216205358152*(4*t-8)^7*(12-4*t)+86843114116*(4*t-8)^8 := by positivity
      nlinarith only [cert]
  by_cases up3 : t≤4
  · have x0 : 0≤4*t-12 := by linarith only [le_of_not_ge up2]
    have y0 : 0≤16-4*t := by linarith only [up3]
    constructor
    · have cert : 0≤2686046*(16-4*t)^4+13406562*(4*t-12)*(16-4*t)^3+25211877*(4*t-12)^2*(16-4*t)^2+21160045*(4*t-12)^3*(16-4*t)+6681624*(4*t-12)^4 := by positivity
      nlinarith only [cert]
    · have cert : 0≤86843114116*(16-4*t)^8+1173284467704*(4*t-12)*(16-4*t)^7+7232427396528*(4*t-12)^2*(16-4*t)^6+25402892737888*(4*t-12)^3*(16-4*t)^5+54601951131117*(4*t-12)^4*(16-4*t)^4+73184116542306*(4*t-12)^5*(16-4*t)^3+59754069298521*(4*t-12)^6*(16-4*t)^2+27230929026160*(4*t-12)^7*(16-4*t)+5316099277376*(4*t-12)^8 := by positivity
      nlinarith only [cert]
  have x0 : 0≤t-4 := by linarith only [le_of_not_ge up3]
  constructor
  · have cert : 0≤6681624+5566451*(t-4)+1821486*(t-4)^2+263553*(t-4)^3+12940*(t-4)^4 := by positivity
    nlinarith only [cert]
  · have cert : 0≤5316099277376+15297865192848*(t-4)+17988345881929*(t-4)^2+11192349232516*(t-4)^3+4036841398122*(t-4)^4+864175951396*(t-4)^5+106600241489*(t-4)^6+6820751640*(t-4)^7+167443600*(t-4)^8 := by positivity
    nlinarith only [cert]

theorem massE4 (L c : ℂ) (gr : (79/100)≤L.re) (cr : (1/5)≤c.re) (cn : ‖c‖≤1) :
    ((849/1000):ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cubic_cell (g:=(79/100)) (u:=(2/5)) (v:=(1633/2000)) (d:=(23/125)) (T:=(21467/5000))
      (K:=(592/125)) (B:=(3693/1000)) (U:=(27/100)) (E:=(647/1000)) L c gr (by norm_num) (by norm_num at *;exact cr) cn
  all_goals try norm_num
  intro t ht
  have H := rayE4 t ht
  norm_num at H ⊢
  exact H

end Borcea.GaussianCubic.Bernstein
