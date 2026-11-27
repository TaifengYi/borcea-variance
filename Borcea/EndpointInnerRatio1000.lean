import Borcea.EndpointInnerStage1000Transfer
import Borcea.EndpointInnerStage1000Small0
import Borcea.EndpointInnerStage1000Small1
import Borcea.EndpointInnerStage1000Small2
import Borcea.EndpointInnerStage1000Small3
import Borcea.EndpointInnerStage1000Small4
import Borcea.EndpointInnerStage1000Small5
import Borcea.EndpointInnerStage1000Band4
import Borcea.EndpointInnerStage1000Band5
import Borcea.EndpointInnerStage1000Band6
import Borcea.EndpointInnerStage1000Band7
import Borcea.EndpointInnerStage1000Band8
import Borcea.EndpointInnerStage1000Band9
import Borcea.EndpointInnerStage1000Band10
import Borcea.EndpointInnerStage1000Band11
import Borcea.EndpointInnerStage1000Band12
import Borcea.EndpointInnerStage1000Band13
import Borcea.EndpointInnerStage1000Band14
import Borcea.EndpointInnerStage1000Band15
import Borcea.EndpointInnerStage1000Band16
import Borcea.EndpointInnerStage1000Band17

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus High

theorem EndpointViolation.inner_ratio_from1000 {m : ℕ} (hm : 1000≤m) (hmU : m≤1500)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 21/200≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := 
  v.inner_ratio_from1000_of_bands hm hmU ζ hζ
    stage1000Small0 stage1000Small1 stage1000Small2 stage1000Small3 stage1000Small4 stage1000Small5 stage1000Band4 stage1000Band5 stage1000Band6 stage1000Band7 stage1000Band8 stage1000Band9 stage1000Band10 stage1000Band11 stage1000Band12 stage1000Band13 stage1000Band14 stage1000Band15 stage1000Band16 stage1000Band17 ha hA hdr

end Borcea
