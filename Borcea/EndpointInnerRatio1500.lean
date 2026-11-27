import Borcea.EndpointInnerStage1500Transfer
import Borcea.EndpointInnerStage1500Small0
import Borcea.EndpointInnerStage1500Small1
import Borcea.EndpointInnerStage1500Small2
import Borcea.EndpointInnerStage1500Band4
import Borcea.EndpointInnerStage1500Band5
import Borcea.EndpointInnerStage1500Band6
import Borcea.EndpointInnerStage1500Band7
import Borcea.EndpointInnerStage1500Band8
import Borcea.EndpointInnerStage1500Band9
import Borcea.EndpointInnerStage1500Band10
import Borcea.EndpointInnerStage1500Band11
import Borcea.EndpointInnerStage1500Band12
import Borcea.EndpointInnerStage1500Band13
import Borcea.EndpointInnerStage1500Band14
import Borcea.EndpointInnerStage1500Band15
import Borcea.EndpointInnerStage1500Band16
import Borcea.EndpointInnerStage1500Band17
import Borcea.EndpointInnerStage1500Band18
import Borcea.EndpointInnerStage1500Band19

namespace Borcea
open BorceaVariance InnerRatioGrid InnerSignedAnnulus High

theorem EndpointViolation.inner_ratio_from1500 {m : ℕ} (hm : 1500≤m) (hmU : m≤2000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 21/200≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := 
  v.inner_ratio_from1500_of_bands hm hmU ζ hζ
    stage1500Small0 stage1500Small1 stage1500Small2 stage1500Band4 stage1500Band5 stage1500Band6 stage1500Band7 stage1500Band8 stage1500Band9 stage1500Band10 stage1500Band11 stage1500Band12 stage1500Band13 stage1500Band14 stage1500Band15 stage1500Band16 stage1500Band17 stage1500Band18 stage1500Band19 ha hA hdr

end Borcea
