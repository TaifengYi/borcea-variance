import Borcea.EndpointInnerSignedHighBand0
import Borcea.EndpointInnerSignedHighBand1
import Borcea.EndpointInnerSignedHighBand2
import Borcea.EndpointInnerSignedHighBand3
import Borcea.EndpointInnerSignedHighBand4
import Borcea.EndpointInnerSignedHighBand5
import Borcea.EndpointInnerSignedHighBand6
import Borcea.EndpointInnerSignedHighBand7
import Borcea.EndpointInnerSignedHighBand8
import Borcea.EndpointInnerSignedHighBand9
import Borcea.EndpointInnerSignedHighBand10
import Borcea.EndpointInnerSignedHighBand11
import Borcea.EndpointInnerSignedHighBand12
import Borcea.EndpointInnerSignedHighBand13
import Borcea.EndpointInnerSignedHighBand14
import Borcea.EndpointInnerSignedHighBand15
import Borcea.EndpointInnerSignedHighBand16
import Borcea.EndpointInnerSignedHighBand17
import Borcea.EndpointInnerSignedHighBand18
import Borcea.EndpointInnerSignedHighBand19
import Borcea.EndpointInnerSigned2000Transfer

namespace Borcea
open BorceaVariance InnerSignedAnnulus.High

/-- The positive inner annulus in the degree band between the 2000
and 3500 lower bounds on the number of critical points. -/
theorem EndpointViolation.inner_ratio_from2000 {m : ℕ} (hm : 2000≤m) (hmU : m≤3500)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 21/200≤a) (hA : a≤19/50)
    (hdr : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False :=
  v.inner_signed_from2000_of_bands hm hmU ζ hζ
    band0 band1 band2 band3 band4 band5 band6 band7 band8 band9
    band10 band11 band12 band13 band14 band15 band16 band17 band18 band19 ha hA hdr

end Borcea
