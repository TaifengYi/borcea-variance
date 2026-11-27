import Borcea.EndpointInnerRatio4000
import Borcea.EndpointInnerBelowBank
import Borcea.EndpointInnerRatio3500Transfer

namespace Borcea
open BorceaVariance InnerRatioGrid

theorem EndpointViolation.inner_ratio_from3500 {m : ℕ} (hm : 3500≤m) (hmU : m≤4000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 21/200≤a) (hA : a≤38/100)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  exact v.inner_ratio_from3500_of_receipts hm hmU ζ hζ
    (Covered.join (9/2) (21/200) (11/100) (1/6) (2/5) (953/25) (1089/25) (363/5) belowBox2 box2)
    (Covered.join (7/2) (21/200) (11/100) (2/5) (3/5) (953/25) (1089/25) (363/5) belowBox3 box3)
    (Covered.join (9/2) (11/100) (3/25) (1/6) (2/5) (2087/50) (477/10) (432/5) belowBox4 box4)
    (Covered.join (7/2) (11/100) (3/25) (2/5) (3/5) (2087/50) (477/10) (432/5) belowBox5 box5)
    (Covered.join (9/2) (3/25) (7/50) (1/6) (2/5) (4941/100) (5647/100) (11761/100) belowBox6 box6)
    (Covered.join (7/2) (3/25) (7/50) (2/5) (3/5) (4941/100) (5647/100) (11761/100) belowBox7 box7)
    (Covered.join (9/2) (7/50) (17/100) (1/6) (2/5) (6661/100) (7613/100) (17341/100) belowBox8 box8)
    (Covered.join (7/2) (7/50) (17/100) (2/5) (3/5) (6661/100) (7613/100) (17341/100) belowBox9 box9)
    (Covered.join (9/2) (17/100) (1/5) (1/6) (2/5) (971/10) (11097/100) (240) belowBox10 box10)
    (Covered.join (7/2) (17/100) (1/5) (2/5) (3/5) (971/10) (11097/100) (240) belowBox11 box11)
    (Covered.join (11/2) (1/5) (6/25) (1/6) (3/5) (13193/100) (7539/50) (1728/5) belowBox12 box12)
    (Covered.ofWitness box13)
    (Covered.ofWitness box14)
    (Covered.ofWitness box15)
    (Covered.ofWitness box16) ha hA hlo

end Borcea
