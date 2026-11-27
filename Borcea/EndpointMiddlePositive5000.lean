import Borcea.EndpointMiddleScaledPhysical
import Borcea.EndpointMiddleScaledFiveThousandData

namespace Borcea.ScaledDrift
open BorceaVariance FiveThousand

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem covers5000 : Covers 5000 (707/1000) := by
  intro a X g j s al au gl gu jl ju
  have leaf (l A j₀ j₁ c : ℚ) (b : Box)
      (al' : (l:ℝ)≤a) (au' : a≤(A:ℝ)) (gl' : (b.lo:ℝ)≤g) (gu' : g≤(b.hi:ℝ))
      (jl' : (j₀:ℝ)≤j) (ju' : j≤(j₁:ℝ))
      (num : 0≤j₀ ∧ 0<b.root ∧ (5/2)/b.root≤b.lo)
      (gh : b.hi≤53/10) (ok : RootOK 5000 l A b.hi j₀ b.root c)
      (im : ImagOK l A j₁ b) (test : price b≤81/100) :
      ∃ b : Box, 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ (5/2)/(b.root:ℝ)≤(b.lo:ℝ) ∧
        (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ j≤(b.imag:ℝ) ∧ price b≤81/100 := by
    have rt := root_from_stats s (n:=5000) rfl (by norm_num) al' au' gu' jl'
      (by exact_mod_cast num.1) (by exact_mod_cast num.2.1) ok
    exact ⟨b,by exact_mod_cast num.2.1,rt,by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr num.2.2),gl',gu',
      by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr gh),imag_from_stats s b al' au' gu' ju' rt im,test⟩
  rcases le_total g ((751/250):ℝ) with split1|split1
  · rcases le_total g ((232/125):ℝ) with split2|split2
    · rcases le_total a (1:ℝ) with split3|split3
      · rcases le_total a ((1/5):ℝ) with split4|split4
        · rcases le_total g ((641/500):ℝ) with split5|split5
          · rcases le_total g ((497/500):ℝ) with split6|split6
            · rcases le_total g ((851/1000):ℝ) with split7|split7
              · rcases le_total g ((779/1000):ℝ) with split8|split8
                · rcases le_total g ((743/1000):ℝ) with split9|split9
                  · exact leaf (1/10) (1/5) 0 1 (997/1000) box1
                      (by norm_num [box1] <;> linarith only [al]) (by norm_num [box1] <;> linarith only [split4]) (by norm_num [box1] <;> linarith only [gl]) (by norm_num [box1] <;> linarith only [split9]) (by norm_num [box1] <;> linarith only [jl]) (by norm_num [box1] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price1
                  · exact leaf (1/10) (1/5) 0 1 (997/1000) box2
                      (by norm_num [box2] <;> linarith only [al]) (by norm_num [box2] <;> linarith only [split4]) (by norm_num [box2] <;> linarith only [split9]) (by norm_num [box2] <;> linarith only [split8]) (by norm_num [box2] <;> linarith only [jl]) (by norm_num [box2] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price2
                · exact leaf (1/10) (1/5) 0 1 (997/1000) box3
                    (by norm_num [box3] <;> linarith only [al]) (by norm_num [box3] <;> linarith only [split4]) (by norm_num [box3] <;> linarith only [split8]) (by norm_num [box3] <;> linarith only [split7]) (by norm_num [box3] <;> linarith only [jl]) (by norm_num [box3] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price3
              · exact leaf (1/10) (1/5) 0 1 (249/250) box4
                  (by norm_num [box4] <;> linarith only [al]) (by norm_num [box4] <;> linarith only [split4]) (by norm_num [box4] <;> linarith only [split7]) (by norm_num [box4] <;> linarith only [split6]) (by norm_num [box4] <;> linarith only [jl]) (by norm_num [box4] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price4
            · rcases le_total g ((569/500):ℝ) with split10|split10
              · exact leaf (1/10) (1/5) 0 1 (199/200) box5
                  (by norm_num [box5] <;> linarith only [al]) (by norm_num [box5] <;> linarith only [split4]) (by norm_num [box5] <;> linarith only [split6]) (by norm_num [box5] <;> linarith only [split10]) (by norm_num [box5] <;> linarith only [jl]) (by norm_num [box5] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price5
              · exact leaf (1/10) (1/5) 0 1 (199/200) box6
                  (by norm_num [box6] <;> linarith only [al]) (by norm_num [box6] <;> linarith only [split4]) (by norm_num [box6] <;> linarith only [split10]) (by norm_num [box6] <;> linarith only [split5]) (by norm_num [box6] <;> linarith only [jl]) (by norm_num [box6] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price6
          · exact leaf (1/10) (1/5) 0 1 (993/1000) box7
              (by norm_num [box7] <;> linarith only [al]) (by norm_num [box7] <;> linarith only [split4]) (by norm_num [box7] <;> linarith only [split5]) (by norm_num [box7] <;> linarith only [split2]) (by norm_num [box7] <;> linarith only [jl]) (by norm_num [box7] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price7
        · rcases le_total g ((641/500):ℝ) with split11|split11
          · rcases le_total g ((497/500):ℝ) with split12|split12
            · exact leaf (1/5) 1 0 1 (111/125) box8
                (by norm_num [box8] <;> linarith only [split4]) (by norm_num [box8] <;> linarith only [split3]) (by norm_num [box8] <;> linarith only [gl]) (by norm_num [box8] <;> linarith only [split12]) (by norm_num [box8] <;> linarith only [jl]) (by norm_num [box8] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price8
            · exact leaf (1/5) 1 0 1 (437/500) box9
                (by norm_num [box9] <;> linarith only [split4]) (by norm_num [box9] <;> linarith only [split3]) (by norm_num [box9] <;> linarith only [split12]) (by norm_num [box9] <;> linarith only [split11]) (by norm_num [box9] <;> linarith only [jl]) (by norm_num [box9] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price9
          · exact leaf (1/5) 1 0 1 (17/20) box10
              (by norm_num [box10] <;> linarith only [split4]) (by norm_num [box10] <;> linarith only [split3]) (by norm_num [box10] <;> linarith only [split11]) (by norm_num [box10] <;> linarith only [split2]) (by norm_num [box10] <;> linarith only [jl]) (by norm_num [box10] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price10
      · rcases le_total g ((641/500):ℝ) with split13|split13
        · exact leaf 1 6 0 1 (163/1000) box11
            (by norm_num [box11] <;> linarith only [split3]) (by norm_num [box11] <;> linarith only [au]) (by norm_num [box11] <;> linarith only [gl]) (by norm_num [box11] <;> linarith only [split13]) (by norm_num [box11] <;> linarith only [jl]) (by norm_num [box11] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price11
        · exact leaf 1 6 0 1 (161/1000) box12
            (by norm_num [box12] <;> linarith only [split3]) (by norm_num [box12] <;> linarith only [au]) (by norm_num [box12] <;> linarith only [split13]) (by norm_num [box12] <;> linarith only [split2]) (by norm_num [box12] <;> linarith only [jl]) (by norm_num [box12] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price12
    · rcases le_total a (1:ℝ) with split14|split14
      · rcases le_total a ((11/20):ℝ) with split15|split15
        · exact leaf (1/10) (11/20) 0 1 (953/1000) box13
            (by norm_num [box13] <;> linarith only [al]) (by norm_num [box13] <;> linarith only [split15]) (by norm_num [box13] <;> linarith only [split2]) (by norm_num [box13] <;> linarith only [split1]) (by norm_num [box13] <;> linarith only [jl]) (by norm_num [box13] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price13
        · exact leaf (11/20) 1 0 1 (407/500) box14
            (by norm_num [box14] <;> linarith only [split15]) (by norm_num [box14] <;> linarith only [split14]) (by norm_num [box14] <;> linarith only [split2]) (by norm_num [box14] <;> linarith only [split1]) (by norm_num [box14] <;> linarith only [jl]) (by norm_num [box14] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price14
      · rcases le_total a (2:ℝ) with split16|split16
        · exact leaf 1 2 0 1 (463/1000) box15
            (by norm_num [box15] <;> linarith only [split14]) (by norm_num [box15] <;> linarith only [split16]) (by norm_num [box15] <;> linarith only [split2]) (by norm_num [box15] <;> linarith only [split1]) (by norm_num [box15] <;> linarith only [jl]) (by norm_num [box15] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price15
        · exact leaf 2 6 0 1 (79/500) box16
            (by norm_num [box16] <;> linarith only [split16]) (by norm_num [box16] <;> linarith only [au]) (by norm_num [box16] <;> linarith only [split2]) (by norm_num [box16] <;> linarith only [split1]) (by norm_num [box16] <;> linarith only [jl]) (by norm_num [box16] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price16
  · rcases le_total a ((61/20):ℝ) with split17|split17
    · rcases le_total g ((519/125):ℝ) with split18|split18
      · rcases le_total a (1:ℝ) with split19|split19
        · rcases le_total a ((11/20):ℝ) with split20|split20
          · exact leaf (1/10) (11/20) 0 1 (937/1000) box17
              (by norm_num [box17] <;> linarith only [al]) (by norm_num [box17] <;> linarith only [split20]) (by norm_num [box17] <;> linarith only [split1]) (by norm_num [box17] <;> linarith only [split18]) (by norm_num [box17] <;> linarith only [jl]) (by norm_num [box17] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price17
          · exact leaf (11/20) 1 0 1 (157/200) box18
              (by norm_num [box18] <;> linarith only [split20]) (by norm_num [box18] <;> linarith only [split19]) (by norm_num [box18] <;> linarith only [split1]) (by norm_num [box18] <;> linarith only [split18]) (by norm_num [box18] <;> linarith only [jl]) (by norm_num [box18] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price18
        · rcases le_total a (2:ℝ) with split21|split21
          · rcases le_total a ((3/2):ℝ) with split22|split22
            · exact leaf 1 (3/2) 0 1 (73/125) box19
                (by norm_num [box19] <;> linarith only [split19]) (by norm_num [box19] <;> linarith only [split22]) (by norm_num [box19] <;> linarith only [split1]) (by norm_num [box19] <;> linarith only [split18]) (by norm_num [box19] <;> linarith only [jl]) (by norm_num [box19] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price19
            · exact leaf (3/2) 2 0 1 (451/1000) box20
                (by norm_num [box20] <;> linarith only [split22]) (by norm_num [box20] <;> linarith only [split21]) (by norm_num [box20] <;> linarith only [split1]) (by norm_num [box20] <;> linarith only [split18]) (by norm_num [box20] <;> linarith only [jl]) (by norm_num [box20] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price20
          · exact leaf 2 (61/20) 0 1 (151/500) box21
              (by norm_num [box21] <;> linarith only [split21]) (by norm_num [box21] <;> linarith only [split17]) (by norm_num [box21] <;> linarith only [split1]) (by norm_num [box21] <;> linarith only [split18]) (by norm_num [box21] <;> linarith only [jl]) (by norm_num [box21] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price21
      · rcases le_total a (2:ℝ) with split23|split23
        · rcases le_total a ((21/20):ℝ) with split24|split24
          · rcases le_total a ((23/40):ℝ) with split25|split25
            · exact leaf (1/10) (23/40) 0 1 (229/250) box22
                (by norm_num [box22] <;> linarith only [al]) (by norm_num [box22] <;> linarith only [split25]) (by norm_num [box22] <;> linarith only [split18]) (by norm_num [box22] <;> linarith only [gu]) (by norm_num [box22] <;> linarith only [jl]) (by norm_num [box22] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price22
            · exact leaf (23/40) (21/20) 0 1 (739/1000) box23
                (by norm_num [box23] <;> linarith only [split25]) (by norm_num [box23] <;> linarith only [split24]) (by norm_num [box23] <;> linarith only [split18]) (by norm_num [box23] <;> linarith only [gu]) (by norm_num [box23] <;> linarith only [jl]) (by norm_num [box23] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price23
          · rcases le_total a ((61/40):ℝ) with split26|split26
            · exact leaf (21/20) (61/40) 0 1 (14/25) box24
                (by norm_num [box24] <;> linarith only [split24]) (by norm_num [box24] <;> linarith only [split26]) (by norm_num [box24] <;> linarith only [split18]) (by norm_num [box24] <;> linarith only [gu]) (by norm_num [box24] <;> linarith only [jl]) (by norm_num [box24] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price24
            · rcases le_total g ((2363/500):ℝ) with split27|split27
              · exact leaf (61/40) 2 0 1 (223/500) box25
                  (by norm_num [box25] <;> linarith only [split26]) (by norm_num [box25] <;> linarith only [split23]) (by norm_num [box25] <;> linarith only [split18]) (by norm_num [box25] <;> linarith only [split27]) (by norm_num [box25] <;> linarith only [jl]) (by norm_num [box25] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price25
              · rcases le_total a ((1763/1000):ℝ) with split28|split28
                · exact leaf (61/40) (1763/1000) 0 1 (247/500) box26
                    (by norm_num [box26] <;> linarith only [split26]) (by norm_num [box26] <;> linarith only [split28]) (by norm_num [box26] <;> linarith only [split27]) (by norm_num [box26] <;> linarith only [gu]) (by norm_num [box26] <;> linarith only [jl]) (by norm_num [box26] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price26
                · exact leaf (1763/1000) 2 0 1 (11/25) box27
                    (by norm_num [box27] <;> linarith only [split28]) (by norm_num [box27] <;> linarith only [split23]) (by norm_num [box27] <;> linarith only [split27]) (by norm_num [box27] <;> linarith only [gu]) (by norm_num [box27] <;> linarith only [jl]) (by norm_num [box27] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price27
        · exact leaf 2 (61/20) 0 1 (37/125) box28
            (by norm_num [box28] <;> linarith only [split23]) (by norm_num [box28] <;> linarith only [split17]) (by norm_num [box28] <;> linarith only [split18]) (by norm_num [box28] <;> linarith only [gu]) (by norm_num [box28] <;> linarith only [jl]) (by norm_num [box28] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price28
    · rcases le_total g ((519/125):ℝ) with split29|split29
      · exact leaf (61/20) 6 0 1 (31/200) box29
          (by norm_num [box29] <;> linarith only [split17]) (by norm_num [box29] <;> linarith only [au]) (by norm_num [box29] <;> linarith only [split1]) (by norm_num [box29] <;> linarith only [split29]) (by norm_num [box29] <;> linarith only [jl]) (by norm_num [box29] <;> linarith only [ju])
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price29
      · rcases le_total g ((2363/500):ℝ) with split30|split30
        · rcases le_total j ((2/5):ℝ) with split31|split31
          · exact leaf (61/20) 6 0 (2/5) (77/500) box30
              (by norm_num [box30] <;> linarith only [split17]) (by norm_num [box30] <;> linarith only [au]) (by norm_num [box30] <;> linarith only [split29]) (by norm_num [box30] <;> linarith only [split30]) (by norm_num [box30] <;> linarith only [jl]) (by norm_num [box30] <;> linarith only [split31])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price30
          · exact leaf (61/20) 6 (2/5) 1 (77/500) box31
              (by norm_num [box31] <;> linarith only [split17]) (by norm_num [box31] <;> linarith only [au]) (by norm_num [box31] <;> linarith only [split29]) (by norm_num [box31] <;> linarith only [split30]) (by norm_num [box31] <;> linarith only [split31]) (by norm_num [box31] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price31
        · rcases le_total j ((1/2):ℝ) with split32|split32
          · rcases le_total g ((5013/1000):ℝ) with split33|split33
            · exact leaf (61/20) 6 0 (1/2) (153/1000) box32
                (by norm_num [box32] <;> linarith only [split17]) (by norm_num [box32] <;> linarith only [au]) (by norm_num [box32] <;> linarith only [split30]) (by norm_num [box32] <;> linarith only [split33]) (by norm_num [box32] <;> linarith only [jl]) (by norm_num [box32] <;> linarith only [split32])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price32
            · exact leaf (61/20) 6 0 (1/2) (153/1000) box33
                (by norm_num [box33] <;> linarith only [split17]) (by norm_num [box33] <;> linarith only [au]) (by norm_num [box33] <;> linarith only [split33]) (by norm_num [box33] <;> linarith only [gu]) (by norm_num [box33] <;> linarith only [jl]) (by norm_num [box33] <;> linarith only [split32])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price33
          · rcases le_total a ((181/40):ℝ) with split34|split34
            · exact leaf (61/20) (181/40) (1/2) 1 (101/500) box34
                (by norm_num [box34] <;> linarith only [split17]) (by norm_num [box34] <;> linarith only [split34]) (by norm_num [box34] <;> linarith only [split30]) (by norm_num [box34] <;> linarith only [gu]) (by norm_num [box34] <;> linarith only [split32]) (by norm_num [box34] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price34
            · exact leaf (181/40) 6 (1/2) 1 (153/1000) box35
                (by norm_num [box35] <;> linarith only [split34]) (by norm_num [box35] <;> linarith only [au]) (by norm_num [box35] <;> linarith only [split30]) (by norm_num [box35] <;> linarith only [gu]) (by norm_num [box35] <;> linarith only [split32]) (by norm_num [box35] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) price35

end Borcea.ScaledDrift

namespace Borcea
open BorceaVariance
/-- Positive moderate reciprocal drift is excluded on the entire compact annulus from degree 5001. -/
theorem EndpointViolation.compact_moderate_hundredth_5000 {m : ℕ} (hm : 5000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False :=
  ScaledDrift.physical hm (by norm_num) (by exact_mod_cast hm) (by norm_num) (by norm_num)
    ScaledDrift.covers5000 v ζ hζ ha ha6 hlo hscale
end Borcea
