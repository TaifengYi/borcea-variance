import Borcea.EndpointMiddleScaledHybrid
import Borcea.EndpointMiddleScaledThreeThousandData

namespace Borcea.ScaledDrift
open BorceaVariance ThreeThousand
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option linter.unnecessarySeqFocus false

theorem covers3000 : AltCovers 3000 (547/1000) := by
  intro a X g j s al au gl gu jl ju
  let result := ∃ (b : Box) (A : ℚ), 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ (5/2)/(b.root:ℝ)≤(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ j≤(b.imag:ℝ) ∧
      a≤(A:ℝ) ∧ (DirectOK b ∨ AdjOK A b)
  change result
  have leaf (l A j₀ j₁ c : ℚ) (b : Box)
      (al' : (l:ℝ)≤a) (au' : a≤(A:ℝ)) (gl' : (b.lo:ℝ)≤g) (gu' : g≤(b.hi:ℝ))
      (jl' : (j₀:ℝ)≤j) (ju' : j≤(j₁:ℝ))
      (num : 0≤j₀ ∧ 0<b.root ∧ (5/2)/b.root≤b.lo)
      (gh : b.hi≤53/10) (ok : RootOK 3000 l A b.hi j₀ b.root c)
      (im : ImagOK l A j₁ b) (test : b.imag<j₀ ∨ DirectOK b ∨ AdjOK A b) : result := by
    have rt := root_from_stats s (n:=3000) rfl (by norm_num) al' au' gu' jl'
      (by exact_mod_cast num.1) (by exact_mod_cast num.2.1) ok
    have ij := imag_from_stats s b al' au' gu' ju' rt im
    rcases test with bad|good
    · have bad' : (b.imag:ℝ)<j₀ := by exact_mod_cast bad
      exact False.elim ((not_lt_of_ge (jl'.trans ij)) bad')
    exact ⟨b,A,by exact_mod_cast num.2.1,rt,by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr num.2.2),gl',gu',
      by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr gh),ij,au',good⟩
  rcases le_total g ((2923/1000):ℝ) with split1|split1
  · rcases le_total g ((347/200):ℝ) with split2|split2
    · rcases le_total a (1:ℝ) with split3|split3
      · rcases le_total a ((3/10):ℝ) with split4|split4
        · rcases le_total a ((1/5):ℝ) with split5|split5
          · rcases le_total g ((1141/1000):ℝ) with split6|split6
            · rcases le_total a ((3/20):ℝ) with split7|split7
              · rcases le_total g ((211/250):ℝ) with split8|split8
                · exact leaf (1/10) (3/20) 0 1 (997/1000) box1
                    (by norm_num [box1] <;> linarith only [al]) (by norm_num [box1] <;> linarith only [split7]) (by norm_num [box1] <;> linarith only [gl]) (by norm_num [box1] <;> linarith only [split8]) (by norm_num [box1] <;> linarith only [jl]) (by norm_num [box1] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price1))
                · exact leaf (1/10) (3/20) 0 1 (249/250) box2
                    (by norm_num [box2] <;> linarith only [al]) (by norm_num [box2] <;> linarith only [split7]) (by norm_num [box2] <;> linarith only [split8]) (by norm_num [box2] <;> linarith only [split6]) (by norm_num [box2] <;> linarith only [jl]) (by norm_num [box2] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price2))
              · rcases le_total g ((211/250):ℝ) with split9|split9
                · rcases le_total g ((87/125):ℝ) with split10|split10
                  · exact leaf (3/20) (1/5) 0 1 (249/250) box3
                      (by norm_num [box3] <;> linarith only [split7]) (by norm_num [box3] <;> linarith only [split5]) (by norm_num [box3] <;> linarith only [gl]) (by norm_num [box3] <;> linarith only [split10]) (by norm_num [box3] <;> linarith only [jl]) (by norm_num [box3] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price3))
                  · rcases le_total j ((1/2):ℝ) with split11|split11
                    · rcases le_total j ((1/4):ℝ) with split12|split12
                      · rcases le_total g ((77/100):ℝ) with split13|split13
                        · exact leaf (3/20) (1/5) 0 (1/4) (249/250) box4
                            (by norm_num [box4] <;> linarith only [split7]) (by norm_num [box4] <;> linarith only [split5]) (by norm_num [box4] <;> linarith only [split10]) (by norm_num [box4] <;> linarith only [split13]) (by norm_num [box4] <;> linarith only [jl]) (by norm_num [box4] <;> linarith only [split12])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price4))
                        · rcases le_total g ((807/1000):ℝ) with split14|split14
                          · exact leaf (3/20) (1/5) 0 (1/4) (249/250) box5
                              (by norm_num [box5] <;> linarith only [split7]) (by norm_num [box5] <;> linarith only [split5]) (by norm_num [box5] <;> linarith only [split13]) (by norm_num [box5] <;> linarith only [split14]) (by norm_num [box5] <;> linarith only [jl]) (by norm_num [box5] <;> linarith only [split12])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price5))
                          · exact leaf (3/20) (1/5) 0 (1/4) (249/250) box6
                              (by norm_num [box6] <;> linarith only [split7]) (by norm_num [box6] <;> linarith only [split5]) (by norm_num [box6] <;> linarith only [split14]) (by norm_num [box6] <;> linarith only [split9]) (by norm_num [box6] <;> linarith only [jl]) (by norm_num [box6] <;> linarith only [split12])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price6))
                      · exact leaf (3/20) (1/5) (1/4) (1/2) (249/250) box7
                          (by norm_num [box7] <;> linarith only [split7]) (by norm_num [box7] <;> linarith only [split5]) (by norm_num [box7] <;> linarith only [split10]) (by norm_num [box7] <;> linarith only [split9]) (by norm_num [box7] <;> linarith only [split12]) (by norm_num [box7] <;> linarith only [split11])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    · exact leaf (3/20) (1/5) (1/2) 1 (249/250) box8
                        (by norm_num [box8] <;> linarith only [split7]) (by norm_num [box8] <;> linarith only [split5]) (by norm_num [box8] <;> linarith only [split10]) (by norm_num [box8] <;> linarith only [split9]) (by norm_num [box8] <;> linarith only [split11]) (by norm_num [box8] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · rcases le_total j ((1/2):ℝ) with split15|split15
                  · rcases le_total j ((2/5):ℝ) with split16|split16
                    · rcases le_total g ((124/125):ℝ) with split17|split17
                      · rcases le_total g ((459/500):ℝ) with split18|split18
                        · exact leaf (3/20) (1/5) 0 (2/5) (199/200) box9
                            (by norm_num [box9] <;> linarith only [split7]) (by norm_num [box9] <;> linarith only [split5]) (by norm_num [box9] <;> linarith only [split9]) (by norm_num [box9] <;> linarith only [split18]) (by norm_num [box9] <;> linarith only [jl]) (by norm_num [box9] <;> linarith only [split16])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price9))
                        · exact leaf (3/20) (1/5) 0 (2/5) (199/200) box10
                            (by norm_num [box10] <;> linarith only [split7]) (by norm_num [box10] <;> linarith only [split5]) (by norm_num [box10] <;> linarith only [split18]) (by norm_num [box10] <;> linarith only [split17]) (by norm_num [box10] <;> linarith only [jl]) (by norm_num [box10] <;> linarith only [split16])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price10))
                      · exact leaf (3/20) (1/5) 0 (2/5) (497/500) box11
                          (by norm_num [box11] <;> linarith only [split7]) (by norm_num [box11] <;> linarith only [split5]) (by norm_num [box11] <;> linarith only [split17]) (by norm_num [box11] <;> linarith only [split6]) (by norm_num [box11] <;> linarith only [jl]) (by norm_num [box11] <;> linarith only [split16])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price11))
                    · exact leaf (3/20) (1/5) (2/5) (1/2) (497/500) box12
                        (by norm_num [box12] <;> linarith only [split7]) (by norm_num [box12] <;> linarith only [split5]) (by norm_num [box12] <;> linarith only [split9]) (by norm_num [box12] <;> linarith only [split6]) (by norm_num [box12] <;> linarith only [split16]) (by norm_num [box12] <;> linarith only [split15])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                  · exact leaf (3/20) (1/5) (1/2) 1 (497/500) box13
                      (by norm_num [box13] <;> linarith only [split7]) (by norm_num [box13] <;> linarith only [split5]) (by norm_num [box13] <;> linarith only [split9]) (by norm_num [box13] <;> linarith only [split6]) (by norm_num [box13] <;> linarith only [split15]) (by norm_num [box13] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            · exact leaf (1/10) (1/5) 0 1 (124/125) box14
                (by norm_num [box14] <;> linarith only [al]) (by norm_num [box14] <;> linarith only [split5]) (by norm_num [box14] <;> linarith only [split6]) (by norm_num [box14] <;> linarith only [split2]) (by norm_num [box14] <;> linarith only [jl]) (by norm_num [box14] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price14))
          · rcases le_total g ((1141/1000):ℝ) with split19|split19
            · rcases le_total g ((211/250):ℝ) with split20|split20
              · exact leaf (1/5) (3/10) 0 1 (993/1000) box15
                  (by norm_num [box15] <;> linarith only [split5]) (by norm_num [box15] <;> linarith only [split4]) (by norm_num [box15] <;> linarith only [gl]) (by norm_num [box15] <;> linarith only [split20]) (by norm_num [box15] <;> linarith only [jl]) (by norm_num [box15] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price15))
              · exact leaf (1/5) (3/10) 0 1 (991/1000) box16
                  (by norm_num [box16] <;> linarith only [split5]) (by norm_num [box16] <;> linarith only [split4]) (by norm_num [box16] <;> linarith only [split20]) (by norm_num [box16] <;> linarith only [split19]) (by norm_num [box16] <;> linarith only [jl]) (by norm_num [box16] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price16))
            · exact leaf (1/5) (3/10) 0 1 (493/500) box17
                (by norm_num [box17] <;> linarith only [split5]) (by norm_num [box17] <;> linarith only [split4]) (by norm_num [box17] <;> linarith only [split19]) (by norm_num [box17] <;> linarith only [split2]) (by norm_num [box17] <;> linarith only [jl]) (by norm_num [box17] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price17))
        · rcases le_total g ((1141/1000):ℝ) with split21|split21
          · rcases le_total g ((211/250):ℝ) with split22|split22
            · rcases le_total j ((1/2):ℝ) with split23|split23
              · rcases le_total j ((1/4):ℝ) with split24|split24
                · rcases le_total j ((23/100):ℝ) with split25|split25
                  · rcases le_total g ((87/125):ℝ) with split26|split26
                    · rcases le_total a ((13/20):ℝ) with split27|split27
                      · rcases le_total j ((23/200):ℝ) with split28|split28
                        · rcases le_total g ((621/1000):ℝ) with split29|split29
                          · exact leaf (3/10) (13/20) 0 (23/200) (49/50) box18
                              (by norm_num [box18] <;> linarith only [split4]) (by norm_num [box18] <;> linarith only [split27]) (by norm_num [box18] <;> linarith only [gl]) (by norm_num [box18] <;> linarith only [split29]) (by norm_num [box18] <;> linarith only [jl]) (by norm_num [box18] <;> linarith only [split28])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price18))
                          · exact leaf (3/10) (13/20) 0 (23/200) (977/1000) box19
                              (by norm_num [box19] <;> linarith only [split4]) (by norm_num [box19] <;> linarith only [split27]) (by norm_num [box19] <;> linarith only [split29]) (by norm_num [box19] <;> linarith only [split26]) (by norm_num [box19] <;> linarith only [jl]) (by norm_num [box19] <;> linarith only [split28])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price19))
                        · exact leaf (3/10) (13/20) (23/200) (23/100) (977/1000) box20
                            (by norm_num [box20] <;> linarith only [split4]) (by norm_num [box20] <;> linarith only [split27]) (by norm_num [box20] <;> linarith only [gl]) (by norm_num [box20] <;> linarith only [split26]) (by norm_num [box20] <;> linarith only [split28]) (by norm_num [box20] <;> linarith only [split25])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                      · exact leaf (13/20) 1 0 (23/100) (893/1000) box21
                          (by norm_num [box21] <;> linarith only [split27]) (by norm_num [box21] <;> linarith only [split3]) (by norm_num [box21] <;> linarith only [gl]) (by norm_num [box21] <;> linarith only [split26]) (by norm_num [box21] <;> linarith only [jl]) (by norm_num [box21] <;> linarith only [split25])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price21))
                    · exact leaf (3/10) 1 0 (23/100) (883/1000) box22
                        (by norm_num [box22] <;> linarith only [split4]) (by norm_num [box22] <;> linarith only [split3]) (by norm_num [box22] <;> linarith only [split26]) (by norm_num [box22] <;> linarith only [split22]) (by norm_num [box22] <;> linarith only [jl]) (by norm_num [box22] <;> linarith only [split25])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price22))
                  · exact leaf (3/10) 1 (23/100) (1/4) (883/1000) box23
                      (by norm_num [box23] <;> linarith only [split4]) (by norm_num [box23] <;> linarith only [split3]) (by norm_num [box23] <;> linarith only [gl]) (by norm_num [box23] <;> linarith only [split22]) (by norm_num [box23] <;> linarith only [split25]) (by norm_num [box23] <;> linarith only [split24])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf (3/10) 1 (1/4) (1/2) (883/1000) box24
                    (by norm_num [box24] <;> linarith only [split4]) (by norm_num [box24] <;> linarith only [split3]) (by norm_num [box24] <;> linarith only [gl]) (by norm_num [box24] <;> linarith only [split22]) (by norm_num [box24] <;> linarith only [split24]) (by norm_num [box24] <;> linarith only [split23])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf (3/10) 1 (1/2) 1 (883/1000) box25
                  (by norm_num [box25] <;> linarith only [split4]) (by norm_num [box25] <;> linarith only [split3]) (by norm_num [box25] <;> linarith only [gl]) (by norm_num [box25] <;> linarith only [split22]) (by norm_num [box25] <;> linarith only [split23]) (by norm_num [box25] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            · exact leaf (3/10) 1 0 1 (173/200) box26
                (by norm_num [box26] <;> linarith only [split4]) (by norm_num [box26] <;> linarith only [split3]) (by norm_num [box26] <;> linarith only [split22]) (by norm_num [box26] <;> linarith only [split21]) (by norm_num [box26] <;> linarith only [jl]) (by norm_num [box26] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price26))
          · exact leaf (3/10) 1 0 1 (837/1000) box27
              (by norm_num [box27] <;> linarith only [split4]) (by norm_num [box27] <;> linarith only [split3]) (by norm_num [box27] <;> linarith only [split21]) (by norm_num [box27] <;> linarith only [split2]) (by norm_num [box27] <;> linarith only [jl]) (by norm_num [box27] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price27))
      · rcases le_total a (2:ℝ) with split30|split30
        · rcases le_total g ((1141/1000):ℝ) with split31|split31
          · rcases le_total g ((211/250):ℝ) with split32|split32
            · rcases le_total j ((1/2):ℝ) with split33|split33
              · rcases le_total j ((1/4):ℝ) with split34|split34
                · rcases le_total j ((1/8):ℝ) with split35|split35
                  · rcases le_total g ((87/125):ℝ) with split36|split36
                    · exact leaf 1 2 0 (1/8) (487/1000) box28
                        (by norm_num [box28] <;> linarith only [split3]) (by norm_num [box28] <;> linarith only [split30]) (by norm_num [box28] <;> linarith only [gl]) (by norm_num [box28] <;> linarith only [split36]) (by norm_num [box28] <;> linarith only [jl]) (by norm_num [box28] <;> linarith only [split35])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price28))
                    · exact leaf 1 2 0 (1/8) (97/200) box29
                        (by norm_num [box29] <;> linarith only [split3]) (by norm_num [box29] <;> linarith only [split30]) (by norm_num [box29] <;> linarith only [split36]) (by norm_num [box29] <;> linarith only [split32]) (by norm_num [box29] <;> linarith only [jl]) (by norm_num [box29] <;> linarith only [split35])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price29))
                  · exact leaf 1 2 (1/8) (1/4) (97/200) box30
                      (by norm_num [box30] <;> linarith only [split3]) (by norm_num [box30] <;> linarith only [split30]) (by norm_num [box30] <;> linarith only [gl]) (by norm_num [box30] <;> linarith only [split32]) (by norm_num [box30] <;> linarith only [split35]) (by norm_num [box30] <;> linarith only [split34])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf 1 2 (1/4) (1/2) (97/200) box31
                    (by norm_num [box31] <;> linarith only [split3]) (by norm_num [box31] <;> linarith only [split30]) (by norm_num [box31] <;> linarith only [gl]) (by norm_num [box31] <;> linarith only [split32]) (by norm_num [box31] <;> linarith only [split34]) (by norm_num [box31] <;> linarith only [split33])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf 1 2 (1/2) 1 (97/200) box32
                  (by norm_num [box32] <;> linarith only [split3]) (by norm_num [box32] <;> linarith only [split30]) (by norm_num [box32] <;> linarith only [gl]) (by norm_num [box32] <;> linarith only [split32]) (by norm_num [box32] <;> linarith only [split33]) (by norm_num [box32] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            · exact leaf 1 2 0 1 (12/25) box33
                (by norm_num [box33] <;> linarith only [split3]) (by norm_num [box33] <;> linarith only [split30]) (by norm_num [box33] <;> linarith only [split32]) (by norm_num [box33] <;> linarith only [split31]) (by norm_num [box33] <;> linarith only [jl]) (by norm_num [box33] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price33))
          · exact leaf 1 2 0 1 (471/1000) box34
              (by norm_num [box34] <;> linarith only [split3]) (by norm_num [box34] <;> linarith only [split30]) (by norm_num [box34] <;> linarith only [split31]) (by norm_num [box34] <;> linarith only [split2]) (by norm_num [box34] <;> linarith only [jl]) (by norm_num [box34] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price34))
        · rcases le_total g ((1141/1000):ℝ) with split37|split37
          · rcases le_total g ((211/250):ℝ) with split38|split38
            · exact leaf 2 6 0 1 (163/1000) box35
                (by norm_num [box35] <;> linarith only [split30]) (by norm_num [box35] <;> linarith only [au]) (by norm_num [box35] <;> linarith only [gl]) (by norm_num [box35] <;> linarith only [split38]) (by norm_num [box35] <;> linarith only [jl]) (by norm_num [box35] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price35))
            · exact leaf 2 6 0 1 (81/500) box36
                (by norm_num [box36] <;> linarith only [split30]) (by norm_num [box36] <;> linarith only [au]) (by norm_num [box36] <;> linarith only [split38]) (by norm_num [box36] <;> linarith only [split37]) (by norm_num [box36] <;> linarith only [jl]) (by norm_num [box36] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price36))
          · exact leaf 2 6 0 1 (4/25) box37
              (by norm_num [box37] <;> linarith only [split30]) (by norm_num [box37] <;> linarith only [au]) (by norm_num [box37] <;> linarith only [split37]) (by norm_num [box37] <;> linarith only [split2]) (by norm_num [box37] <;> linarith only [jl]) (by norm_num [box37] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price37))
    · rcases le_total g ((2329/1000):ℝ) with split39|split39
      · rcases le_total g ((254/125):ℝ) with split40|split40
        · rcases le_total a (1:ℝ) with split41|split41
          · rcases le_total a ((3/10):ℝ) with split42|split42
            · exact leaf (1/10) (3/10) 0 1 (123/125) box38
                (by norm_num [box38] <;> linarith only [al]) (by norm_num [box38] <;> linarith only [split42]) (by norm_num [box38] <;> linarith only [split2]) (by norm_num [box38] <;> linarith only [split40]) (by norm_num [box38] <;> linarith only [jl]) (by norm_num [box38] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price38))
            · exact leaf (3/10) 1 0 1 (33/40) box39
                (by norm_num [box39] <;> linarith only [split42]) (by norm_num [box39] <;> linarith only [split41]) (by norm_num [box39] <;> linarith only [split2]) (by norm_num [box39] <;> linarith only [split40]) (by norm_num [box39] <;> linarith only [jl]) (by norm_num [box39] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price39))
          · rcases le_total a (2:ℝ) with split43|split43
            · exact leaf 1 2 0 1 (467/1000) box40
                (by norm_num [box40] <;> linarith only [split41]) (by norm_num [box40] <;> linarith only [split43]) (by norm_num [box40] <;> linarith only [split2]) (by norm_num [box40] <;> linarith only [split40]) (by norm_num [box40] <;> linarith only [jl]) (by norm_num [box40] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price40))
            · exact leaf 2 6 0 1 (159/1000) box41
                (by norm_num [box41] <;> linarith only [split43]) (by norm_num [box41] <;> linarith only [au]) (by norm_num [box41] <;> linarith only [split2]) (by norm_num [box41] <;> linarith only [split40]) (by norm_num [box41] <;> linarith only [jl]) (by norm_num [box41] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price41))
        · rcases le_total a (1:ℝ) with split44|split44
          · rcases le_total a ((2/5):ℝ) with split45|split45
            · exact leaf (1/10) (2/5) 0 1 (243/250) box42
                (by norm_num [box42] <;> linarith only [al]) (by norm_num [box42] <;> linarith only [split45]) (by norm_num [box42] <;> linarith only [split40]) (by norm_num [box42] <;> linarith only [split39]) (by norm_num [box42] <;> linarith only [jl]) (by norm_num [box42] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price42))
            · exact leaf (2/5) 1 0 1 (813/1000) box43
                (by norm_num [box43] <;> linarith only [split45]) (by norm_num [box43] <;> linarith only [split44]) (by norm_num [box43] <;> linarith only [split40]) (by norm_num [box43] <;> linarith only [split39]) (by norm_num [box43] <;> linarith only [jl]) (by norm_num [box43] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price43))
          · rcases le_total a (2:ℝ) with split46|split46
            · exact leaf 1 2 0 1 (463/1000) box44
                (by norm_num [box44] <;> linarith only [split44]) (by norm_num [box44] <;> linarith only [split46]) (by norm_num [box44] <;> linarith only [split40]) (by norm_num [box44] <;> linarith only [split39]) (by norm_num [box44] <;> linarith only [jl]) (by norm_num [box44] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price44))
            · exact leaf 2 6 0 1 (79/500) box45
                (by norm_num [box45] <;> linarith only [split46]) (by norm_num [box45] <;> linarith only [au]) (by norm_num [box45] <;> linarith only [split40]) (by norm_num [box45] <;> linarith only [split39]) (by norm_num [box45] <;> linarith only [jl]) (by norm_num [box45] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price45))
      · rcases le_total g ((1313/500):ℝ) with split47|split47
        · rcases le_total a (2:ℝ) with split48|split48
          · rcases le_total a (1:ℝ) with split49|split49
            · rcases le_total a ((2/5):ℝ) with split50|split50
              · exact leaf (1/10) (2/5) 0 1 (969/1000) box46
                  (by norm_num [box46] <;> linarith only [al]) (by norm_num [box46] <;> linarith only [split50]) (by norm_num [box46] <;> linarith only [split39]) (by norm_num [box46] <;> linarith only [split47]) (by norm_num [box46] <;> linarith only [jl]) (by norm_num [box46] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price46))
              · exact leaf (2/5) 1 0 1 (803/1000) box47
                  (by norm_num [box47] <;> linarith only [split50]) (by norm_num [box47] <;> linarith only [split49]) (by norm_num [box47] <;> linarith only [split39]) (by norm_num [box47] <;> linarith only [split47]) (by norm_num [box47] <;> linarith only [jl]) (by norm_num [box47] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price47))
            · exact leaf 1 2 0 1 (459/1000) box48
                (by norm_num [box48] <;> linarith only [split49]) (by norm_num [box48] <;> linarith only [split48]) (by norm_num [box48] <;> linarith only [split39]) (by norm_num [box48] <;> linarith only [split47]) (by norm_num [box48] <;> linarith only [jl]) (by norm_num [box48] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price48))
          · exact leaf 2 6 0 1 (157/1000) box49
              (by norm_num [box49] <;> linarith only [split48]) (by norm_num [box49] <;> linarith only [au]) (by norm_num [box49] <;> linarith only [split39]) (by norm_num [box49] <;> linarith only [split47]) (by norm_num [box49] <;> linarith only [jl]) (by norm_num [box49] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price49))
        · rcases le_total a (2:ℝ) with split51|split51
          · rcases le_total a (1:ℝ) with split52|split52
            · rcases le_total a ((2/5):ℝ) with split53|split53
              · exact leaf (1/10) (2/5) 0 1 (483/500) box50
                  (by norm_num [box50] <;> linarith only [al]) (by norm_num [box50] <;> linarith only [split53]) (by norm_num [box50] <;> linarith only [split47]) (by norm_num [box50] <;> linarith only [split1]) (by norm_num [box50] <;> linarith only [jl]) (by norm_num [box50] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price50))
              · exact leaf (2/5) 1 0 1 (397/500) box51
                  (by norm_num [box51] <;> linarith only [split53]) (by norm_num [box51] <;> linarith only [split52]) (by norm_num [box51] <;> linarith only [split47]) (by norm_num [box51] <;> linarith only [split1]) (by norm_num [box51] <;> linarith only [jl]) (by norm_num [box51] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price51))
            · exact leaf 1 2 0 1 (91/200) box52
                (by norm_num [box52] <;> linarith only [split52]) (by norm_num [box52] <;> linarith only [split51]) (by norm_num [box52] <;> linarith only [split47]) (by norm_num [box52] <;> linarith only [split1]) (by norm_num [box52] <;> linarith only [jl]) (by norm_num [box52] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price52))
          · rcases le_total a (4:ℝ) with split54|split54
            · exact leaf 2 4 0 1 (233/1000) box53
                (by norm_num [box53] <;> linarith only [split51]) (by norm_num [box53] <;> linarith only [split54]) (by norm_num [box53] <;> linarith only [split47]) (by norm_num [box53] <;> linarith only [split1]) (by norm_num [box53] <;> linarith only [jl]) (by norm_num [box53] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price53))
            · exact leaf 4 6 0 1 (39/250) box54
                (by norm_num [box54] <;> linarith only [split54]) (by norm_num [box54] <;> linarith only [au]) (by norm_num [box54] <;> linarith only [split47]) (by norm_num [box54] <;> linarith only [split1]) (by norm_num [box54] <;> linarith only [jl]) (by norm_num [box54] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price54))
  · rcases le_total g ((4111/1000):ℝ) with split55|split55
    · rcases le_total g ((3517/1000):ℝ) with split56|split56
      · rcases le_total a (3:ℝ) with split57|split57
        · rcases le_total a ((31/20):ℝ) with split58|split58
          · rcases le_total a ((33/40):ℝ) with split59|split59
            · exact leaf (1/10) (33/40) 0 1 (849/1000) box55
                (by norm_num [box55] <;> linarith only [al]) (by norm_num [box55] <;> linarith only [split59]) (by norm_num [box55] <;> linarith only [split1]) (by norm_num [box55] <;> linarith only [split56]) (by norm_num [box55] <;> linarith only [jl]) (by norm_num [box55] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price55))
            · exact leaf (33/40) (31/20) 0 1 (281/500) box56
                (by norm_num [box56] <;> linarith only [split59]) (by norm_num [box56] <;> linarith only [split58]) (by norm_num [box56] <;> linarith only [split1]) (by norm_num [box56] <;> linarith only [split56]) (by norm_num [box56] <;> linarith only [jl]) (by norm_num [box56] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price56))
          · rcases le_total a (2:ℝ) with split60|split60
            · exact leaf (31/20) 2 0 1 (447/1000) box57
                (by norm_num [box57] <;> linarith only [split58]) (by norm_num [box57] <;> linarith only [split60]) (by norm_num [box57] <;> linarith only [split1]) (by norm_num [box57] <;> linarith only [split56]) (by norm_num [box57] <;> linarith only [jl]) (by norm_num [box57] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price57))
            · exact leaf 2 3 0 1 (61/200) box58
                (by norm_num [box58] <;> linarith only [split60]) (by norm_num [box58] <;> linarith only [split57]) (by norm_num [box58] <;> linarith only [split1]) (by norm_num [box58] <;> linarith only [split56]) (by norm_num [box58] <;> linarith only [jl]) (by norm_num [box58] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price58))
        · rcases le_total a ((9/2):ℝ) with split61|split61
          · exact leaf 3 (9/2) 0 1 (41/200) box59
              (by norm_num [box59] <;> linarith only [split57]) (by norm_num [box59] <;> linarith only [split61]) (by norm_num [box59] <;> linarith only [split1]) (by norm_num [box59] <;> linarith only [split56]) (by norm_num [box59] <;> linarith only [jl]) (by norm_num [box59] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price59))
          · rcases le_total j ((1/4):ℝ) with split62|split62
            · exact leaf (9/2) 6 0 (1/4) (77/500) box60
                (by norm_num [box60] <;> linarith only [split61]) (by norm_num [box60] <;> linarith only [au]) (by norm_num [box60] <;> linarith only [split1]) (by norm_num [box60] <;> linarith only [split56]) (by norm_num [box60] <;> linarith only [jl]) (by norm_num [box60] <;> linarith only [split62])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price60))
            · exact leaf (9/2) 6 (1/4) 1 (77/500) box61
                (by norm_num [box61] <;> linarith only [split61]) (by norm_num [box61] <;> linarith only [au]) (by norm_num [box61] <;> linarith only [split1]) (by norm_num [box61] <;> linarith only [split56]) (by norm_num [box61] <;> linarith only [split62]) (by norm_num [box61] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price61))
      · rcases le_total a (2:ℝ) with split63|split63
        · rcases le_total a ((21/20):ℝ) with split64|split64
          · rcases le_total a ((23/40):ℝ) with split65|split65
            · exact leaf (1/10) (23/40) 0 1 (229/250) box62
                (by norm_num [box62] <;> linarith only [al]) (by norm_num [box62] <;> linarith only [split65]) (by norm_num [box62] <;> linarith only [split56]) (by norm_num [box62] <;> linarith only [split55]) (by norm_num [box62] <;> linarith only [jl]) (by norm_num [box62] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price62))
            · exact leaf (23/40) (21/20) 0 1 (739/1000) box63
                (by norm_num [box63] <;> linarith only [split65]) (by norm_num [box63] <;> linarith only [split64]) (by norm_num [box63] <;> linarith only [split56]) (by norm_num [box63] <;> linarith only [split55]) (by norm_num [box63] <;> linarith only [jl]) (by norm_num [box63] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price63))
          · rcases le_total a ((61/40):ℝ) with split66|split66
            · exact leaf (21/20) (61/40) 0 1 (14/25) box64
                (by norm_num [box64] <;> linarith only [split64]) (by norm_num [box64] <;> linarith only [split66]) (by norm_num [box64] <;> linarith only [split56]) (by norm_num [box64] <;> linarith only [split55]) (by norm_num [box64] <;> linarith only [jl]) (by norm_num [box64] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price64))
            · rcases le_total g ((1907/500):ℝ) with split67|split67
              · rcases le_total a ((1763/1000):ℝ) with split68|split68
                · exact leaf (61/40) (1763/1000) 0 1 (249/500) box65
                    (by norm_num [box65] <;> linarith only [split66]) (by norm_num [box65] <;> linarith only [split68]) (by norm_num [box65] <;> linarith only [split56]) (by norm_num [box65] <;> linarith only [split67]) (by norm_num [box65] <;> linarith only [jl]) (by norm_num [box65] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price65))
                · exact leaf (1763/1000) 2 0 1 (111/250) box66
                    (by norm_num [box66] <;> linarith only [split68]) (by norm_num [box66] <;> linarith only [split63]) (by norm_num [box66] <;> linarith only [split56]) (by norm_num [box66] <;> linarith only [split67]) (by norm_num [box66] <;> linarith only [jl]) (by norm_num [box66] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price66))
              · rcases le_total a ((1763/1000):ℝ) with split69|split69
                · exact leaf (61/40) (1763/1000) 0 1 (493/1000) box67
                    (by norm_num [box67] <;> linarith only [split66]) (by norm_num [box67] <;> linarith only [split69]) (by norm_num [box67] <;> linarith only [split67]) (by norm_num [box67] <;> linarith only [split55]) (by norm_num [box67] <;> linarith only [jl]) (by norm_num [box67] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price67))
                · rcases le_total g ((3963/1000):ℝ) with split70|split70
                  · exact leaf (1763/1000) 2 0 1 (221/500) box68
                      (by norm_num [box68] <;> linarith only [split69]) (by norm_num [box68] <;> linarith only [split63]) (by norm_num [box68] <;> linarith only [split67]) (by norm_num [box68] <;> linarith only [split70]) (by norm_num [box68] <;> linarith only [jl]) (by norm_num [box68] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price68))
                  · exact leaf (1763/1000) 2 0 1 (11/25) box69
                      (by norm_num [box69] <;> linarith only [split69]) (by norm_num [box69] <;> linarith only [split63]) (by norm_num [box69] <;> linarith only [split70]) (by norm_num [box69] <;> linarith only [split55]) (by norm_num [box69] <;> linarith only [jl]) (by norm_num [box69] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price69))
        · rcases le_total a (4:ℝ) with split71|split71
          · rcases le_total a (3:ℝ) with split72|split72
            · exact leaf 2 3 0 1 (301/1000) box70
                (by norm_num [box70] <;> linarith only [split63]) (by norm_num [box70] <;> linarith only [split72]) (by norm_num [box70] <;> linarith only [split56]) (by norm_num [box70] <;> linarith only [split55]) (by norm_num [box70] <;> linarith only [jl]) (by norm_num [box70] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price70))
            · exact leaf 3 4 0 1 (227/1000) box71
                (by norm_num [box71] <;> linarith only [split72]) (by norm_num [box71] <;> linarith only [split71]) (by norm_num [box71] <;> linarith only [split56]) (by norm_num [box71] <;> linarith only [split55]) (by norm_num [box71] <;> linarith only [jl]) (by norm_num [box71] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price71))
          · rcases le_total g ((1907/500):ℝ) with split73|split73
            · rcases le_total j ((2/5):ℝ) with split74|split74
              · exact leaf 4 6 0 (2/5) (153/1000) box72
                  (by norm_num [box72] <;> linarith only [split71]) (by norm_num [box72] <;> linarith only [au]) (by norm_num [box72] <;> linarith only [split56]) (by norm_num [box72] <;> linarith only [split73]) (by norm_num [box72] <;> linarith only [jl]) (by norm_num [box72] <;> linarith only [split74])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price72))
              · exact leaf 4 6 (2/5) 1 (153/1000) box73
                  (by norm_num [box73] <;> linarith only [split71]) (by norm_num [box73] <;> linarith only [au]) (by norm_num [box73] <;> linarith only [split56]) (by norm_num [box73] <;> linarith only [split73]) (by norm_num [box73] <;> linarith only [split74]) (by norm_num [box73] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price73))
            · rcases le_total j ((2/5):ℝ) with split75|split75
              · exact leaf 4 6 0 (2/5) (153/1000) box74
                  (by norm_num [box74] <;> linarith only [split71]) (by norm_num [box74] <;> linarith only [au]) (by norm_num [box74] <;> linarith only [split73]) (by norm_num [box74] <;> linarith only [split55]) (by norm_num [box74] <;> linarith only [jl]) (by norm_num [box74] <;> linarith only [split75])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price74))
              · rcases le_total a (5:ℝ) with split76|split76
                · exact leaf 4 5 (2/5) 1 (183/1000) box75
                    (by norm_num [box75] <;> linarith only [split71]) (by norm_num [box75] <;> linarith only [split76]) (by norm_num [box75] <;> linarith only [split73]) (by norm_num [box75] <;> linarith only [split55]) (by norm_num [box75] <;> linarith only [split75]) (by norm_num [box75] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price75))
                · exact leaf 5 6 (2/5) 1 (153/1000) box76
                    (by norm_num [box76] <;> linarith only [split76]) (by norm_num [box76] <;> linarith only [au]) (by norm_num [box76] <;> linarith only [split73]) (by norm_num [box76] <;> linarith only [split55]) (by norm_num [box76] <;> linarith only [split75]) (by norm_num [box76] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price76))
    · rcases le_total a (2:ℝ) with split77|split77
      · rcases le_total g ((2353/500):ℝ) with split78|split78
        · rcases le_total a ((21/20):ℝ) with split79|split79
          · rcases le_total a ((23/40):ℝ) with split80|split80
            · exact leaf (1/10) (23/40) 0 1 (453/500) box77
                (by norm_num [box77] <;> linarith only [al]) (by norm_num [box77] <;> linarith only [split80]) (by norm_num [box77] <;> linarith only [split55]) (by norm_num [box77] <;> linarith only [split78]) (by norm_num [box77] <;> linarith only [jl]) (by norm_num [box77] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price77))
            · exact leaf (23/40) (21/20) 0 1 (29/40) box78
                (by norm_num [box78] <;> linarith only [split80]) (by norm_num [box78] <;> linarith only [split79]) (by norm_num [box78] <;> linarith only [split55]) (by norm_num [box78] <;> linarith only [split78]) (by norm_num [box78] <;> linarith only [jl]) (by norm_num [box78] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price78))
          · rcases le_total a ((61/40):ℝ) with split81|split81
            · exact leaf (21/20) (61/40) 0 1 (11/20) box79
                (by norm_num [box79] <;> linarith only [split79]) (by norm_num [box79] <;> linarith only [split81]) (by norm_num [box79] <;> linarith only [split55]) (by norm_num [box79] <;> linarith only [split78]) (by norm_num [box79] <;> linarith only [jl]) (by norm_num [box79] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price79))
            · rcases le_total g ((4409/1000):ℝ) with split82|split82
              · rcases le_total g ((213/50):ℝ) with split83|split83
                · exact leaf (61/40) 2 0 1 (439/1000) box80
                    (by norm_num [box80] <;> linarith only [split81]) (by norm_num [box80] <;> linarith only [split77]) (by norm_num [box80] <;> linarith only [split55]) (by norm_num [box80] <;> linarith only [split83]) (by norm_num [box80] <;> linarith only [jl]) (by norm_num [box80] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price80))
                · exact leaf (61/40) 2 0 1 (437/1000) box81
                    (by norm_num [box81] <;> linarith only [split81]) (by norm_num [box81] <;> linarith only [split77]) (by norm_num [box81] <;> linarith only [split83]) (by norm_num [box81] <;> linarith only [split82]) (by norm_num [box81] <;> linarith only [jl]) (by norm_num [box81] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price81))
              · exact leaf (61/40) 2 0 1 (217/500) box82
                  (by norm_num [box82] <;> linarith only [split81]) (by norm_num [box82] <;> linarith only [split77]) (by norm_num [box82] <;> linarith only [split82]) (by norm_num [box82] <;> linarith only [split78]) (by norm_num [box82] <;> linarith only [jl]) (by norm_num [box82] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price82))
        · exact leaf (1/10) 2 0 1 (427/1000) box83
            (by norm_num [box83] <;> linarith only [al]) (by norm_num [box83] <;> linarith only [split77]) (by norm_num [box83] <;> linarith only [split78]) (by norm_num [box83] <;> linarith only [gu]) (by norm_num [box83] <;> linarith only [jl]) (by norm_num [box83] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price83))
      · rcases le_total g ((2353/500):ℝ) with split84|split84
        · rcases le_total a (3:ℝ) with split85|split85
          · exact leaf 2 3 0 1 (297/1000) box84
              (by norm_num [box84] <;> linarith only [split77]) (by norm_num [box84] <;> linarith only [split85]) (by norm_num [box84] <;> linarith only [split55]) (by norm_num [box84] <;> linarith only [split84]) (by norm_num [box84] <;> linarith only [jl]) (by norm_num [box84] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price84))
          · rcases le_total g ((4409/1000):ℝ) with split86|split86
            · rcases le_total j ((2/5):ℝ) with split87|split87
              · exact leaf 3 6 0 (2/5) (19/125) box85
                  (by norm_num [box85] <;> linarith only [split85]) (by norm_num [box85] <;> linarith only [au]) (by norm_num [box85] <;> linarith only [split55]) (by norm_num [box85] <;> linarith only [split86]) (by norm_num [box85] <;> linarith only [jl]) (by norm_num [box85] <;> linarith only [split87])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price85))
              · rcases le_total a ((9/2):ℝ) with split88|split88
                · exact leaf 3 (9/2) (2/5) 1 (201/1000) box86
                    (by norm_num [box86] <;> linarith only [split85]) (by norm_num [box86] <;> linarith only [split88]) (by norm_num [box86] <;> linarith only [split55]) (by norm_num [box86] <;> linarith only [split86]) (by norm_num [box86] <;> linarith only [split87]) (by norm_num [box86] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price86))
                · exact leaf (9/2) 6 (2/5) 1 (19/125) box87
                    (by norm_num [box87] <;> linarith only [split88]) (by norm_num [box87] <;> linarith only [au]) (by norm_num [box87] <;> linarith only [split55]) (by norm_num [box87] <;> linarith only [split86]) (by norm_num [box87] <;> linarith only [split87]) (by norm_num [box87] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price87))
            · exact leaf 3 6 0 1 (151/1000) box88
                (by norm_num [box88] <;> linarith only [split85]) (by norm_num [box88] <;> linarith only [au]) (by norm_num [box88] <;> linarith only [split86]) (by norm_num [box88] <;> linarith only [split84]) (by norm_num [box88] <;> linarith only [jl]) (by norm_num [box88] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price88))
        · exact leaf 2 6 0 1 (149/1000) box89
            (by norm_num [box89] <;> linarith only [split77]) (by norm_num [box89] <;> linarith only [au]) (by norm_num [box89] <;> linarith only [split84]) (by norm_num [box89] <;> linarith only [gu]) (by norm_num [box89] <;> linarith only [jl]) (by norm_num [box89] <;> linarith only [ju])
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price89))

end Borcea.ScaledDrift

namespace Borcea
open BorceaVariance
theorem EndpointViolation.compact_moderate_hundredth_3000 {m : ℕ} (hm : 3000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False :=
  ScaledDrift.alt_physical hm (by norm_num) (by exact_mod_cast hm) (by norm_num) (by norm_num)
    ScaledDrift.covers3000 v ζ hζ ha ha6 hlo hscale
end Borcea

