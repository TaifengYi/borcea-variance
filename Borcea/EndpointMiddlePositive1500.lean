import Borcea.EndpointMiddleScaled1500Hybrid
import Borcea.EndpointMiddleScaled1500Data

namespace Borcea.ScaledDrift
open BorceaVariance FifteenHundred
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option linter.unnecessarySeqFocus false

theorem covers1500 : Covers1500 1500 (387/1000) := by
  intro a X g j s vv al au gl gu jl ju
  let result := ∃ (b : Box) (l A : ℚ), 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ (5/2)/(b.root:ℝ)≤(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ j≤(b.imag:ℝ) ∧
      0≤(l:ℝ) ∧ (l:ℝ)≤a ∧ a≤(A:ℝ) ∧ (DirectInterior b ∨ AdjInterior l A b)
  change result
  have leaf (l A j₀ j₁ c : ℚ) (b : Box)
      (al' : (l:ℝ)≤a) (au' : a≤(A:ℝ)) (gl' : (b.lo:ℝ)≤g) (gu' : g≤(b.hi:ℝ))
      (jl' : (j₀:ℝ)≤j) (ju' : j≤(j₁:ℝ))
      (num : 0≤j₀ ∧ 0≤l ∧ 0<b.root ∧ (5/2)/b.root≤b.lo)
      (gh : b.hi≤53/10) (ok : RootOK 1500 l A b.hi j₀ b.root c ∨ VariableOK 1500 l A b.hi b.root)
      (im : ImagOK l A j₁ b) (test : b.imag<j₀ ∨ DirectInterior b ∨ AdjInterior l A b) : result := by
    have rt : (b.root:ℝ)≤X := by
      rcases ok with h|h
      · exact root_from_stats s (n:=1500) rfl (by norm_num) al' au' gu' jl' (by exact_mod_cast num.1) (by exact_mod_cast num.2.2.1) h
      · exact variable_root s vv (n:=1500) rfl al' au' gu' h
    have ij := imag_from_stats s b al' au' gu' ju' rt im
    rcases test with bad|good
    · have bad' : (b.imag:ℝ)<j₀ := by exact_mod_cast bad
      exact False.elim ((not_lt_of_ge (jl'.trans ij)) bad')
    exact ⟨b,l,A,by exact_mod_cast num.2.2.1,rt,by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr num.2.2.2),gl',gu',
      by simpa only [Rat.cast_div,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr gh),ij,by exact_mod_cast num.2.1,al',au',good⟩
  rcases le_total g ((29/10):ℝ) with split1|split1
  · rcases le_total g (2:ℝ) with split2|split2
    · rcases le_total g ((7/5):ℝ) with split3|split3
      · rcases le_total a (1:ℝ) with split4|split4
        · rcases le_total g ((447/500):ℝ) with split5|split5
          · rcases le_total a ((2/5):ℝ) with split6|split6
            · rcases le_total g ((641/1000):ℝ) with split7|split7
              · exact leaf (1/5) (2/5) 0 1 (989/1000) box1
                    (by norm_num [box1] <;> linarith only [al]) (by norm_num [box1] <;> linarith only [split6]) (by norm_num [box1] <;> linarith only [gl]) (by norm_num [box1] <;> linarith only [split7]) (by norm_num [box1] <;> linarith only [jl]) (by norm_num [box1] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price1))
              · rcases le_total j ((1/2):ℝ) with split8|split8
                · rcases le_total j ((2/5):ℝ) with split9|split9
                  · rcases le_total a ((3/10):ℝ) with split10|split10
                    · exact leaf (1/5) (3/10) 0 (2/5) (99/100) box2
                          (by norm_num [box2] <;> linarith only [al]) (by norm_num [box2] <;> linarith only [split10]) (by norm_num [box2] <;> linarith only [split7]) (by norm_num [box2] <;> linarith only [split5]) (by norm_num [box2] <;> linarith only [jl]) (by norm_num [box2] <;> linarith only [split9])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price2))
                    · exact leaf (3/10) (2/5) 0 (2/5) (123/125) box3
                          (by norm_num [box3] <;> linarith only [split10]) (by norm_num [box3] <;> linarith only [split6]) (by norm_num [box3] <;> linarith only [split7]) (by norm_num [box3] <;> linarith only [split5]) (by norm_num [box3] <;> linarith only [jl]) (by norm_num [box3] <;> linarith only [split9])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price3))
                  · exact leaf (1/5) (2/5) (2/5) (1/2) (123/125) box4
                        (by norm_num [box4] <;> linarith only [al]) (by norm_num [box4] <;> linarith only [split6]) (by norm_num [box4] <;> linarith only [split7]) (by norm_num [box4] <;> linarith only [split5]) (by norm_num [box4] <;> linarith only [split9]) (by norm_num [box4] <;> linarith only [split8])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf (1/5) (2/5) (1/2) 1 (123/125) box5
                      (by norm_num [box5] <;> linarith only [al]) (by norm_num [box5] <;> linarith only [split6]) (by norm_num [box5] <;> linarith only [split7]) (by norm_num [box5] <;> linarith only [split5]) (by norm_num [box5] <;> linarith only [split8]) (by norm_num [box5] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            · rcases le_total j ((1/2):ℝ) with split11|split11
              · rcases le_total j ((1/4):ℝ) with split12|split12
                · rcases le_total j ((23/100):ℝ) with split13|split13
                  · rcases le_total g ((641/1000):ℝ) with split14|split14
                    · rcases le_total a ((7/10):ℝ) with split15|split15
                      · rcases le_total g ((257/500):ℝ) with split16|split16
                        · exact leaf (2/5) (7/10) 0 (23/100) (971/1000) box6
                              (by norm_num [box6] <;> linarith only [split6]) (by norm_num [box6] <;> linarith only [split15]) (by norm_num [box6] <;> linarith only [gl]) (by norm_num [box6] <;> linarith only [split16]) (by norm_num [box6] <;> linarith only [jl]) (by norm_num [box6] <;> linarith only [split13])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price6))
                        · exact leaf (2/5) (7/10) 0 (23/100) (193/200) box7
                              (by norm_num [box7] <;> linarith only [split6]) (by norm_num [box7] <;> linarith only [split15]) (by norm_num [box7] <;> linarith only [split16]) (by norm_num [box7] <;> linarith only [split14]) (by norm_num [box7] <;> linarith only [jl]) (by norm_num [box7] <;> linarith only [split13])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price7))
                      · rcases le_total j ((23/200):ℝ) with split17|split17
                        · rcases le_total g ((257/500):ℝ) with split18|split18
                          · exact leaf (7/10) 1 0 (23/200) (891/1000) box8
                                (by norm_num [box8] <;> linarith only [split15]) (by norm_num [box8] <;> linarith only [split4]) (by norm_num [box8] <;> linarith only [gl]) (by norm_num [box8] <;> linarith only [split18]) (by norm_num [box8] <;> linarith only [jl]) (by norm_num [box8] <;> linarith only [split17])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price8))
                          · exact leaf (7/10) 1 0 (23/200) (879/1000) box9
                                (by norm_num [box9] <;> linarith only [split15]) (by norm_num [box9] <;> linarith only [split4]) (by norm_num [box9] <;> linarith only [split18]) (by norm_num [box9] <;> linarith only [split14]) (by norm_num [box9] <;> linarith only [jl]) (by norm_num [box9] <;> linarith only [split17])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price9))
                        · exact leaf (7/10) 1 (23/200) (23/100) (879/1000) box10
                              (by norm_num [box10] <;> linarith only [split15]) (by norm_num [box10] <;> linarith only [split4]) (by norm_num [box10] <;> linarith only [gl]) (by norm_num [box10] <;> linarith only [split14]) (by norm_num [box10] <;> linarith only [split17]) (by norm_num [box10] <;> linarith only [split13])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    · rcases le_total a ((7/10):ℝ) with split19|split19
                      · exact leaf (2/5) (7/10) 0 (23/100) (953/1000) box11
                            (by norm_num [box11] <;> linarith only [split6]) (by norm_num [box11] <;> linarith only [split19]) (by norm_num [box11] <;> linarith only [split14]) (by norm_num [box11] <;> linarith only [split5]) (by norm_num [box11] <;> linarith only [jl]) (by norm_num [box11] <;> linarith only [split13])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price11))
                      · exact leaf (7/10) 1 0 (23/100) (859/1000) box12
                            (by norm_num [box12] <;> linarith only [split19]) (by norm_num [box12] <;> linarith only [split4]) (by norm_num [box12] <;> linarith only [split14]) (by norm_num [box12] <;> linarith only [split5]) (by norm_num [box12] <;> linarith only [jl]) (by norm_num [box12] <;> linarith only [split13])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price12))
                  · exact leaf (2/5) 1 (23/100) (1/4) (859/1000) box13
                        (by norm_num [box13] <;> linarith only [split6]) (by norm_num [box13] <;> linarith only [split4]) (by norm_num [box13] <;> linarith only [gl]) (by norm_num [box13] <;> linarith only [split5]) (by norm_num [box13] <;> linarith only [split13]) (by norm_num [box13] <;> linarith only [split12])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf (2/5) 1 (1/4) (1/2) (859/1000) box14
                      (by norm_num [box14] <;> linarith only [split6]) (by norm_num [box14] <;> linarith only [split4]) (by norm_num [box14] <;> linarith only [gl]) (by norm_num [box14] <;> linarith only [split5]) (by norm_num [box14] <;> linarith only [split12]) (by norm_num [box14] <;> linarith only [split11])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf (2/5) 1 (1/2) 1 (859/1000) box15
                    (by norm_num [box15] <;> linarith only [split6]) (by norm_num [box15] <;> linarith only [split4]) (by norm_num [box15] <;> linarith only [gl]) (by norm_num [box15] <;> linarith only [split5]) (by norm_num [box15] <;> linarith only [split11]) (by norm_num [box15] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
          · rcases le_total a ((3/10):ℝ) with split20|split20
            · rcases le_total g ((1147/1000):ℝ) with split21|split21
              · rcases le_total g ((1021/1000):ℝ) with split22|split22
                · exact leaf (1/5) (3/10) 0 1 (247/250) box16
                      (by norm_num [box16] <;> linarith only [al]) (by norm_num [box16] <;> linarith only [split20]) (by norm_num [box16] <;> linarith only [split5]) (by norm_num [box16] <;> linarith only [split22]) (by norm_num [box16] <;> linarith only [jl]) (by norm_num [box16] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price16))
                · exact leaf (1/5) (3/10) 0 1 (987/1000) box17
                      (by norm_num [box17] <;> linarith only [al]) (by norm_num [box17] <;> linarith only [split20]) (by norm_num [box17] <;> linarith only [split22]) (by norm_num [box17] <;> linarith only [split21]) (by norm_num [box17] <;> linarith only [jl]) (by norm_num [box17] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price17))
              · rcases le_total g ((1273/1000):ℝ) with split23|split23
                · rcases le_total a ((1/4):ℝ) with split24|split24
                  · exact leaf (1/5) (1/4) 0 1 (989/1000) box18
                        (by norm_num [box18] <;> linarith only [al]) (by norm_num [box18] <;> linarith only [split24]) (by norm_num [box18] <;> linarith only [split21]) (by norm_num [box18] <;> linarith only [split23]) (by norm_num [box18] <;> linarith only [jl]) (by norm_num [box18] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price18))
                  · exact leaf (1/4) (3/10) 0 1 (493/500) box19
                        (by norm_num [box19] <;> linarith only [split24]) (by norm_num [box19] <;> linarith only [split20]) (by norm_num [box19] <;> linarith only [split21]) (by norm_num [box19] <;> linarith only [split23]) (by norm_num [box19] <;> linarith only [jl]) (by norm_num [box19] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price19))
                · rcases le_total a ((1/4):ℝ) with split25|split25
                  · rcases le_total j ((1/2):ℝ) with split26|split26
                    · rcases le_total a ((9/40):ℝ) with split27|split27
                      · rcases le_total j ((23/100):ℝ) with split28|split28
                        · exact leaf (1/5) (9/40) 0 (23/100) (989/1000) box20
                              (by norm_num [box20] <;> linarith only [al]) (by norm_num [box20] <;> linarith only [split27]) (by norm_num [box20] <;> linarith only [split23]) (by norm_num [box20] <;> linarith only [split3]) (by norm_num [box20] <;> linarith only [jl]) (by norm_num [box20] <;> linarith only [split28])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price20))
                        · rcases le_total j ((1/4):ℝ) with split29|split29
                          · exact leaf (1/5) (9/40) (23/100) (1/4) (989/1000) box21
                                (by norm_num [box21] <;> linarith only [al]) (by norm_num [box21] <;> linarith only [split27]) (by norm_num [box21] <;> linarith only [split23]) (by norm_num [box21] <;> linarith only [split3]) (by norm_num [box21] <;> linarith only [split28]) (by norm_num [box21] <;> linarith only [split29])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price21))
                          · rcases le_total j ((3/8):ℝ) with split30|split30
                            · exact leaf (1/5) (9/40) (1/4) (3/8) (989/1000) box22
                                  (by norm_num [box22] <;> linarith only [al]) (by norm_num [box22] <;> linarith only [split27]) (by norm_num [box22] <;> linarith only [split23]) (by norm_num [box22] <;> linarith only [split3]) (by norm_num [box22] <;> linarith only [split29]) (by norm_num [box22] <;> linarith only [split30])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price22))
                            · rcases le_total j ((219/500):ℝ) with split31|split31
                              · rcases le_total j ((2/5):ℝ) with split32|split32
                                · exact leaf (1/5) (9/40) (3/8) (2/5) (989/1000) box23
                                      (by norm_num [box23] <;> linarith only [al]) (by norm_num [box23] <;> linarith only [split27]) (by norm_num [box23] <;> linarith only [split23]) (by norm_num [box23] <;> linarith only [split3]) (by norm_num [box23] <;> linarith only [split30]) (by norm_num [box23] <;> linarith only [split32])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price23))
                                · rcases le_total j ((419/1000):ℝ) with split33|split33
                                  · rcases le_total j ((41/100):ℝ) with split34|split34
                                    · rcases le_total g ((1337/1000):ℝ) with split35|split35
                                      · rcases le_total a ((213/1000):ℝ) with split36|split36
                                        · rcases le_total g ((261/200):ℝ) with split37|split37
                                          · rcases le_total a ((207/1000):ℝ) with split38|split38
                                            · exact leaf (1/5) (207/1000) (2/5) (41/100) (991/1000) box24
                                                  (by norm_num [box24] <;> linarith only [al]) (by norm_num [box24] <;> linarith only [split38]) (by norm_num [box24] <;> linarith only [split23]) (by norm_num [box24] <;> linarith only [split37]) (by norm_num [box24] <;> linarith only [split32]) (by norm_num [box24] <;> linarith only [split34])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price24))
                                            · exact leaf (207/1000) (213/1000) (2/5) (41/100) (99/100) box25
                                                  (by norm_num [box25] <;> linarith only [split38]) (by norm_num [box25] <;> linarith only [split36]) (by norm_num [box25] <;> linarith only [split23]) (by norm_num [box25] <;> linarith only [split37]) (by norm_num [box25] <;> linarith only [split32]) (by norm_num [box25] <;> linarith only [split34])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                          · exact leaf (1/5) (213/1000) (2/5) (41/100) (99/100) box26
                                                (by norm_num [box26] <;> linarith only [al]) (by norm_num [box26] <;> linarith only [split36]) (by norm_num [box26] <;> linarith only [split37]) (by norm_num [box26] <;> linarith only [split35]) (by norm_num [box26] <;> linarith only [split32]) (by norm_num [box26] <;> linarith only [split34])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price26))
                                        · exact leaf (213/1000) (9/40) (2/5) (41/100) (99/100) box27
                                              (by norm_num [box27] <;> linarith only [split36]) (by norm_num [box27] <;> linarith only [split27]) (by norm_num [box27] <;> linarith only [split23]) (by norm_num [box27] <;> linarith only [split35]) (by norm_num [box27] <;> linarith only [split32]) (by norm_num [box27] <;> linarith only [split34])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                      · exact leaf (1/5) (9/40) (2/5) (41/100) (989/1000) box28
                                            (by norm_num [box28] <;> linarith only [al]) (by norm_num [box28] <;> linarith only [split27]) (by norm_num [box28] <;> linarith only [split35]) (by norm_num [box28] <;> linarith only [split3]) (by norm_num [box28] <;> linarith only [split32]) (by norm_num [box28] <;> linarith only [split34])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price28))
                                    · exact leaf (1/5) (9/40) (41/100) (419/1000) (989/1000) box29
                                          (by norm_num [box29] <;> linarith only [al]) (by norm_num [box29] <;> linarith only [split27]) (by norm_num [box29] <;> linarith only [split23]) (by norm_num [box29] <;> linarith only [split3]) (by norm_num [box29] <;> linarith only [split34]) (by norm_num [box29] <;> linarith only [split33])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                  · exact leaf (1/5) (9/40) (419/1000) (219/500) (989/1000) box30
                                        (by norm_num [box30] <;> linarith only [al]) (by norm_num [box30] <;> linarith only [split27]) (by norm_num [box30] <;> linarith only [split23]) (by norm_num [box30] <;> linarith only [split3]) (by norm_num [box30] <;> linarith only [split33]) (by norm_num [box30] <;> linarith only [split31])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                              · exact leaf (1/5) (9/40) (219/500) (1/2) (989/1000) box31
                                    (by norm_num [box31] <;> linarith only [al]) (by norm_num [box31] <;> linarith only [split27]) (by norm_num [box31] <;> linarith only [split23]) (by norm_num [box31] <;> linarith only [split3]) (by norm_num [box31] <;> linarith only [split31]) (by norm_num [box31] <;> linarith only [split26])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                      · exact leaf (9/40) (1/4) 0 (1/2) (247/250) box32
                            (by norm_num [box32] <;> linarith only [split27]) (by norm_num [box32] <;> linarith only [split25]) (by norm_num [box32] <;> linarith only [split23]) (by norm_num [box32] <;> linarith only [split3]) (by norm_num [box32] <;> linarith only [jl]) (by norm_num [box32] <;> linarith only [split26])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price32))
                    · exact leaf (1/5) (1/4) (1/2) 1 (247/250) box33
                          (by norm_num [box33] <;> linarith only [al]) (by norm_num [box33] <;> linarith only [split25]) (by norm_num [box33] <;> linarith only [split23]) (by norm_num [box33] <;> linarith only [split3]) (by norm_num [box33] <;> linarith only [split26]) (by norm_num [box33] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                  · exact leaf (1/4) (3/10) 0 1 (123/125) box34
                        (by norm_num [box34] <;> linarith only [split25]) (by norm_num [box34] <;> linarith only [split20]) (by norm_num [box34] <;> linarith only [split23]) (by norm_num [box34] <;> linarith only [split3]) (by norm_num [box34] <;> linarith only [jl]) (by norm_num [box34] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price34))
            · rcases le_total a ((1/2):ℝ) with split39|split39
              · rcases le_total g ((1147/1000):ℝ) with split40|split40
                · exact leaf (3/10) (1/2) 0 1 (971/1000) box35
                      (by norm_num [box35] <;> linarith only [split20]) (by norm_num [box35] <;> linarith only [split39]) (by norm_num [box35] <;> linarith only [split5]) (by norm_num [box35] <;> linarith only [split40]) (by norm_num [box35] <;> linarith only [jl]) (by norm_num [box35] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price35))
                · exact leaf (3/10) (1/2) 0 1 (483/500) box36
                      (by norm_num [box36] <;> linarith only [split20]) (by norm_num [box36] <;> linarith only [split39]) (by norm_num [box36] <;> linarith only [split40]) (by norm_num [box36] <;> linarith only [split3]) (by norm_num [box36] <;> linarith only [jl]) (by norm_num [box36] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price36))
              · rcases le_total j ((1/2):ℝ) with split41|split41
                · rcases le_total j ((2/5):ℝ) with split42|split42
                  · rcases le_total g ((1147/1000):ℝ) with split43|split43
                    · exact leaf (1/2) 1 0 (2/5) (421/500) box37
                          (by norm_num [box37] <;> linarith only [split39]) (by norm_num [box37] <;> linarith only [split4]) (by norm_num [box37] <;> linarith only [split5]) (by norm_num [box37] <;> linarith only [split43]) (by norm_num [box37] <;> linarith only [jl]) (by norm_num [box37] <;> linarith only [split42])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price37))
                    · exact leaf (1/2) 1 0 (2/5) (827/1000) box38
                          (by norm_num [box38] <;> linarith only [split39]) (by norm_num [box38] <;> linarith only [split4]) (by norm_num [box38] <;> linarith only [split43]) (by norm_num [box38] <;> linarith only [split3]) (by norm_num [box38] <;> linarith only [jl]) (by norm_num [box38] <;> linarith only [split42])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price38))
                  · exact leaf (1/2) 1 (2/5) (1/2) (827/1000) box39
                        (by norm_num [box39] <;> linarith only [split39]) (by norm_num [box39] <;> linarith only [split4]) (by norm_num [box39] <;> linarith only [split5]) (by norm_num [box39] <;> linarith only [split3]) (by norm_num [box39] <;> linarith only [split42]) (by norm_num [box39] <;> linarith only [split41])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf (1/2) 1 (1/2) 1 (827/1000) box40
                      (by norm_num [box40] <;> linarith only [split39]) (by norm_num [box40] <;> linarith only [split4]) (by norm_num [box40] <;> linarith only [split5]) (by norm_num [box40] <;> linarith only [split3]) (by norm_num [box40] <;> linarith only [split41]) (by norm_num [box40] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
        · rcases le_total a ((7/5):ℝ) with split44|split44
          · rcases le_total g ((447/500):ℝ) with split45|split45
            · rcases le_total j ((1/2):ℝ) with split46|split46
              · rcases le_total j ((1/4):ℝ) with split47|split47
                · rcases le_total j ((23/100):ℝ) with split48|split48
                  · rcases le_total g ((641/1000):ℝ) with split49|split49
                    · rcases le_total j ((23/200):ℝ) with split50|split50
                      · rcases le_total a ((6/5):ℝ) with split51|split51
                        · rcases le_total g ((257/500):ℝ) with split52|split52
                          · rcases le_total g ((451/1000):ℝ) with split53|split53
                            · exact leaf 1 (6/5) 0 (23/200) (789/1000) box41
                                  (by norm_num [box41] <;> linarith only [split4]) (by norm_num [box41] <;> linarith only [split51]) (by norm_num [box41] <;> linarith only [gl]) (by norm_num [box41] <;> linarith only [split53]) (by norm_num [box41] <;> linarith only [jl]) (by norm_num [box41] <;> linarith only [split50])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price41))
                            · exact leaf 1 (6/5) 0 (23/200) (98/125) box42
                                  (by norm_num [box42] <;> linarith only [split4]) (by norm_num [box42] <;> linarith only [split51]) (by norm_num [box42] <;> linarith only [split53]) (by norm_num [box42] <;> linarith only [split52]) (by norm_num [box42] <;> linarith only [jl]) (by norm_num [box42] <;> linarith only [split50])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price42))
                          · exact leaf 1 (6/5) 0 (23/200) (31/40) box43
                                (by norm_num [box43] <;> linarith only [split4]) (by norm_num [box43] <;> linarith only [split51]) (by norm_num [box43] <;> linarith only [split52]) (by norm_num [box43] <;> linarith only [split49]) (by norm_num [box43] <;> linarith only [jl]) (by norm_num [box43] <;> linarith only [split50])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price43))
                        · rcases le_total g ((257/500):ℝ) with split54|split54
                          · rcases le_total g ((451/1000):ℝ) with split55|split55
                            · exact leaf (6/5) (7/5) 0 (23/200) (86/125) box44
                                  (by norm_num [box44] <;> linarith only [split51]) (by norm_num [box44] <;> linarith only [split44]) (by norm_num [box44] <;> linarith only [gl]) (by norm_num [box44] <;> linarith only [split55]) (by norm_num [box44] <;> linarith only [jl]) (by norm_num [box44] <;> linarith only [split50])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price44))
                            · exact leaf (6/5) (7/5) 0 (23/200) (137/200) box45
                                  (by norm_num [box45] <;> linarith only [split51]) (by norm_num [box45] <;> linarith only [split44]) (by norm_num [box45] <;> linarith only [split55]) (by norm_num [box45] <;> linarith only [split54]) (by norm_num [box45] <;> linarith only [jl]) (by norm_num [box45] <;> linarith only [split50])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price45))
                          · exact leaf (6/5) (7/5) 0 (23/200) (679/1000) box46
                                (by norm_num [box46] <;> linarith only [split51]) (by norm_num [box46] <;> linarith only [split44]) (by norm_num [box46] <;> linarith only [split54]) (by norm_num [box46] <;> linarith only [split49]) (by norm_num [box46] <;> linarith only [jl]) (by norm_num [box46] <;> linarith only [split50])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price46))
                      · exact leaf 1 (7/5) (23/200) (23/100) (679/1000) box47
                            (by norm_num [box47] <;> linarith only [split4]) (by norm_num [box47] <;> linarith only [split44]) (by norm_num [box47] <;> linarith only [gl]) (by norm_num [box47] <;> linarith only [split49]) (by norm_num [box47] <;> linarith only [split50]) (by norm_num [box47] <;> linarith only [split48])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    · rcases le_total a ((6/5):ℝ) with split56|split56
                      · exact leaf 1 (6/5) 0 (23/100) (19/25) box48
                            (by norm_num [box48] <;> linarith only [split4]) (by norm_num [box48] <;> linarith only [split56]) (by norm_num [box48] <;> linarith only [split49]) (by norm_num [box48] <;> linarith only [split45]) (by norm_num [box48] <;> linarith only [jl]) (by norm_num [box48] <;> linarith only [split48])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price48))
                      · exact leaf (6/5) (7/5) 0 (23/100) (667/1000) box49
                            (by norm_num [box49] <;> linarith only [split56]) (by norm_num [box49] <;> linarith only [split44]) (by norm_num [box49] <;> linarith only [split49]) (by norm_num [box49] <;> linarith only [split45]) (by norm_num [box49] <;> linarith only [jl]) (by norm_num [box49] <;> linarith only [split48])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price49))
                  · exact leaf 1 (7/5) (23/100) (1/4) (667/1000) box50
                        (by norm_num [box50] <;> linarith only [split4]) (by norm_num [box50] <;> linarith only [split44]) (by norm_num [box50] <;> linarith only [gl]) (by norm_num [box50] <;> linarith only [split45]) (by norm_num [box50] <;> linarith only [split48]) (by norm_num [box50] <;> linarith only [split47])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf 1 (7/5) (1/4) (1/2) (667/1000) box51
                      (by norm_num [box51] <;> linarith only [split4]) (by norm_num [box51] <;> linarith only [split44]) (by norm_num [box51] <;> linarith only [gl]) (by norm_num [box51] <;> linarith only [split45]) (by norm_num [box51] <;> linarith only [split47]) (by norm_num [box51] <;> linarith only [split46])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf 1 (7/5) (1/2) 1 (667/1000) box52
                    (by norm_num [box52] <;> linarith only [split4]) (by norm_num [box52] <;> linarith only [split44]) (by norm_num [box52] <;> linarith only [gl]) (by norm_num [box52] <;> linarith only [split45]) (by norm_num [box52] <;> linarith only [split46]) (by norm_num [box52] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            · rcases le_total j ((1/2):ℝ) with split57|split57
              · rcases le_total j ((1/4):ℝ) with split58|split58
                · rcases le_total j ((23/100):ℝ) with split59|split59
                  · rcases le_total g ((1147/1000):ℝ) with split60|split60
                    · exact leaf 1 (7/5) 0 (23/100) (657/1000) box53
                          (by norm_num [box53] <;> linarith only [split4]) (by norm_num [box53] <;> linarith only [split44]) (by norm_num [box53] <;> linarith only [split45]) (by norm_num [box53] <;> linarith only [split60]) (by norm_num [box53] <;> linarith only [jl]) (by norm_num [box53] <;> linarith only [split59])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price53))
                    · exact leaf 1 (7/5) 0 (23/100) (647/1000) box54
                          (by norm_num [box54] <;> linarith only [split4]) (by norm_num [box54] <;> linarith only [split44]) (by norm_num [box54] <;> linarith only [split60]) (by norm_num [box54] <;> linarith only [split3]) (by norm_num [box54] <;> linarith only [jl]) (by norm_num [box54] <;> linarith only [split59])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price54))
                  · exact leaf 1 (7/5) (23/100) (1/4) (647/1000) box55
                        (by norm_num [box55] <;> linarith only [split4]) (by norm_num [box55] <;> linarith only [split44]) (by norm_num [box55] <;> linarith only [split45]) (by norm_num [box55] <;> linarith only [split3]) (by norm_num [box55] <;> linarith only [split59]) (by norm_num [box55] <;> linarith only [split58])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf 1 (7/5) (1/4) (1/2) (647/1000) box56
                      (by norm_num [box56] <;> linarith only [split4]) (by norm_num [box56] <;> linarith only [split44]) (by norm_num [box56] <;> linarith only [split45]) (by norm_num [box56] <;> linarith only [split3]) (by norm_num [box56] <;> linarith only [split58]) (by norm_num [box56] <;> linarith only [split57])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf 1 (7/5) (1/2) 1 (647/1000) box57
                    (by norm_num [box57] <;> linarith only [split4]) (by norm_num [box57] <;> linarith only [split44]) (by norm_num [box57] <;> linarith only [split45]) (by norm_num [box57] <;> linarith only [split3]) (by norm_num [box57] <;> linarith only [split57]) (by norm_num [box57] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
          · rcases le_total g ((447/500):ℝ) with split61|split61
            · rcases le_total j ((1/2):ℝ) with split62|split62
              · rcases le_total j ((1/4):ℝ) with split63|split63
                · rcases le_total j ((23/100):ℝ) with split64|split64
                  · rcases le_total g ((641/1000):ℝ) with split65|split65
                    · rcases le_total j ((23/200):ℝ) with split66|split66
                      · rcases le_total g ((257/500):ℝ) with split67|split67
                        · rcases le_total g ((451/1000):ℝ) with split68|split68
                          · exact leaf (7/5) (9/4) 0 (23/200) (87/200) box58
                                (by norm_num [box58] <;> linarith only [split44]) (by norm_num [box58] <;> linarith only [au]) (by norm_num [box58] <;> linarith only [gl]) (by norm_num [box58] <;> linarith only [split68]) (by norm_num [box58] <;> linarith only [jl]) (by norm_num [box58] <;> linarith only [split66])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price58))
                          · exact leaf (7/5) (9/4) 0 (23/200) (217/500) box59
                                (by norm_num [box59] <;> linarith only [split44]) (by norm_num [box59] <;> linarith only [au]) (by norm_num [box59] <;> linarith only [split68]) (by norm_num [box59] <;> linarith only [split67]) (by norm_num [box59] <;> linarith only [jl]) (by norm_num [box59] <;> linarith only [split66])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price59))
                        · rcases le_total a ((73/40):ℝ) with split69|split69
                          · rcases le_total a ((403/250):ℝ) with split70|split70
                            · exact leaf (7/5) (403/250) 0 (23/200) (119/200) box60
                                  (by norm_num [box60] <;> linarith only [split44]) (by norm_num [box60] <;> linarith only [split70]) (by norm_num [box60] <;> linarith only [split67]) (by norm_num [box60] <;> linarith only [split65]) (by norm_num [box60] <;> linarith only [jl]) (by norm_num [box60] <;> linarith only [split66])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price60))
                            · rcases le_total g ((289/500):ℝ) with split71|split71
                              · exact leaf (403/250) (73/40) 0 (23/200) (531/1000) box61
                                    (by norm_num [box61] <;> linarith only [split70]) (by norm_num [box61] <;> linarith only [split69]) (by norm_num [box61] <;> linarith only [split67]) (by norm_num [box61] <;> linarith only [split71]) (by norm_num [box61] <;> linarith only [jl]) (by norm_num [box61] <;> linarith only [split66])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price61))
                              · exact leaf (403/250) (73/40) 0 (23/200) (529/1000) box62
                                    (by norm_num [box62] <;> linarith only [split70]) (by norm_num [box62] <;> linarith only [split69]) (by norm_num [box62] <;> linarith only [split71]) (by norm_num [box62] <;> linarith only [split65]) (by norm_num [box62] <;> linarith only [jl]) (by norm_num [box62] <;> linarith only [split66])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price62))
                          · rcases le_total g ((289/500):ℝ) with split72|split72
                            · rcases le_total g ((273/500):ℝ) with split73|split73
                              · exact leaf (73/40) (9/4) 0 (23/200) (433/1000) box63
                                    (by norm_num [box63] <;> linarith only [split69]) (by norm_num [box63] <;> linarith only [au]) (by norm_num [box63] <;> linarith only [split67]) (by norm_num [box63] <;> linarith only [split73]) (by norm_num [box63] <;> linarith only [jl]) (by norm_num [box63] <;> linarith only [split66])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price63))
                              · rcases le_total g ((281/500):ℝ) with split74|split74
                                · exact leaf (73/40) (9/4) 0 (23/200) (433/1000) box64
                                      (by norm_num [box64] <;> linarith only [split69]) (by norm_num [box64] <;> linarith only [au]) (by norm_num [box64] <;> linarith only [split73]) (by norm_num [box64] <;> linarith only [split74]) (by norm_num [box64] <;> linarith only [jl]) (by norm_num [box64] <;> linarith only [split66])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price64))
                                · exact leaf (73/40) (9/4) 0 (23/200) (433/1000) box65
                                      (by norm_num [box65] <;> linarith only [split69]) (by norm_num [box65] <;> linarith only [au]) (by norm_num [box65] <;> linarith only [split74]) (by norm_num [box65] <;> linarith only [split72]) (by norm_num [box65] <;> linarith only [jl]) (by norm_num [box65] <;> linarith only [split66])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price65))
                            · rcases le_total a (2:ℝ) with split75|split75
                              · exact leaf (73/40) 2 0 (23/200) (121/250) box66
                                    (by norm_num [box66] <;> linarith only [split69]) (by norm_num [box66] <;> linarith only [split75]) (by norm_num [box66] <;> linarith only [split72]) (by norm_num [box66] <;> linarith only [split65]) (by norm_num [box66] <;> linarith only [jl]) (by norm_num [box66] <;> linarith only [split66])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price66))
                              · rcases le_total g ((609/1000):ℝ) with split76|split76
                                · rcases le_total g ((593/1000):ℝ) with split77|split77
                                  · rcases le_total g ((117/200):ℝ) with split78|split78
                                    · exact leaf 2 (9/4) 0 (23/200) (54/125) box67
                                          (by norm_num [box67] <;> linarith only [split75]) (by norm_num [box67] <;> linarith only [au]) (by norm_num [box67] <;> linarith only [split72]) (by norm_num [box67] <;> linarith only [split78]) (by norm_num [box67] <;> linarith only [jl]) (by norm_num [box67] <;> linarith only [split66])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price67))
                                    · rcases le_total a ((17/8):ℝ) with split79|split79
                                      · exact leaf 2 (17/8) 0 (23/200) (457/1000) box68
                                            (by norm_num [box68] <;> linarith only [split75]) (by norm_num [box68] <;> linarith only [split79]) (by norm_num [box68] <;> linarith only [split78]) (by norm_num [box68] <;> linarith only [split77]) (by norm_num [box68] <;> linarith only [jl]) (by norm_num [box68] <;> linarith only [split66])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price68))
                                      · rcases le_total a ((547/250):ℝ) with split80|split80
                                        · exact leaf (17/8) (547/250) 0 (23/200) (111/250) box69
                                              (by norm_num [box69] <;> linarith only [split79]) (by norm_num [box69] <;> linarith only [split80]) (by norm_num [box69] <;> linarith only [split78]) (by norm_num [box69] <;> linarith only [split77]) (by norm_num [box69] <;> linarith only [jl]) (by norm_num [box69] <;> linarith only [split66])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price69))
                                        · exact leaf (547/250) (9/4) 0 (23/200) (54/125) box70
                                              (by norm_num [box70] <;> linarith only [split80]) (by norm_num [box70] <;> linarith only [au]) (by norm_num [box70] <;> linarith only [split78]) (by norm_num [box70] <;> linarith only [split77]) (by norm_num [box70] <;> linarith only [jl]) (by norm_num [box70] <;> linarith only [split66])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price70))
                                  · rcases le_total a ((17/8):ℝ) with split81|split81
                                    · exact leaf 2 (17/8) 0 (23/200) (457/1000) box71
                                          (by norm_num [box71] <;> linarith only [split75]) (by norm_num [box71] <;> linarith only [split81]) (by norm_num [box71] <;> linarith only [split77]) (by norm_num [box71] <;> linarith only [split76]) (by norm_num [box71] <;> linarith only [jl]) (by norm_num [box71] <;> linarith only [split66])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price71))
                                    · exact leaf (17/8) (9/4) 0 (23/200) (54/125) box72
                                          (by norm_num [box72] <;> linarith only [split81]) (by norm_num [box72] <;> linarith only [au]) (by norm_num [box72] <;> linarith only [split77]) (by norm_num [box72] <;> linarith only [split76]) (by norm_num [box72] <;> linarith only [jl]) (by norm_num [box72] <;> linarith only [split66])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price72))
                                · rcases le_total a ((17/8):ℝ) with split82|split82
                                  · exact leaf 2 (17/8) 0 (23/200) (57/125) box73
                                        (by norm_num [box73] <;> linarith only [split75]) (by norm_num [box73] <;> linarith only [split82]) (by norm_num [box73] <;> linarith only [split76]) (by norm_num [box73] <;> linarith only [split65]) (by norm_num [box73] <;> linarith only [jl]) (by norm_num [box73] <;> linarith only [split66])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price73))
                                  · exact leaf (17/8) (9/4) 0 (23/200) (431/1000) box74
                                        (by norm_num [box74] <;> linarith only [split82]) (by norm_num [box74] <;> linarith only [au]) (by norm_num [box74] <;> linarith only [split76]) (by norm_num [box74] <;> linarith only [split65]) (by norm_num [box74] <;> linarith only [jl]) (by norm_num [box74] <;> linarith only [split66])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price74))
                      · exact leaf (7/5) (9/4) (23/200) (23/100) (431/1000) box75
                            (by norm_num [box75] <;> linarith only [split44]) (by norm_num [box75] <;> linarith only [au]) (by norm_num [box75] <;> linarith only [gl]) (by norm_num [box75] <;> linarith only [split65]) (by norm_num [box75] <;> linarith only [split66]) (by norm_num [box75] <;> linarith only [split64])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    · rcases le_total a ((73/40):ℝ) with split83|split83
                      · rcases le_total g ((96/125):ℝ) with split84|split84
                        · exact leaf (7/5) (73/40) 0 (23/100) (21/40) box76
                              (by norm_num [box76] <;> linarith only [split44]) (by norm_num [box76] <;> linarith only [split83]) (by norm_num [box76] <;> linarith only [split65]) (by norm_num [box76] <;> linarith only [split84]) (by norm_num [box76] <;> linarith only [jl]) (by norm_num [box76] <;> linarith only [split64])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price76))
                        · exact leaf (7/5) (73/40) 0 (23/100) (261/500) box77
                              (by norm_num [box77] <;> linarith only [split44]) (by norm_num [box77] <;> linarith only [split83]) (by norm_num [box77] <;> linarith only [split84]) (by norm_num [box77] <;> linarith only [split61]) (by norm_num [box77] <;> linarith only [jl]) (by norm_num [box77] <;> linarith only [split64])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price77))
                      · rcases le_total j ((23/200):ℝ) with split85|split85
                        · rcases le_total g ((96/125):ℝ) with split86|split86
                          · rcases le_total g ((141/200):ℝ) with split87|split87
                            · rcases le_total a ((1019/500):ℝ) with split88|split88
                              · exact leaf (73/40) (1019/500) 0 (23/200) (237/500) box78
                                    (by norm_num [box78] <;> linarith only [split83]) (by norm_num [box78] <;> linarith only [split88]) (by norm_num [box78] <;> linarith only [split65]) (by norm_num [box78] <;> linarith only [split87]) (by norm_num [box78] <;> linarith only [jl]) (by norm_num [box78] <;> linarith only [split85])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price78))
                              · exact leaf (1019/500) (9/4) 0 (23/200) (43/100) box79
                                    (by norm_num [box79] <;> linarith only [split88]) (by norm_num [box79] <;> linarith only [au]) (by norm_num [box79] <;> linarith only [split65]) (by norm_num [box79] <;> linarith only [split87]) (by norm_num [box79] <;> linarith only [jl]) (by norm_num [box79] <;> linarith only [split85])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price79))
                            · exact leaf (73/40) (9/4) 0 (23/200) (429/1000) box80
                                  (by norm_num [box80] <;> linarith only [split83]) (by norm_num [box80] <;> linarith only [au]) (by norm_num [box80] <;> linarith only [split87]) (by norm_num [box80] <;> linarith only [split86]) (by norm_num [box80] <;> linarith only [jl]) (by norm_num [box80] <;> linarith only [split85])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr price80))
                          · exact leaf (73/40) (9/4) 0 (23/200) (427/1000) box81
                                (by norm_num [box81] <;> linarith only [split83]) (by norm_num [box81] <;> linarith only [au]) (by norm_num [box81] <;> linarith only [split86]) (by norm_num [box81] <;> linarith only [split61]) (by norm_num [box81] <;> linarith only [jl]) (by norm_num [box81] <;> linarith only [split85])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price81))
                        · exact leaf (73/40) (9/4) (23/200) (23/100) (427/1000) box82
                              (by norm_num [box82] <;> linarith only [split83]) (by norm_num [box82] <;> linarith only [au]) (by norm_num [box82] <;> linarith only [split65]) (by norm_num [box82] <;> linarith only [split61]) (by norm_num [box82] <;> linarith only [split85]) (by norm_num [box82] <;> linarith only [split64])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                  · exact leaf (7/5) (9/4) (23/100) (1/4) (427/1000) box83
                        (by norm_num [box83] <;> linarith only [split44]) (by norm_num [box83] <;> linarith only [au]) (by norm_num [box83] <;> linarith only [gl]) (by norm_num [box83] <;> linarith only [split61]) (by norm_num [box83] <;> linarith only [split64]) (by norm_num [box83] <;> linarith only [split63])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · exact leaf (7/5) (9/4) (1/4) (1/2) (427/1000) box84
                      (by norm_num [box84] <;> linarith only [split44]) (by norm_num [box84] <;> linarith only [au]) (by norm_num [box84] <;> linarith only [gl]) (by norm_num [box84] <;> linarith only [split61]) (by norm_num [box84] <;> linarith only [split63]) (by norm_num [box84] <;> linarith only [split62])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf (7/5) (9/4) (1/2) 1 (427/1000) box85
                    (by norm_num [box85] <;> linarith only [split44]) (by norm_num [box85] <;> linarith only [au]) (by norm_num [box85] <;> linarith only [gl]) (by norm_num [box85] <;> linarith only [split61]) (by norm_num [box85] <;> linarith only [split62]) (by norm_num [box85] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            · rcases le_total g ((1147/1000):ℝ) with split89|split89
              · exact leaf (7/5) (9/4) 0 1 (211/500) box86
                    (by norm_num [box86] <;> linarith only [split44]) (by norm_num [box86] <;> linarith only [au]) (by norm_num [box86] <;> linarith only [split61]) (by norm_num [box86] <;> linarith only [split89]) (by norm_num [box86] <;> linarith only [jl]) (by norm_num [box86] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price86))
              · exact leaf (7/5) (9/4) 0 1 (209/500) box87
                    (by norm_num [box87] <;> linarith only [split44]) (by norm_num [box87] <;> linarith only [au]) (by norm_num [box87] <;> linarith only [split89]) (by norm_num [box87] <;> linarith only [split3]) (by norm_num [box87] <;> linarith only [jl]) (by norm_num [box87] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price87))
      · rcases le_total a (1:ℝ) with split90|split90
        · rcases le_total a ((2/5):ℝ) with split91|split91
          · rcases le_total g ((17/10):ℝ) with split92|split92
            · rcases le_total a ((3/10):ℝ) with split93|split93
              · rcases le_total j ((1/2):ℝ) with split94|split94
                · rcases le_total j ((23/100):ℝ) with split95|split95
                  · exact leaf (1/5) (3/10) 0 (23/100) (981/1000) box88
                        (by norm_num [box88] <;> linarith only [al]) (by norm_num [box88] <;> linarith only [split93]) (by norm_num [box88] <;> linarith only [split3]) (by norm_num [box88] <;> linarith only [split92]) (by norm_num [box88] <;> linarith only [jl]) (by norm_num [box88] <;> linarith only [split95])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price88))
                  · rcases le_total j ((1/4):ℝ) with split96|split96
                    · exact leaf (1/5) (3/10) (23/100) (1/4) (981/1000) box89
                          (by norm_num [box89] <;> linarith only [al]) (by norm_num [box89] <;> linarith only [split93]) (by norm_num [box89] <;> linarith only [split3]) (by norm_num [box89] <;> linarith only [split92]) (by norm_num [box89] <;> linarith only [split95]) (by norm_num [box89] <;> linarith only [split96])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price89))
                    · rcases le_total g ((31/20):ℝ) with split97|split97
                      · exact leaf (1/5) (3/10) (1/4) (1/2) (983/1000) box90
                            (by norm_num [box90] <;> linarith only [al]) (by norm_num [box90] <;> linarith only [split93]) (by norm_num [box90] <;> linarith only [split3]) (by norm_num [box90] <;> linarith only [split97]) (by norm_num [box90] <;> linarith only [split96]) (by norm_num [box90] <;> linarith only [split94])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price90))
                      · exact leaf (1/5) (3/10) (1/4) (1/2) (981/1000) box91
                            (by norm_num [box91] <;> linarith only [al]) (by norm_num [box91] <;> linarith only [split93]) (by norm_num [box91] <;> linarith only [split97]) (by norm_num [box91] <;> linarith only [split92]) (by norm_num [box91] <;> linarith only [split96]) (by norm_num [box91] <;> linarith only [split94])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price91))
                · exact leaf (1/5) (3/10) (1/2) 1 (981/1000) box92
                      (by norm_num [box92] <;> linarith only [al]) (by norm_num [box92] <;> linarith only [split93]) (by norm_num [box92] <;> linarith only [split3]) (by norm_num [box92] <;> linarith only [split92]) (by norm_num [box92] <;> linarith only [split94]) (by norm_num [box92] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · exact leaf (3/10) (2/5) 0 1 (243/250) box93
                    (by norm_num [box93] <;> linarith only [split93]) (by norm_num [box93] <;> linarith only [split91]) (by norm_num [box93] <;> linarith only [split3]) (by norm_num [box93] <;> linarith only [split92]) (by norm_num [box93] <;> linarith only [jl]) (by norm_num [box93] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price93))
            · exact leaf (1/5) (2/5) 0 1 (967/1000) box94
                  (by norm_num [box94] <;> linarith only [al]) (by norm_num [box94] <;> linarith only [split91]) (by norm_num [box94] <;> linarith only [split92]) (by norm_num [box94] <;> linarith only [split2]) (by norm_num [box94] <;> linarith only [jl]) (by norm_num [box94] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price94))
          · rcases le_total a ((7/10):ℝ) with split98|split98
            · exact leaf (2/5) (7/10) 0 1 (909/1000) box95
                  (by norm_num [box95] <;> linarith only [split91]) (by norm_num [box95] <;> linarith only [split98]) (by norm_num [box95] <;> linarith only [split3]) (by norm_num [box95] <;> linarith only [split2]) (by norm_num [box95] <;> linarith only [jl]) (by norm_num [box95] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price95))
            · exact leaf (7/10) 1 0 1 (797/1000) box96
                  (by norm_num [box96] <;> linarith only [split98]) (by norm_num [box96] <;> linarith only [split90]) (by norm_num [box96] <;> linarith only [split3]) (by norm_num [box96] <;> linarith only [split2]) (by norm_num [box96] <;> linarith only [jl]) (by norm_num [box96] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price96))
        · rcases le_total a ((7/5):ℝ) with split99|split99
          · exact leaf 1 (7/5) 0 1 (627/1000) box97
                (by norm_num [box97] <;> linarith only [split90]) (by norm_num [box97] <;> linarith only [split99]) (by norm_num [box97] <;> linarith only [split3]) (by norm_num [box97] <;> linarith only [split2]) (by norm_num [box97] <;> linarith only [jl]) (by norm_num [box97] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price97))
          · rcases le_total a ((9/5):ℝ) with split100|split100
            · exact leaf (7/5) (9/5) 0 1 (503/1000) box98
                  (by norm_num [box98] <;> linarith only [split99]) (by norm_num [box98] <;> linarith only [split100]) (by norm_num [box98] <;> linarith only [split3]) (by norm_num [box98] <;> linarith only [split2]) (by norm_num [box98] <;> linarith only [jl]) (by norm_num [box98] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price98))
            · exact leaf (9/5) (9/4) 0 1 (51/125) box99
                  (by norm_num [box99] <;> linarith only [split100]) (by norm_num [box99] <;> linarith only [au]) (by norm_num [box99] <;> linarith only [split3]) (by norm_num [box99] <;> linarith only [split2]) (by norm_num [box99] <;> linarith only [jl]) (by norm_num [box99] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price99))
    · rcases le_total g ((49/20):ℝ) with split101|split101
      · rcases le_total a (1:ℝ) with split102|split102
        · rcases le_total a ((1/2):ℝ) with split103|split103
          · exact leaf (1/5) (1/2) 0 1 (943/1000) box100
                (by norm_num [box100] <;> linarith only [al]) (by norm_num [box100] <;> linarith only [split103]) (by norm_num [box100] <;> linarith only [split2]) (by norm_num [box100] <;> linarith only [split101]) (by norm_num [box100] <;> linarith only [jl]) (by norm_num [box100] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price100))
          · rcases le_total a ((3/4):ℝ) with split104|split104
            · exact leaf (1/2) (3/4) 0 1 (439/500) box101
                  (by norm_num [box101] <;> linarith only [split103]) (by norm_num [box101] <;> linarith only [split104]) (by norm_num [box101] <;> linarith only [split2]) (by norm_num [box101] <;> linarith only [split101]) (by norm_num [box101] <;> linarith only [jl]) (by norm_num [box101] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price101))
            · exact leaf (3/4) 1 0 1 (389/500) box102
                  (by norm_num [box102] <;> linarith only [split104]) (by norm_num [box102] <;> linarith only [split102]) (by norm_num [box102] <;> linarith only [split2]) (by norm_num [box102] <;> linarith only [split101]) (by norm_num [box102] <;> linarith only [jl]) (by norm_num [box102] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price102))
        · rcases le_total a ((7/5):ℝ) with split105|split105
          · exact leaf 1 (7/5) 0 1 (613/1000) box103
                (by norm_num [box103] <;> linarith only [split102]) (by norm_num [box103] <;> linarith only [split105]) (by norm_num [box103] <;> linarith only [split2]) (by norm_num [box103] <;> linarith only [split101]) (by norm_num [box103] <;> linarith only [jl]) (by norm_num [box103] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price103))
          · rcases le_total a ((9/5):ℝ) with split106|split106
            · exact leaf (7/5) (9/5) 0 1 (493/1000) box104
                  (by norm_num [box104] <;> linarith only [split105]) (by norm_num [box104] <;> linarith only [split106]) (by norm_num [box104] <;> linarith only [split2]) (by norm_num [box104] <;> linarith only [split101]) (by norm_num [box104] <;> linarith only [jl]) (by norm_num [box104] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price104))
            · exact leaf (9/5) (9/4) 0 1 (401/1000) box105
                  (by norm_num [box105] <;> linarith only [split106]) (by norm_num [box105] <;> linarith only [au]) (by norm_num [box105] <;> linarith only [split2]) (by norm_num [box105] <;> linarith only [split101]) (by norm_num [box105] <;> linarith only [jl]) (by norm_num [box105] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price105))
      · rcases le_total a ((7/5):ℝ) with split107|split107
        · rcases le_total a ((4/5):ℝ) with split108|split108
          · rcases le_total a ((1/2):ℝ) with split109|split109
            · exact leaf (1/5) (1/2) 0 1 (467/500) box106
                  (by norm_num [box106] <;> linarith only [al]) (by norm_num [box106] <;> linarith only [split109]) (by norm_num [box106] <;> linarith only [split101]) (by norm_num [box106] <;> linarith only [split1]) (by norm_num [box106] <;> linarith only [jl]) (by norm_num [box106] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price106))
            · rcases le_total a ((13/20):ℝ) with split110|split110
              · exact leaf (1/2) (13/20) 0 1 (179/200) box107
                    (by norm_num [box107] <;> linarith only [split109]) (by norm_num [box107] <;> linarith only [split110]) (by norm_num [box107] <;> linarith only [split101]) (by norm_num [box107] <;> linarith only [split1]) (by norm_num [box107] <;> linarith only [jl]) (by norm_num [box107] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price107))
              · exact leaf (13/20) (4/5) 0 1 (211/250) box108
                    (by norm_num [box108] <;> linarith only [split110]) (by norm_num [box108] <;> linarith only [split108]) (by norm_num [box108] <;> linarith only [split101]) (by norm_num [box108] <;> linarith only [split1]) (by norm_num [box108] <;> linarith only [jl]) (by norm_num [box108] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price108))
          · rcases le_total a ((11/10):ℝ) with split111|split111
            · exact leaf (4/5) (11/10) 0 1 (359/500) box109
                  (by norm_num [box109] <;> linarith only [split108]) (by norm_num [box109] <;> linarith only [split111]) (by norm_num [box109] <;> linarith only [split101]) (by norm_num [box109] <;> linarith only [split1]) (by norm_num [box109] <;> linarith only [jl]) (by norm_num [box109] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price109))
            · rcases le_total g ((107/40):ℝ) with split112|split112
              · exact leaf (11/10) (7/5) 0 1 (607/1000) box110
                    (by norm_num [box110] <;> linarith only [split111]) (by norm_num [box110] <;> linarith only [split107]) (by norm_num [box110] <;> linarith only [split101]) (by norm_num [box110] <;> linarith only [split112]) (by norm_num [box110] <;> linarith only [jl]) (by norm_num [box110] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price110))
              · exact leaf (11/10) (7/5) 0 1 (601/1000) box111
                    (by norm_num [box111] <;> linarith only [split111]) (by norm_num [box111] <;> linarith only [split107]) (by norm_num [box111] <;> linarith only [split112]) (by norm_num [box111] <;> linarith only [split1]) (by norm_num [box111] <;> linarith only [jl]) (by norm_num [box111] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price111))
        · rcases le_total a ((9/5):ℝ) with split113|split113
          · rcases le_total a ((8/5):ℝ) with split114|split114
            · exact leaf (7/5) (8/5) 0 1 (537/1000) box112
                  (by norm_num [box112] <;> linarith only [split107]) (by norm_num [box112] <;> linarith only [split114]) (by norm_num [box112] <;> linarith only [split101]) (by norm_num [box112] <;> linarith only [split1]) (by norm_num [box112] <;> linarith only [jl]) (by norm_num [box112] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price112))
            · exact leaf (8/5) (9/5) 0 1 (97/200) box113
                  (by norm_num [box113] <;> linarith only [split114]) (by norm_num [box113] <;> linarith only [split113]) (by norm_num [box113] <;> linarith only [split101]) (by norm_num [box113] <;> linarith only [split1]) (by norm_num [box113] <;> linarith only [jl]) (by norm_num [box113] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price113))
          · exact leaf (9/5) (9/4) 0 1 (79/200) box114
                (by norm_num [box114] <;> linarith only [split113]) (by norm_num [box114] <;> linarith only [au]) (by norm_num [box114] <;> linarith only [split101]) (by norm_num [box114] <;> linarith only [split1]) (by norm_num [box114] <;> linarith only [jl]) (by norm_num [box114] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price114))
  · rcases le_total g ((77/20):ℝ) with split115|split115
    · rcases le_total g ((27/8):ℝ) with split116|split116
      · rcases le_total a ((7/5):ℝ) with split117|split117
        · rcases le_total a (1:ℝ) with split118|split118
          · rcases le_total a ((3/5):ℝ) with split119|split119
            · exact leaf (1/5) (3/5) 0 1 (449/500) box115
                  (by norm_num [box115] <;> linarith only [al]) (by norm_num [box115] <;> linarith only [split119]) (by norm_num [box115] <;> linarith only [split1]) (by norm_num [box115] <;> linarith only [split116]) (by norm_num [box115] <;> linarith only [jl]) (by norm_num [box115] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price115))
            · rcases le_total a ((4/5):ℝ) with split120|split120
              · rcases le_total a ((7/10):ℝ) with split121|split121
                · exact leaf (3/5) (7/10) 0 1 (173/200) box116
                      (by norm_num [box116] <;> linarith only [split119]) (by norm_num [box116] <;> linarith only [split121]) (by norm_num [box116] <;> linarith only [split1]) (by norm_num [box116] <;> linarith only [split116]) (by norm_num [box116] <;> linarith only [jl]) (by norm_num [box116] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price116))
                · exact leaf (7/10) (4/5) 0 1 (207/250) box117
                      (by norm_num [box117] <;> linarith only [split121]) (by norm_num [box117] <;> linarith only [split120]) (by norm_num [box117] <;> linarith only [split1]) (by norm_num [box117] <;> linarith only [split116]) (by norm_num [box117] <;> linarith only [jl]) (by norm_num [box117] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price117))
              · exact leaf (4/5) 1 0 1 (149/200) box118
                    (by norm_num [box118] <;> linarith only [split120]) (by norm_num [box118] <;> linarith only [split118]) (by norm_num [box118] <;> linarith only [split1]) (by norm_num [box118] <;> linarith only [split116]) (by norm_num [box118] <;> linarith only [jl]) (by norm_num [box118] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price118))
          · rcases le_total g ((1569/500):ℝ) with split122|split122
            · rcases le_total a ((6/5):ℝ) with split123|split123
              · exact leaf 1 (6/5) 0 1 (669/1000) box119
                    (by norm_num [box119] <;> linarith only [split118]) (by norm_num [box119] <;> linarith only [split123]) (by norm_num [box119] <;> linarith only [split1]) (by norm_num [box119] <;> linarith only [split122]) (by norm_num [box119] <;> linarith only [jl]) (by norm_num [box119] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price119))
              · rcases le_total a ((13/10):ℝ) with split124|split124
                · exact leaf (6/5) (13/10) 0 1 (63/100) box120
                      (by norm_num [box120] <;> linarith only [split123]) (by norm_num [box120] <;> linarith only [split124]) (by norm_num [box120] <;> linarith only [split1]) (by norm_num [box120] <;> linarith only [split122]) (by norm_num [box120] <;> linarith only [jl]) (by norm_num [box120] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price120))
                · exact leaf (13/10) (7/5) 0 1 (119/200) box121
                      (by norm_num [box121] <;> linarith only [split124]) (by norm_num [box121] <;> linarith only [split117]) (by norm_num [box121] <;> linarith only [split1]) (by norm_num [box121] <;> linarith only [split122]) (by norm_num [box121] <;> linarith only [jl]) (by norm_num [box121] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price121))
            · rcases le_total a ((6/5):ℝ) with split125|split125
              · exact leaf 1 (6/5) 0 1 (331/500) box122
                    (by norm_num [box122] <;> linarith only [split118]) (by norm_num [box122] <;> linarith only [split125]) (by norm_num [box122] <;> linarith only [split122]) (by norm_num [box122] <;> linarith only [split116]) (by norm_num [box122] <;> linarith only [jl]) (by norm_num [box122] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price122))
              · rcases le_total a ((13/10):ℝ) with split126|split126
                · exact leaf (6/5) (13/10) 0 1 (78/125) box123
                      (by norm_num [box123] <;> linarith only [split125]) (by norm_num [box123] <;> linarith only [split126]) (by norm_num [box123] <;> linarith only [split122]) (by norm_num [box123] <;> linarith only [split116]) (by norm_num [box123] <;> linarith only [jl]) (by norm_num [box123] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price123))
                · exact leaf (13/10) (7/5) 0 1 (589/1000) box124
                      (by norm_num [box124] <;> linarith only [split126]) (by norm_num [box124] <;> linarith only [split117]) (by norm_num [box124] <;> linarith only [split122]) (by norm_num [box124] <;> linarith only [split116]) (by norm_num [box124] <;> linarith only [jl]) (by norm_num [box124] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price124))
        · rcases le_total a ((9/5):ℝ) with split127|split127
          · rcases le_total a ((8/5):ℝ) with split128|split128
            · rcases le_total a ((3/2):ℝ) with split129|split129
              · exact leaf (7/5) (3/2) 0 1 (557/1000) box125
                    (by norm_num [box125] <;> linarith only [split117]) (by norm_num [box125] <;> linarith only [split129]) (by norm_num [box125] <;> linarith only [split1]) (by norm_num [box125] <;> linarith only [split116]) (by norm_num [box125] <;> linarith only [jl]) (by norm_num [box125] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price125))
              · exact leaf (3/2) (8/5) 0 1 (527/1000) box126
                    (by norm_num [box126] <;> linarith only [split129]) (by norm_num [box126] <;> linarith only [split128]) (by norm_num [box126] <;> linarith only [split1]) (by norm_num [box126] <;> linarith only [split116]) (by norm_num [box126] <;> linarith only [jl]) (by norm_num [box126] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price126))
            · exact leaf (8/5) (9/5) 0 1 (119/250) box127
                  (by norm_num [box127] <;> linarith only [split128]) (by norm_num [box127] <;> linarith only [split127]) (by norm_num [box127] <;> linarith only [split1]) (by norm_num [box127] <;> linarith only [split116]) (by norm_num [box127] <;> linarith only [jl]) (by norm_num [box127] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price127))
          · rcases le_total a ((81/40):ℝ) with split130|split130
            · exact leaf (9/5) (81/40) 0 1 (107/250) box128
                  (by norm_num [box128] <;> linarith only [split127]) (by norm_num [box128] <;> linarith only [split130]) (by norm_num [box128] <;> linarith only [split1]) (by norm_num [box128] <;> linarith only [split116]) (by norm_num [box128] <;> linarith only [jl]) (by norm_num [box128] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price128))
            · exact leaf (81/40) (9/4) 0 1 (97/250) box129
                  (by norm_num [box129] <;> linarith only [split130]) (by norm_num [box129] <;> linarith only [au]) (by norm_num [box129] <;> linarith only [split1]) (by norm_num [box129] <;> linarith only [split116]) (by norm_num [box129] <;> linarith only [jl]) (by norm_num [box129] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price129))
      · rcases le_total a ((7/5):ℝ) with split131|split131
        · rcases le_total a (1:ℝ) with split132|split132
          · rcases le_total g ((3613/1000):ℝ) with split133|split133
            · rcases le_total j ((23/100):ℝ) with split134|split134
              · exact leaf (1/5) 1 0 (23/100) (737/1000) box130
                    (by norm_num [box130] <;> linarith only [al]) (by norm_num [box130] <;> linarith only [split132]) (by norm_num [box130] <;> linarith only [split116]) (by norm_num [box130] <;> linarith only [split133]) (by norm_num [box130] <;> linarith only [jl]) (by norm_num [box130] <;> linarith only [split134])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price130))
              · rcases le_total j ((1/4):ℝ) with split135|split135
                · exact leaf (1/5) 1 (23/100) (1/4) (737/1000) box131
                      (by norm_num [box131] <;> linarith only [al]) (by norm_num [box131] <;> linarith only [split132]) (by norm_num [box131] <;> linarith only [split116]) (by norm_num [box131] <;> linarith only [split133]) (by norm_num [box131] <;> linarith only [split134]) (by norm_num [box131] <;> linarith only [split135])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price131))
                · rcases le_total a ((3/10):ℝ) with split136|split136
                  · exact leaf (1/5) (3/10) (1/4) 1 (481/500) box132
                        (by norm_num [box132] <;> linarith only [al]) (by norm_num [box132] <;> linarith only [split136]) (by norm_num [box132] <;> linarith only [split116]) (by norm_num [box132] <;> linarith only [split133]) (by norm_num [box132] <;> linarith only [split135]) (by norm_num [box132] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price132))
                  · rcases le_total a ((13/20):ℝ) with split137|split137
                    · exact leaf (3/10) (13/20) (1/4) 1 (219/250) box133
                          (by norm_num [box133] <;> linarith only [split136]) (by norm_num [box133] <;> linarith only [split137]) (by norm_num [box133] <;> linarith only [split116]) (by norm_num [box133] <;> linarith only [split133]) (by norm_num [box133] <;> linarith only [split135]) (by norm_num [box133] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price133))
                    · rcases le_total a ((33/40):ℝ) with split138|split138
                      · exact leaf (13/20) (33/40) (1/4) 1 (811/1000) box134
                            (by norm_num [box134] <;> linarith only [split137]) (by norm_num [box134] <;> linarith only [split138]) (by norm_num [box134] <;> linarith only [split116]) (by norm_num [box134] <;> linarith only [split133]) (by norm_num [box134] <;> linarith only [split135]) (by norm_num [box134] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price134))
                      · exact leaf (33/40) 1 (1/4) 1 (737/1000) box135
                            (by norm_num [box135] <;> linarith only [split138]) (by norm_num [box135] <;> linarith only [split132]) (by norm_num [box135] <;> linarith only [split116]) (by norm_num [box135] <;> linarith only [split133]) (by norm_num [box135] <;> linarith only [split135]) (by norm_num [box135] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price135))
            · rcases le_total j ((23/100):ℝ) with split139|split139
              · exact leaf (1/5) 1 0 (23/100) (73/100) box136
                    (by norm_num [box136] <;> linarith only [al]) (by norm_num [box136] <;> linarith only [split132]) (by norm_num [box136] <;> linarith only [split133]) (by norm_num [box136] <;> linarith only [split115]) (by norm_num [box136] <;> linarith only [jl]) (by norm_num [box136] <;> linarith only [split139])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price136))
              · rcases le_total j ((1/4):ℝ) with split140|split140
                · exact leaf (1/5) 1 (23/100) (1/4) (73/100) box137
                      (by norm_num [box137] <;> linarith only [al]) (by norm_num [box137] <;> linarith only [split132]) (by norm_num [box137] <;> linarith only [split133]) (by norm_num [box137] <;> linarith only [split115]) (by norm_num [box137] <;> linarith only [split139]) (by norm_num [box137] <;> linarith only [split140])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price137))
                · rcases le_total a ((3/10):ℝ) with split141|split141
                  · exact leaf (1/5) (3/10) (1/4) 1 (959/1000) box138
                        (by norm_num [box138] <;> linarith only [al]) (by norm_num [box138] <;> linarith only [split141]) (by norm_num [box138] <;> linarith only [split133]) (by norm_num [box138] <;> linarith only [split115]) (by norm_num [box138] <;> linarith only [split140]) (by norm_num [box138] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price138))
                  · rcases le_total j ((2/5):ℝ) with split142|split142
                    · exact leaf (3/10) 1 (1/4) (2/5) (73/100) box139
                          (by norm_num [box139] <;> linarith only [split141]) (by norm_num [box139] <;> linarith only [split132]) (by norm_num [box139] <;> linarith only [split133]) (by norm_num [box139] <;> linarith only [split115]) (by norm_num [box139] <;> linarith only [split140]) (by norm_num [box139] <;> linarith only [split142])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price139))
                    · rcases le_total j ((7/10):ℝ) with split143|split143
                      · rcases le_total a ((2/5):ℝ) with split144|split144
                        · exact leaf (3/10) (2/5) (2/5) (7/10) (47/50) box140
                              (by norm_num [box140] <;> linarith only [split141]) (by norm_num [box140] <;> linarith only [split144]) (by norm_num [box140] <;> linarith only [split133]) (by norm_num [box140] <;> linarith only [split115]) (by norm_num [box140] <;> linarith only [split142]) (by norm_num [box140] <;> linarith only [split143])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price140))
                        · rcases le_total a ((1/2):ℝ) with split145|split145
                          · exact leaf (2/5) (1/2) (2/5) (7/10) (183/200) box141
                                (by norm_num [box141] <;> linarith only [split144]) (by norm_num [box141] <;> linarith only [split145]) (by norm_num [box141] <;> linarith only [split133]) (by norm_num [box141] <;> linarith only [split115]) (by norm_num [box141] <;> linarith only [split142]) (by norm_num [box141] <;> linarith only [split143])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price141))
                          · rcases le_total a ((3/4):ℝ) with split146|split146
                            · exact leaf (1/2) (3/4) (2/5) (7/10) (833/1000) box142
                                  (by norm_num [box142] <;> linarith only [split145]) (by norm_num [box142] <;> linarith only [split146]) (by norm_num [box142] <;> linarith only [split133]) (by norm_num [box142] <;> linarith only [split115]) (by norm_num [box142] <;> linarith only [split142]) (by norm_num [box142] <;> linarith only [split143])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price142))
                            · rcases le_total a ((7/8):ℝ) with split147|split147
                              · rcases le_total a ((813/1000):ℝ) with split148|split148
                                · exact leaf (3/4) (813/1000) (2/5) (7/10) (101/125) box143
                                      (by norm_num [box143] <;> linarith only [split146]) (by norm_num [box143] <;> linarith only [split148]) (by norm_num [box143] <;> linarith only [split133]) (by norm_num [box143] <;> linarith only [split115]) (by norm_num [box143] <;> linarith only [split142]) (by norm_num [box143] <;> linarith only [split143])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price143))
                                · exact leaf (813/1000) (7/8) (2/5) (7/10) (783/1000) box144
                                      (by norm_num [box144] <;> linarith only [split148]) (by norm_num [box144] <;> linarith only [split147]) (by norm_num [box144] <;> linarith only [split133]) (by norm_num [box144] <;> linarith only [split115]) (by norm_num [box144] <;> linarith only [split142]) (by norm_num [box144] <;> linarith only [split143])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price144))
                              · rcases le_total a ((469/500):ℝ) with split149|split149
                                · exact leaf (7/8) (469/500) (2/5) (7/10) (189/250) box145
                                      (by norm_num [box145] <;> linarith only [split147]) (by norm_num [box145] <;> linarith only [split149]) (by norm_num [box145] <;> linarith only [split133]) (by norm_num [box145] <;> linarith only [split115]) (by norm_num [box145] <;> linarith only [split142]) (by norm_num [box145] <;> linarith only [split143])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price145))
                                · exact leaf (469/500) 1 (2/5) (7/10) (73/100) box146
                                      (by norm_num [box146] <;> linarith only [split149]) (by norm_num [box146] <;> linarith only [split132]) (by norm_num [box146] <;> linarith only [split133]) (by norm_num [box146] <;> linarith only [split115]) (by norm_num [box146] <;> linarith only [split142]) (by norm_num [box146] <;> linarith only [split143])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price146))
                      · exact leaf (3/10) 1 (7/10) 1 (73/100) box147
                            (by norm_num [box147] <;> linarith only [split141]) (by norm_num [box147] <;> linarith only [split132]) (by norm_num [box147] <;> linarith only [split133]) (by norm_num [box147] <;> linarith only [split115]) (by norm_num [box147] <;> linarith only [split143]) (by norm_num [box147] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
          · rcases le_total g ((3613/1000):ℝ) with split150|split150
            · rcases le_total a ((6/5):ℝ) with split151|split151
              · rcases le_total a ((11/10):ℝ) with split152|split152
                · exact leaf 1 (11/10) 0 1 (139/200) box148
                      (by norm_num [box148] <;> linarith only [split132]) (by norm_num [box148] <;> linarith only [split152]) (by norm_num [box148] <;> linarith only [split116]) (by norm_num [box148] <;> linarith only [split150]) (by norm_num [box148] <;> linarith only [jl]) (by norm_num [box148] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price148))
                · rcases le_total g ((1747/500):ℝ) with split153|split153
                  · exact leaf (11/10) (6/5) 0 1 (329/500) box149
                        (by norm_num [box149] <;> linarith only [split152]) (by norm_num [box149] <;> linarith only [split151]) (by norm_num [box149] <;> linarith only [split116]) (by norm_num [box149] <;> linarith only [split153]) (by norm_num [box149] <;> linarith only [jl]) (by norm_num [box149] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price149))
                  · exact leaf (11/10) (6/5) 0 1 (131/200) box150
                        (by norm_num [box150] <;> linarith only [split152]) (by norm_num [box150] <;> linarith only [split151]) (by norm_num [box150] <;> linarith only [split153]) (by norm_num [box150] <;> linarith only [split150]) (by norm_num [box150] <;> linarith only [jl]) (by norm_num [box150] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price150))
              · rcases le_total a ((13/10):ℝ) with split154|split154
                · rcases le_total g ((1747/500):ℝ) with split155|split155
                  · rcases le_total a ((5/4):ℝ) with split156|split156
                    · exact leaf (6/5) (5/4) 0 1 (639/1000) box151
                          (by norm_num [box151] <;> linarith only [split151]) (by norm_num [box151] <;> linarith only [split156]) (by norm_num [box151] <;> linarith only [split116]) (by norm_num [box151] <;> linarith only [split155]) (by norm_num [box151] <;> linarith only [jl]) (by norm_num [box151] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price151))
                    · exact leaf (5/4) (13/10) 0 1 (621/1000) box152
                          (by norm_num [box152] <;> linarith only [split156]) (by norm_num [box152] <;> linarith only [split154]) (by norm_num [box152] <;> linarith only [split116]) (by norm_num [box152] <;> linarith only [split155]) (by norm_num [box152] <;> linarith only [jl]) (by norm_num [box152] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price152))
                  · rcases le_total a ((5/4):ℝ) with split157|split157
                    · exact leaf (6/5) (5/4) 0 1 (159/250) box153
                          (by norm_num [box153] <;> linarith only [split151]) (by norm_num [box153] <;> linarith only [split157]) (by norm_num [box153] <;> linarith only [split155]) (by norm_num [box153] <;> linarith only [split150]) (by norm_num [box153] <;> linarith only [jl]) (by norm_num [box153] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price153))
                    · rcases le_total g ((1777/500):ℝ) with split158|split158
                      · exact leaf (5/4) (13/10) 0 1 (619/1000) box154
                            (by norm_num [box154] <;> linarith only [split157]) (by norm_num [box154] <;> linarith only [split154]) (by norm_num [box154] <;> linarith only [split155]) (by norm_num [box154] <;> linarith only [split158]) (by norm_num [box154] <;> linarith only [jl]) (by norm_num [box154] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price154))
                      · rcases le_total j ((23/100):ℝ) with split159|split159
                        · exact leaf (5/4) (13/10) 0 (23/100) (309/500) box155
                              (by norm_num [box155] <;> linarith only [split157]) (by norm_num [box155] <;> linarith only [split154]) (by norm_num [box155] <;> linarith only [split158]) (by norm_num [box155] <;> linarith only [split150]) (by norm_num [box155] <;> linarith only [jl]) (by norm_num [box155] <;> linarith only [split159])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price155))
                        · rcases le_total j ((123/200):ℝ) with split160|split160
                          · rcases le_total j ((1/4):ℝ) with split161|split161
                            · exact leaf (5/4) (13/10) (23/100) (1/4) (309/500) box156
                                  (by norm_num [box156] <;> linarith only [split157]) (by norm_num [box156] <;> linarith only [split154]) (by norm_num [box156] <;> linarith only [split158]) (by norm_num [box156] <;> linarith only [split150]) (by norm_num [box156] <;> linarith only [split159]) (by norm_num [box156] <;> linarith only [split161])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price156))
                            · rcases le_total j ((2/5):ℝ) with split162|split162
                              · exact leaf (5/4) (13/10) (1/4) (2/5) (309/500) box157
                                    (by norm_num [box157] <;> linarith only [split157]) (by norm_num [box157] <;> linarith only [split154]) (by norm_num [box157] <;> linarith only [split158]) (by norm_num [box157] <;> linarith only [split150]) (by norm_num [box157] <;> linarith only [split161]) (by norm_num [box157] <;> linarith only [split162])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price157))
                              · rcases le_total a ((51/40):ℝ) with split163|split163
                                · exact leaf (5/4) (51/40) (2/5) (123/200) (627/1000) box158
                                      (by norm_num [box158] <;> linarith only [split157]) (by norm_num [box158] <;> linarith only [split163]) (by norm_num [box158] <;> linarith only [split158]) (by norm_num [box158] <;> linarith only [split150]) (by norm_num [box158] <;> linarith only [split162]) (by norm_num [box158] <;> linarith only [split160])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price158))
                                · exact leaf (51/40) (13/10) (2/5) (123/200) (309/500) box159
                                      (by norm_num [box159] <;> linarith only [split163]) (by norm_num [box159] <;> linarith only [split154]) (by norm_num [box159] <;> linarith only [split158]) (by norm_num [box159] <;> linarith only [split150]) (by norm_num [box159] <;> linarith only [split162]) (by norm_num [box159] <;> linarith only [split160])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price159))
                          · exact leaf (5/4) (13/10) (123/200) 1 (309/500) box160
                                (by norm_num [box160] <;> linarith only [split157]) (by norm_num [box160] <;> linarith only [split154]) (by norm_num [box160] <;> linarith only [split158]) (by norm_num [box160] <;> linarith only [split150]) (by norm_num [box160] <;> linarith only [split160]) (by norm_num [box160] <;> linarith only [ju])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                · rcases le_total a ((27/20):ℝ) with split164|split164
                  · rcases le_total g ((1747/500):ℝ) with split165|split165
                    · exact leaf (13/10) (27/20) 0 1 (603/1000) box161
                          (by norm_num [box161] <;> linarith only [split154]) (by norm_num [box161] <;> linarith only [split164]) (by norm_num [box161] <;> linarith only [split116]) (by norm_num [box161] <;> linarith only [split165]) (by norm_num [box161] <;> linarith only [jl]) (by norm_num [box161] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price161))
                    · rcases le_total a ((53/40):ℝ) with split166|split166
                      · exact leaf (13/10) (53/40) 0 1 (609/1000) box162
                            (by norm_num [box162] <;> linarith only [split154]) (by norm_num [box162] <;> linarith only [split166]) (by norm_num [box162] <;> linarith only [split165]) (by norm_num [box162] <;> linarith only [split150]) (by norm_num [box162] <;> linarith only [jl]) (by norm_num [box162] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price162))
                      · exact leaf (53/40) (27/20) 0 1 (3/5) box163
                            (by norm_num [box163] <;> linarith only [split166]) (by norm_num [box163] <;> linarith only [split164]) (by norm_num [box163] <;> linarith only [split165]) (by norm_num [box163] <;> linarith only [split150]) (by norm_num [box163] <;> linarith only [jl]) (by norm_num [box163] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price163))
                  · exact leaf (27/20) (7/5) 0 1 (583/1000) box164
                        (by norm_num [box164] <;> linarith only [split164]) (by norm_num [box164] <;> linarith only [split131]) (by norm_num [box164] <;> linarith only [split116]) (by norm_num [box164] <;> linarith only [split150]) (by norm_num [box164] <;> linarith only [jl]) (by norm_num [box164] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price164))
            · rcases le_total a ((6/5):ℝ) with split167|split167
              · rcases le_total g ((933/250):ℝ) with split168|split168
                · rcases le_total a ((11/10):ℝ) with split169|split169
                  · exact leaf 1 (11/10) 0 1 (173/250) box165
                        (by norm_num [box165] <;> linarith only [split132]) (by norm_num [box165] <;> linarith only [split169]) (by norm_num [box165] <;> linarith only [split150]) (by norm_num [box165] <;> linarith only [split168]) (by norm_num [box165] <;> linarith only [jl]) (by norm_num [box165] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price165))
                  · rcases le_total a ((23/20):ℝ) with split170|split170
                    · exact leaf (11/10) (23/20) 0 1 (84/125) box166
                          (by norm_num [box166] <;> linarith only [split169]) (by norm_num [box166] <;> linarith only [split170]) (by norm_num [box166] <;> linarith only [split150]) (by norm_num [box166] <;> linarith only [split168]) (by norm_num [box166] <;> linarith only [jl]) (by norm_num [box166] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price166))
                    · exact leaf (23/20) (6/5) 0 1 (163/250) box167
                          (by norm_num [box167] <;> linarith only [split170]) (by norm_num [box167] <;> linarith only [split167]) (by norm_num [box167] <;> linarith only [split150]) (by norm_num [box167] <;> linarith only [split168]) (by norm_num [box167] <;> linarith only [jl]) (by norm_num [box167] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price167))
                · rcases le_total a ((11/10):ℝ) with split171|split171
                  · exact leaf 1 (11/10) 0 1 (86/125) box168
                        (by norm_num [box168] <;> linarith only [split132]) (by norm_num [box168] <;> linarith only [split171]) (by norm_num [box168] <;> linarith only [split168]) (by norm_num [box168] <;> linarith only [split115]) (by norm_num [box168] <;> linarith only [jl]) (by norm_num [box168] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price168))
                  · rcases le_total j ((23/100):ℝ) with split172|split172
                    · exact leaf (11/10) (6/5) 0 (23/100) (649/1000) box169
                          (by norm_num [box169] <;> linarith only [split171]) (by norm_num [box169] <;> linarith only [split167]) (by norm_num [box169] <;> linarith only [split168]) (by norm_num [box169] <;> linarith only [split115]) (by norm_num [box169] <;> linarith only [jl]) (by norm_num [box169] <;> linarith only [split172])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price169))
                    · rcases le_total j ((123/200):ℝ) with split173|split173
                      · rcases le_total j ((1/4):ℝ) with split174|split174
                        · exact leaf (11/10) (6/5) (23/100) (1/4) (649/1000) box170
                              (by norm_num [box170] <;> linarith only [split171]) (by norm_num [box170] <;> linarith only [split167]) (by norm_num [box170] <;> linarith only [split168]) (by norm_num [box170] <;> linarith only [split115]) (by norm_num [box170] <;> linarith only [split172]) (by norm_num [box170] <;> linarith only [split174])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price170))
                        · rcases le_total j ((2/5):ℝ) with split175|split175
                          · exact leaf (11/10) (6/5) (1/4) (2/5) (649/1000) box171
                                (by norm_num [box171] <;> linarith only [split171]) (by norm_num [box171] <;> linarith only [split167]) (by norm_num [box171] <;> linarith only [split168]) (by norm_num [box171] <;> linarith only [split115]) (by norm_num [box171] <;> linarith only [split174]) (by norm_num [box171] <;> linarith only [split175])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price171))
                          · rcases le_total g ((3791/1000):ℝ) with split176|split176
                            · rcases le_total a ((23/20):ℝ) with split177|split177
                              · exact leaf (11/10) (23/20) (2/5) (123/200) (67/100) box172
                                    (by norm_num [box172] <;> linarith only [split171]) (by norm_num [box172] <;> linarith only [split177]) (by norm_num [box172] <;> linarith only [split168]) (by norm_num [box172] <;> linarith only [split176]) (by norm_num [box172] <;> linarith only [split175]) (by norm_num [box172] <;> linarith only [split173])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price172))
                              · exact leaf (23/20) (6/5) (2/5) (123/200) (13/20) box173
                                    (by norm_num [box173] <;> linarith only [split177]) (by norm_num [box173] <;> linarith only [split167]) (by norm_num [box173] <;> linarith only [split168]) (by norm_num [box173] <;> linarith only [split176]) (by norm_num [box173] <;> linarith only [split175]) (by norm_num [box173] <;> linarith only [split173])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price173))
                            · rcases le_total a ((23/20):ℝ) with split178|split178
                              · exact leaf (11/10) (23/20) (2/5) (123/200) (167/250) box174
                                    (by norm_num [box174] <;> linarith only [split171]) (by norm_num [box174] <;> linarith only [split178]) (by norm_num [box174] <;> linarith only [split176]) (by norm_num [box174] <;> linarith only [split115]) (by norm_num [box174] <;> linarith only [split175]) (by norm_num [box174] <;> linarith only [split173])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price174))
                              · exact leaf (23/20) (6/5) (2/5) (123/200) (649/1000) box175
                                    (by norm_num [box175] <;> linarith only [split178]) (by norm_num [box175] <;> linarith only [split167]) (by norm_num [box175] <;> linarith only [split176]) (by norm_num [box175] <;> linarith only [split115]) (by norm_num [box175] <;> linarith only [split175]) (by norm_num [box175] <;> linarith only [split173])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price175))
                      · exact leaf (11/10) (6/5) (123/200) 1 (649/1000) box176
                            (by norm_num [box176] <;> linarith only [split171]) (by norm_num [box176] <;> linarith only [split167]) (by norm_num [box176] <;> linarith only [split168]) (by norm_num [box176] <;> linarith only [split115]) (by norm_num [box176] <;> linarith only [split173]) (by norm_num [box176] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              · rcases le_total g ((933/250):ℝ) with split179|split179
                · rcases le_total a ((13/10):ℝ) with split180|split180
                  · rcases le_total j ((23/100):ℝ) with split181|split181
                    · exact leaf (6/5) (13/10) 0 (23/100) (123/200) box177
                          (by norm_num [box177] <;> linarith only [split167]) (by norm_num [box177] <;> linarith only [split180]) (by norm_num [box177] <;> linarith only [split150]) (by norm_num [box177] <;> linarith only [split179]) (by norm_num [box177] <;> linarith only [jl]) (by norm_num [box177] <;> linarith only [split181])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price177))
                    · rcases le_total j ((123/200):ℝ) with split182|split182
                      · rcases le_total j ((1/4):ℝ) with split183|split183
                        · exact leaf (6/5) (13/10) (23/100) (1/4) (123/200) box178
                              (by norm_num [box178] <;> linarith only [split167]) (by norm_num [box178] <;> linarith only [split180]) (by norm_num [box178] <;> linarith only [split150]) (by norm_num [box178] <;> linarith only [split179]) (by norm_num [box178] <;> linarith only [split181]) (by norm_num [box178] <;> linarith only [split183])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price178))
                        · rcases le_total j ((2/5):ℝ) with split184|split184
                          · exact leaf (6/5) (13/10) (1/4) (2/5) (123/200) box179
                                (by norm_num [box179] <;> linarith only [split167]) (by norm_num [box179] <;> linarith only [split180]) (by norm_num [box179] <;> linarith only [split150]) (by norm_num [box179] <;> linarith only [split179]) (by norm_num [box179] <;> linarith only [split183]) (by norm_num [box179] <;> linarith only [split184])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price179))
                          · rcases le_total g ((3673/1000):ℝ) with split185|split185
                            · rcases le_total a ((5/4):ℝ) with split186|split186
                              · exact leaf (6/5) (5/4) (2/5) (123/200) (127/200) box180
                                    (by norm_num [box180] <;> linarith only [split167]) (by norm_num [box180] <;> linarith only [split186]) (by norm_num [box180] <;> linarith only [split150]) (by norm_num [box180] <;> linarith only [split185]) (by norm_num [box180] <;> linarith only [split184]) (by norm_num [box180] <;> linarith only [split182])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price180))
                              · rcases le_total j ((127/250):ℝ) with split187|split187
                                · exact leaf (5/4) (13/10) (2/5) (127/250) (77/125) box181
                                      (by norm_num [box181] <;> linarith only [split186]) (by norm_num [box181] <;> linarith only [split180]) (by norm_num [box181] <;> linarith only [split150]) (by norm_num [box181] <;> linarith only [split185]) (by norm_num [box181] <;> linarith only [split184]) (by norm_num [box181] <;> linarith only [split187])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price181))
                                · rcases le_total j ((281/500):ℝ) with split188|split188
                                  · rcases le_total g ((3643/1000):ℝ) with split189|split189
                                    · rcases le_total a ((51/40):ℝ) with split190|split190
                                      · exact leaf (5/4) (51/40) (127/250) (281/500) (313/500) box182
                                            (by norm_num [box182] <;> linarith only [split186]) (by norm_num [box182] <;> linarith only [split190]) (by norm_num [box182] <;> linarith only [split150]) (by norm_num [box182] <;> linarith only [split189]) (by norm_num [box182] <;> linarith only [split187]) (by norm_num [box182] <;> linarith only [split188])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price182))
                                      · exact leaf (51/40) (13/10) (127/250) (281/500) (617/1000) box183
                                            (by norm_num [box183] <;> linarith only [split190]) (by norm_num [box183] <;> linarith only [split180]) (by norm_num [box183] <;> linarith only [split150]) (by norm_num [box183] <;> linarith only [split189]) (by norm_num [box183] <;> linarith only [split187]) (by norm_num [box183] <;> linarith only [split188])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price183))
                                    · rcases le_total a ((51/40):ℝ) with split191|split191
                                      · exact leaf (5/4) (51/40) (127/250) (281/500) (5/8) box184
                                            (by norm_num [box184] <;> linarith only [split186]) (by norm_num [box184] <;> linarith only [split191]) (by norm_num [box184] <;> linarith only [split189]) (by norm_num [box184] <;> linarith only [split185]) (by norm_num [box184] <;> linarith only [split187]) (by norm_num [box184] <;> linarith only [split188])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price184))
                                      · exact leaf (51/40) (13/10) (127/250) (281/500) (77/125) box185
                                            (by norm_num [box185] <;> linarith only [split191]) (by norm_num [box185] <;> linarith only [split180]) (by norm_num [box185] <;> linarith only [split189]) (by norm_num [box185] <;> linarith only [split185]) (by norm_num [box185] <;> linarith only [split187]) (by norm_num [box185] <;> linarith only [split188])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price185))
                                  · exact leaf (5/4) (13/10) (281/500) (123/200) (77/125) box186
                                        (by norm_num [box186] <;> linarith only [split186]) (by norm_num [box186] <;> linarith only [split180]) (by norm_num [box186] <;> linarith only [split150]) (by norm_num [box186] <;> linarith only [split185]) (by norm_num [box186] <;> linarith only [split188]) (by norm_num [box186] <;> linarith only [split182])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                            · rcases le_total a ((5/4):ℝ) with split192|split192
                              · exact leaf (6/5) (5/4) (2/5) (123/200) (633/1000) box187
                                    (by norm_num [box187] <;> linarith only [split167]) (by norm_num [box187] <;> linarith only [split192]) (by norm_num [box187] <;> linarith only [split185]) (by norm_num [box187] <;> linarith only [split179]) (by norm_num [box187] <;> linarith only [split184]) (by norm_num [box187] <;> linarith only [split182])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price187))
                              · rcases le_total j ((127/250):ℝ) with split193|split193
                                · exact leaf (5/4) (13/10) (2/5) (127/250) (123/200) box188
                                      (by norm_num [box188] <;> linarith only [split192]) (by norm_num [box188] <;> linarith only [split180]) (by norm_num [box188] <;> linarith only [split185]) (by norm_num [box188] <;> linarith only [split179]) (by norm_num [box188] <;> linarith only [split184]) (by norm_num [box188] <;> linarith only [split193])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price188))
                                · rcases le_total g ((3703/1000):ℝ) with split194|split194
                                  · rcases le_total j ((281/500):ℝ) with split195|split195
                                    · rcases le_total a ((51/40):ℝ) with split196|split196
                                      · exact leaf (5/4) (51/40) (127/250) (281/500) (78/125) box189
                                            (by norm_num [box189] <;> linarith only [split192]) (by norm_num [box189] <;> linarith only [split196]) (by norm_num [box189] <;> linarith only [split185]) (by norm_num [box189] <;> linarith only [split194]) (by norm_num [box189] <;> linarith only [split193]) (by norm_num [box189] <;> linarith only [split195])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price189))
                                      · rcases le_total a ((161/125):ℝ) with split197|split197
                                        · exact leaf (51/40) (161/125) (127/250) (281/500) (31/50) box190
                                              (by norm_num [box190] <;> linarith only [split196]) (by norm_num [box190] <;> linarith only [split197]) (by norm_num [box190] <;> linarith only [split185]) (by norm_num [box190] <;> linarith only [split194]) (by norm_num [box190] <;> linarith only [split193]) (by norm_num [box190] <;> linarith only [split195])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price190))
                                        · exact leaf (161/125) (13/10) (127/250) (281/500) (123/200) box191
                                              (by norm_num [box191] <;> linarith only [split197]) (by norm_num [box191] <;> linarith only [split180]) (by norm_num [box191] <;> linarith only [split185]) (by norm_num [box191] <;> linarith only [split194]) (by norm_num [box191] <;> linarith only [split193]) (by norm_num [box191] <;> linarith only [split195])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price191))
                                    · exact leaf (5/4) (13/10) (281/500) (123/200) (123/200) box192
                                          (by norm_num [box192] <;> linarith only [split192]) (by norm_num [box192] <;> linarith only [split180]) (by norm_num [box192] <;> linarith only [split185]) (by norm_num [box192] <;> linarith only [split194]) (by norm_num [box192] <;> linarith only [split195]) (by norm_num [box192] <;> linarith only [split182])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                  · rcases le_total a ((51/40):ℝ) with split198|split198
                                    · exact leaf (5/4) (51/40) (127/250) (123/200) (78/125) box193
                                          (by norm_num [box193] <;> linarith only [split192]) (by norm_num [box193] <;> linarith only [split198]) (by norm_num [box193] <;> linarith only [split194]) (by norm_num [box193] <;> linarith only [split179]) (by norm_num [box193] <;> linarith only [split193]) (by norm_num [box193] <;> linarith only [split182])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price193))
                                    · rcases le_total j ((281/500):ℝ) with split199|split199
                                      · rcases le_total a ((161/125):ℝ) with split200|split200
                                        · exact leaf (51/40) (161/125) (127/250) (281/500) (619/1000) box194
                                              (by norm_num [box194] <;> linarith only [split198]) (by norm_num [box194] <;> linarith only [split200]) (by norm_num [box194] <;> linarith only [split194]) (by norm_num [box194] <;> linarith only [split179]) (by norm_num [box194] <;> linarith only [split193]) (by norm_num [box194] <;> linarith only [split199])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price194))
                                        · exact leaf (161/125) (13/10) (127/250) (281/500) (123/200) box195
                                              (by norm_num [box195] <;> linarith only [split200]) (by norm_num [box195] <;> linarith only [split180]) (by norm_num [box195] <;> linarith only [split194]) (by norm_num [box195] <;> linarith only [split179]) (by norm_num [box195] <;> linarith only [split193]) (by norm_num [box195] <;> linarith only [split199])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price195))
                                      · exact leaf (51/40) (13/10) (281/500) (123/200) (123/200) box196
                                            (by norm_num [box196] <;> linarith only [split198]) (by norm_num [box196] <;> linarith only [split180]) (by norm_num [box196] <;> linarith only [split194]) (by norm_num [box196] <;> linarith only [split179]) (by norm_num [box196] <;> linarith only [split199]) (by norm_num [box196] <;> linarith only [split182])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                      · exact leaf (6/5) (13/10) (123/200) 1 (123/200) box197
                            (by norm_num [box197] <;> linarith only [split167]) (by norm_num [box197] <;> linarith only [split180]) (by norm_num [box197] <;> linarith only [split150]) (by norm_num [box197] <;> linarith only [split179]) (by norm_num [box197] <;> linarith only [split182]) (by norm_num [box197] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                  · rcases le_total a ((27/20):ℝ) with split201|split201
                    · rcases le_total a ((53/40):ℝ) with split202|split202
                      · rcases le_total g ((3673/1000):ℝ) with split203|split203
                        · exact leaf (13/10) (53/40) 0 1 (607/1000) box198
                              (by norm_num [box198] <;> linarith only [split180]) (by norm_num [box198] <;> linarith only [split202]) (by norm_num [box198] <;> linarith only [split150]) (by norm_num [box198] <;> linarith only [split203]) (by norm_num [box198] <;> linarith only [jl]) (by norm_num [box198] <;> linarith only [ju])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price198))
                        · exact leaf (13/10) (53/40) 0 1 (303/500) box199
                              (by norm_num [box199] <;> linarith only [split180]) (by norm_num [box199] <;> linarith only [split202]) (by norm_num [box199] <;> linarith only [split203]) (by norm_num [box199] <;> linarith only [split179]) (by norm_num [box199] <;> linarith only [jl]) (by norm_num [box199] <;> linarith only [ju])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price199))
                      · exact leaf (53/40) (27/20) 0 1 (597/1000) box200
                            (by norm_num [box200] <;> linarith only [split202]) (by norm_num [box200] <;> linarith only [split201]) (by norm_num [box200] <;> linarith only [split150]) (by norm_num [box200] <;> linarith only [split179]) (by norm_num [box200] <;> linarith only [jl]) (by norm_num [box200] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price200))
                    · exact leaf (27/20) (7/5) 0 1 (29/50) box201
                          (by norm_num [box201] <;> linarith only [split201]) (by norm_num [box201] <;> linarith only [split131]) (by norm_num [box201] <;> linarith only [split150]) (by norm_num [box201] <;> linarith only [split179]) (by norm_num [box201] <;> linarith only [jl]) (by norm_num [box201] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price201))
                · rcases le_total a ((13/10):ℝ) with split204|split204
                  · rcases le_total j ((23/100):ℝ) with split205|split205
                    · exact leaf (6/5) (13/10) 0 (23/100) (153/250) box202
                          (by norm_num [box202] <;> linarith only [split167]) (by norm_num [box202] <;> linarith only [split204]) (by norm_num [box202] <;> linarith only [split179]) (by norm_num [box202] <;> linarith only [split115]) (by norm_num [box202] <;> linarith only [jl]) (by norm_num [box202] <;> linarith only [split205])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price202))
                    · rcases le_total j ((123/200):ℝ) with split206|split206
                      · rcases le_total j ((1/4):ℝ) with split207|split207
                        · exact leaf (6/5) (13/10) (23/100) (1/4) (153/250) box203
                              (by norm_num [box203] <;> linarith only [split167]) (by norm_num [box203] <;> linarith only [split204]) (by norm_num [box203] <;> linarith only [split179]) (by norm_num [box203] <;> linarith only [split115]) (by norm_num [box203] <;> linarith only [split205]) (by norm_num [box203] <;> linarith only [split207])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price203))
                        · rcases le_total j ((2/5):ℝ) with split208|split208
                          · exact leaf (6/5) (13/10) (1/4) (2/5) (153/250) box204
                                (by norm_num [box204] <;> linarith only [split167]) (by norm_num [box204] <;> linarith only [split204]) (by norm_num [box204] <;> linarith only [split179]) (by norm_num [box204] <;> linarith only [split115]) (by norm_num [box204] <;> linarith only [split207]) (by norm_num [box204] <;> linarith only [split208])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price204))
                          · rcases le_total g ((3791/1000):ℝ) with split209|split209
                            · rcases le_total a ((5/4):ℝ) with split210|split210
                              · rcases le_total j ((127/250):ℝ) with split211|split211
                                · exact leaf (6/5) (5/4) (2/5) (127/250) (631/1000) box205
                                      (by norm_num [box205] <;> linarith only [split167]) (by norm_num [box205] <;> linarith only [split210]) (by norm_num [box205] <;> linarith only [split179]) (by norm_num [box205] <;> linarith only [split209]) (by norm_num [box205] <;> linarith only [split208]) (by norm_num [box205] <;> linarith only [split211])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price205))
                                · rcases le_total g ((1881/500):ℝ) with split212|split212
                                  · exact leaf (6/5) (5/4) (127/250) (123/200) (79/125) box206
                                        (by norm_num [box206] <;> linarith only [split167]) (by norm_num [box206] <;> linarith only [split210]) (by norm_num [box206] <;> linarith only [split179]) (by norm_num [box206] <;> linarith only [split212]) (by norm_num [box206] <;> linarith only [split211]) (by norm_num [box206] <;> linarith only [split206])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price206))
                                  · exact leaf (6/5) (5/4) (127/250) (123/200) (631/1000) box207
                                        (by norm_num [box207] <;> linarith only [split167]) (by norm_num [box207] <;> linarith only [split210]) (by norm_num [box207] <;> linarith only [split212]) (by norm_num [box207] <;> linarith only [split209]) (by norm_num [box207] <;> linarith only [split211]) (by norm_num [box207] <;> linarith only [split206])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price207))
                              · rcases le_total j ((127/250):ℝ) with split213|split213
                                · exact leaf (5/4) (13/10) (2/5) (127/250) (613/1000) box208
                                      (by norm_num [box208] <;> linarith only [split210]) (by norm_num [box208] <;> linarith only [split204]) (by norm_num [box208] <;> linarith only [split179]) (by norm_num [box208] <;> linarith only [split209]) (by norm_num [box208] <;> linarith only [split208]) (by norm_num [box208] <;> linarith only [split213])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price208))
                                · rcases le_total g ((1881/500):ℝ) with split214|split214
                                  · rcases le_total a ((51/40):ℝ) with split215|split215
                                    · exact leaf (5/4) (51/40) (127/250) (123/200) (623/1000) box209
                                          (by norm_num [box209] <;> linarith only [split210]) (by norm_num [box209] <;> linarith only [split215]) (by norm_num [box209] <;> linarith only [split179]) (by norm_num [box209] <;> linarith only [split214]) (by norm_num [box209] <;> linarith only [split213]) (by norm_num [box209] <;> linarith only [split206])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price209))
                                    · rcases le_total a ((161/125):ℝ) with split216|split216
                                      · exact leaf (51/40) (161/125) (127/250) (123/200) (309/500) box210
                                            (by norm_num [box210] <;> linarith only [split215]) (by norm_num [box210] <;> linarith only [split216]) (by norm_num [box210] <;> linarith only [split179]) (by norm_num [box210] <;> linarith only [split214]) (by norm_num [box210] <;> linarith only [split213]) (by norm_num [box210] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price210))
                                      · exact leaf (161/125) (13/10) (127/250) (123/200) (307/500) box211
                                            (by norm_num [box211] <;> linarith only [split216]) (by norm_num [box211] <;> linarith only [split204]) (by norm_num [box211] <;> linarith only [split179]) (by norm_num [box211] <;> linarith only [split214]) (by norm_num [box211] <;> linarith only [split213]) (by norm_num [box211] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price211))
                                  · rcases le_total a ((51/40):ℝ) with split217|split217
                                    · exact leaf (5/4) (51/40) (127/250) (123/200) (311/500) box212
                                          (by norm_num [box212] <;> linarith only [split210]) (by norm_num [box212] <;> linarith only [split217]) (by norm_num [box212] <;> linarith only [split214]) (by norm_num [box212] <;> linarith only [split209]) (by norm_num [box212] <;> linarith only [split213]) (by norm_num [box212] <;> linarith only [split206])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price212))
                                    · rcases le_total a ((161/125):ℝ) with split218|split218
                                      · exact leaf (51/40) (161/125) (127/250) (123/200) (309/500) box213
                                            (by norm_num [box213] <;> linarith only [split217]) (by norm_num [box213] <;> linarith only [split218]) (by norm_num [box213] <;> linarith only [split214]) (by norm_num [box213] <;> linarith only [split209]) (by norm_num [box213] <;> linarith only [split213]) (by norm_num [box213] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price213))
                                      · exact leaf (161/125) (13/10) (127/250) (123/200) (613/1000) box214
                                            (by norm_num [box214] <;> linarith only [split218]) (by norm_num [box214] <;> linarith only [split204]) (by norm_num [box214] <;> linarith only [split214]) (by norm_num [box214] <;> linarith only [split209]) (by norm_num [box214] <;> linarith only [split213]) (by norm_num [box214] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price214))
                            · rcases le_total j ((127/250):ℝ) with split219|split219
                              · exact leaf (6/5) (13/10) (2/5) (127/250) (153/250) box215
                                    (by norm_num [box215] <;> linarith only [split167]) (by norm_num [box215] <;> linarith only [split204]) (by norm_num [box215] <;> linarith only [split209]) (by norm_num [box215] <;> linarith only [split115]) (by norm_num [box215] <;> linarith only [split208]) (by norm_num [box215] <;> linarith only [split219])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price215))
                              · rcases le_total a ((5/4):ℝ) with split220|split220
                                · rcases le_total g ((3821/1000):ℝ) with split221|split221
                                  · exact leaf (6/5) (5/4) (127/250) (123/200) (631/1000) box216
                                        (by norm_num [box216] <;> linarith only [split167]) (by norm_num [box216] <;> linarith only [split220]) (by norm_num [box216] <;> linarith only [split209]) (by norm_num [box216] <;> linarith only [split221]) (by norm_num [box216] <;> linarith only [split219]) (by norm_num [box216] <;> linarith only [split206])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price216))
                                  · exact leaf (6/5) (5/4) (127/250) (123/200) (63/100) box217
                                        (by norm_num [box217] <;> linarith only [split167]) (by norm_num [box217] <;> linarith only [split220]) (by norm_num [box217] <;> linarith only [split221]) (by norm_num [box217] <;> linarith only [split115]) (by norm_num [box217] <;> linarith only [split219]) (by norm_num [box217] <;> linarith only [split206])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price217))
                                · rcases le_total g ((3821/1000):ℝ) with split222|split222
                                  · rcases le_total a ((51/40):ℝ) with split223|split223
                                    · rcases le_total g ((1903/500):ℝ) with split224|split224
                                      · exact leaf (5/4) (51/40) (127/250) (123/200) (311/500) box218
                                            (by norm_num [box218] <;> linarith only [split220]) (by norm_num [box218] <;> linarith only [split223]) (by norm_num [box218] <;> linarith only [split209]) (by norm_num [box218] <;> linarith only [split224]) (by norm_num [box218] <;> linarith only [split219]) (by norm_num [box218] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price218))
                                      · exact leaf (5/4) (51/40) (127/250) (123/200) (621/1000) box219
                                            (by norm_num [box219] <;> linarith only [split220]) (by norm_num [box219] <;> linarith only [split223]) (by norm_num [box219] <;> linarith only [split224]) (by norm_num [box219] <;> linarith only [split222]) (by norm_num [box219] <;> linarith only [split219]) (by norm_num [box219] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price219))
                                    · rcases le_total a ((161/125):ℝ) with split225|split225
                                      · rcases le_total g ((1903/500):ℝ) with split226|split226
                                        · exact leaf (51/40) (161/125) (127/250) (123/200) (617/1000) box220
                                              (by norm_num [box220] <;> linarith only [split223]) (by norm_num [box220] <;> linarith only [split225]) (by norm_num [box220] <;> linarith only [split209]) (by norm_num [box220] <;> linarith only [split226]) (by norm_num [box220] <;> linarith only [split219]) (by norm_num [box220] <;> linarith only [split206])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price220))
                                        · exact leaf (51/40) (161/125) (127/250) (123/200) (617/1000) box221
                                              (by norm_num [box221] <;> linarith only [split223]) (by norm_num [box221] <;> linarith only [split225]) (by norm_num [box221] <;> linarith only [split226]) (by norm_num [box221] <;> linarith only [split222]) (by norm_num [box221] <;> linarith only [split219]) (by norm_num [box221] <;> linarith only [split206])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price221))
                                      · exact leaf (161/125) (13/10) (127/250) (123/200) (153/250) box222
                                            (by norm_num [box222] <;> linarith only [split225]) (by norm_num [box222] <;> linarith only [split204]) (by norm_num [box222] <;> linarith only [split209]) (by norm_num [box222] <;> linarith only [split222]) (by norm_num [box222] <;> linarith only [split219]) (by norm_num [box222] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price222))
                                  · rcases le_total a ((51/40):ℝ) with split227|split227
                                    · exact leaf (5/4) (51/40) (127/250) (123/200) (621/1000) box223
                                          (by norm_num [box223] <;> linarith only [split220]) (by norm_num [box223] <;> linarith only [split227]) (by norm_num [box223] <;> linarith only [split222]) (by norm_num [box223] <;> linarith only [split115]) (by norm_num [box223] <;> linarith only [split219]) (by norm_num [box223] <;> linarith only [split206])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price223))
                                    · rcases le_total g ((959/250):ℝ) with split228|split228
                                      · rcases le_total a ((161/125):ℝ) with split229|split229
                                        · exact leaf (51/40) (161/125) (127/250) (123/200) (77/125) box224
                                              (by norm_num [box224] <;> linarith only [split227]) (by norm_num [box224] <;> linarith only [split229]) (by norm_num [box224] <;> linarith only [split222]) (by norm_num [box224] <;> linarith only [split228]) (by norm_num [box224] <;> linarith only [split219]) (by norm_num [box224] <;> linarith only [split206])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price224))
                                        · exact leaf (161/125) (13/10) (127/250) (123/200) (153/250) box225
                                              (by norm_num [box225] <;> linarith only [split229]) (by norm_num [box225] <;> linarith only [split204]) (by norm_num [box225] <;> linarith only [split222]) (by norm_num [box225] <;> linarith only [split228]) (by norm_num [box225] <;> linarith only [split219]) (by norm_num [box225] <;> linarith only [split206])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price225))
                                      · exact leaf (51/40) (13/10) (127/250) (123/200) (153/250) box226
                                            (by norm_num [box226] <;> linarith only [split227]) (by norm_num [box226] <;> linarith only [split204]) (by norm_num [box226] <;> linarith only [split228]) (by norm_num [box226] <;> linarith only [split115]) (by norm_num [box226] <;> linarith only [split219]) (by norm_num [box226] <;> linarith only [split206])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price226))
                      · exact leaf (6/5) (13/10) (123/200) 1 (153/250) box227
                            (by norm_num [box227] <;> linarith only [split167]) (by norm_num [box227] <;> linarith only [split204]) (by norm_num [box227] <;> linarith only [split179]) (by norm_num [box227] <;> linarith only [split115]) (by norm_num [box227] <;> linarith only [split206]) (by norm_num [box227] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                  · rcases le_total a ((27/20):ℝ) with split230|split230
                    · rcases le_total j ((23/100):ℝ) with split231|split231
                      · exact leaf (13/10) (27/20) 0 (23/100) (297/500) box228
                            (by norm_num [box228] <;> linarith only [split204]) (by norm_num [box228] <;> linarith only [split230]) (by norm_num [box228] <;> linarith only [split179]) (by norm_num [box228] <;> linarith only [split115]) (by norm_num [box228] <;> linarith only [jl]) (by norm_num [box228] <;> linarith only [split231])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price228))
                      · rcases le_total j ((123/200):ℝ) with split232|split232
                        · rcases le_total j ((1/4):ℝ) with split233|split233
                          · exact leaf (13/10) (27/20) (23/100) (1/4) (297/500) box229
                                (by norm_num [box229] <;> linarith only [split204]) (by norm_num [box229] <;> linarith only [split230]) (by norm_num [box229] <;> linarith only [split179]) (by norm_num [box229] <;> linarith only [split115]) (by norm_num [box229] <;> linarith only [split231]) (by norm_num [box229] <;> linarith only [split233])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price229))
                          · rcases le_total j ((2/5):ℝ) with split234|split234
                            · exact leaf (13/10) (27/20) (1/4) (2/5) (297/500) box230
                                  (by norm_num [box230] <;> linarith only [split204]) (by norm_num [box230] <;> linarith only [split230]) (by norm_num [box230] <;> linarith only [split179]) (by norm_num [box230] <;> linarith only [split115]) (by norm_num [box230] <;> linarith only [split233]) (by norm_num [box230] <;> linarith only [split234])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price230))
                            · rcases le_total g ((3791/1000):ℝ) with split235|split235
                              · rcases le_total a ((53/40):ℝ) with split236|split236
                                · rcases le_total a ((1313/1000):ℝ) with split237|split237
                                  · exact leaf (13/10) (1313/1000) (2/5) (123/200) (609/1000) box231
                                        (by norm_num [box231] <;> linarith only [split204]) (by norm_num [box231] <;> linarith only [split237]) (by norm_num [box231] <;> linarith only [split179]) (by norm_num [box231] <;> linarith only [split235]) (by norm_num [box231] <;> linarith only [split234]) (by norm_num [box231] <;> linarith only [split232])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price231))
                                  · exact leaf (1313/1000) (53/40) (2/5) (123/200) (151/250) box232
                                        (by norm_num [box232] <;> linarith only [split237]) (by norm_num [box232] <;> linarith only [split236]) (by norm_num [box232] <;> linarith only [split179]) (by norm_num [box232] <;> linarith only [split235]) (by norm_num [box232] <;> linarith only [split234]) (by norm_num [box232] <;> linarith only [split232])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price232))
                                · exact leaf (53/40) (27/20) (2/5) (123/200) (149/250) box233
                                      (by norm_num [box233] <;> linarith only [split236]) (by norm_num [box233] <;> linarith only [split230]) (by norm_num [box233] <;> linarith only [split179]) (by norm_num [box233] <;> linarith only [split235]) (by norm_num [box233] <;> linarith only [split234]) (by norm_num [box233] <;> linarith only [split232])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price233))
                              · rcases le_total a ((53/40):ℝ) with split238|split238
                                · rcases le_total j ((127/250):ℝ) with split239|split239
                                  · exact leaf (13/10) (53/40) (2/5) (127/250) (603/1000) box234
                                        (by norm_num [box234] <;> linarith only [split204]) (by norm_num [box234] <;> linarith only [split238]) (by norm_num [box234] <;> linarith only [split235]) (by norm_num [box234] <;> linarith only [split115]) (by norm_num [box234] <;> linarith only [split234]) (by norm_num [box234] <;> linarith only [split239])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price234))
                                  · rcases le_total g ((3821/1000):ℝ) with split240|split240
                                    · exact leaf (13/10) (53/40) (127/250) (123/200) (151/250) box235
                                          (by norm_num [box235] <;> linarith only [split204]) (by norm_num [box235] <;> linarith only [split238]) (by norm_num [box235] <;> linarith only [split235]) (by norm_num [box235] <;> linarith only [split240]) (by norm_num [box235] <;> linarith only [split239]) (by norm_num [box235] <;> linarith only [split232])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price235))
                                    · exact leaf (13/10) (53/40) (127/250) (123/200) (603/1000) box236
                                          (by norm_num [box236] <;> linarith only [split204]) (by norm_num [box236] <;> linarith only [split238]) (by norm_num [box236] <;> linarith only [split240]) (by norm_num [box236] <;> linarith only [split115]) (by norm_num [box236] <;> linarith only [split239]) (by norm_num [box236] <;> linarith only [split232])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price236))
                                · exact leaf (53/40) (27/20) (2/5) (123/200) (297/500) box237
                                      (by norm_num [box237] <;> linarith only [split238]) (by norm_num [box237] <;> linarith only [split230]) (by norm_num [box237] <;> linarith only [split235]) (by norm_num [box237] <;> linarith only [split115]) (by norm_num [box237] <;> linarith only [split234]) (by norm_num [box237] <;> linarith only [split232])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price237))
                        · exact leaf (13/10) (27/20) (123/200) 1 (297/500) box238
                              (by norm_num [box238] <;> linarith only [split204]) (by norm_num [box238] <;> linarith only [split230]) (by norm_num [box238] <;> linarith only [split179]) (by norm_num [box238] <;> linarith only [split115]) (by norm_num [box238] <;> linarith only [split232]) (by norm_num [box238] <;> linarith only [ju])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    · rcases le_total a ((11/8):ℝ) with split241|split241
                      · exact leaf (27/20) (11/8) 0 1 (293/500) box239
                            (by norm_num [box239] <;> linarith only [split230]) (by norm_num [box239] <;> linarith only [split241]) (by norm_num [box239] <;> linarith only [split179]) (by norm_num [box239] <;> linarith only [split115]) (by norm_num [box239] <;> linarith only [jl]) (by norm_num [box239] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price239))
                      · exact leaf (11/8) (7/5) 0 1 (289/500) box240
                            (by norm_num [box240] <;> linarith only [split241]) (by norm_num [box240] <;> linarith only [split131]) (by norm_num [box240] <;> linarith only [split179]) (by norm_num [box240] <;> linarith only [split115]) (by norm_num [box240] <;> linarith only [jl]) (by norm_num [box240] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price240))
        · rcases le_total a ((9/5):ℝ) with split242|split242
          · rcases le_total a ((8/5):ℝ) with split243|split243
            · rcases le_total g ((3613/1000):ℝ) with split244|split244
              · rcases le_total a ((3/2):ℝ) with split245|split245
                · exact leaf (7/5) (3/2) 0 1 (551/1000) box241
                      (by norm_num [box241] <;> linarith only [split131]) (by norm_num [box241] <;> linarith only [split245]) (by norm_num [box241] <;> linarith only [split116]) (by norm_num [box241] <;> linarith only [split244]) (by norm_num [box241] <;> linarith only [jl]) (by norm_num [box241] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price241))
                · exact leaf (3/2) (8/5) 0 1 (261/500) box242
                      (by norm_num [box242] <;> linarith only [split245]) (by norm_num [box242] <;> linarith only [split243]) (by norm_num [box242] <;> linarith only [split116]) (by norm_num [box242] <;> linarith only [split244]) (by norm_num [box242] <;> linarith only [jl]) (by norm_num [box242] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price242))
              · rcases le_total a ((3/2):ℝ) with split246|split246
                · rcases le_total g ((933/250):ℝ) with split247|split247
                  · exact leaf (7/5) (3/2) 0 1 (549/1000) box243
                        (by norm_num [box243] <;> linarith only [split131]) (by norm_num [box243] <;> linarith only [split246]) (by norm_num [box243] <;> linarith only [split244]) (by norm_num [box243] <;> linarith only [split247]) (by norm_num [box243] <;> linarith only [jl]) (by norm_num [box243] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price243))
                  · rcases le_total a ((29/20):ℝ) with split248|split248
                    · exact leaf (7/5) (29/20) 0 1 (281/500) box244
                          (by norm_num [box244] <;> linarith only [split131]) (by norm_num [box244] <;> linarith only [split248]) (by norm_num [box244] <;> linarith only [split247]) (by norm_num [box244] <;> linarith only [split115]) (by norm_num [box244] <;> linarith only [jl]) (by norm_num [box244] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price244))
                    · exact leaf (29/20) (3/2) 0 1 (273/500) box245
                          (by norm_num [box245] <;> linarith only [split248]) (by norm_num [box245] <;> linarith only [split246]) (by norm_num [box245] <;> linarith only [split247]) (by norm_num [box245] <;> linarith only [split115]) (by norm_num [box245] <;> linarith only [jl]) (by norm_num [box245] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price245))
                · rcases le_total a ((31/20):ℝ) with split249|split249
                  · exact leaf (3/2) (31/20) 0 1 (133/250) box246
                        (by norm_num [box246] <;> linarith only [split246]) (by norm_num [box246] <;> linarith only [split249]) (by norm_num [box246] <;> linarith only [split244]) (by norm_num [box246] <;> linarith only [split115]) (by norm_num [box246] <;> linarith only [jl]) (by norm_num [box246] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price246))
                  · exact leaf (31/20) (8/5) 0 1 (259/500) box247
                        (by norm_num [box247] <;> linarith only [split249]) (by norm_num [box247] <;> linarith only [split243]) (by norm_num [box247] <;> linarith only [split244]) (by norm_num [box247] <;> linarith only [split115]) (by norm_num [box247] <;> linarith only [jl]) (by norm_num [box247] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price247))
            · rcases le_total g ((3613/1000):ℝ) with split250|split250
              · exact leaf (8/5) (9/5) 0 1 (59/125) box248
                    (by norm_num [box248] <;> linarith only [split243]) (by norm_num [box248] <;> linarith only [split242]) (by norm_num [box248] <;> linarith only [split116]) (by norm_num [box248] <;> linarith only [split250]) (by norm_num [box248] <;> linarith only [jl]) (by norm_num [box248] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price248))
              · rcases le_total a ((17/10):ℝ) with split251|split251
                · exact leaf (8/5) (17/10) 0 1 (491/1000) box249
                      (by norm_num [box249] <;> linarith only [split243]) (by norm_num [box249] <;> linarith only [split251]) (by norm_num [box249] <;> linarith only [split250]) (by norm_num [box249] <;> linarith only [split115]) (by norm_num [box249] <;> linarith only [jl]) (by norm_num [box249] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price249))
                · exact leaf (17/10) (9/5) 0 1 (117/250) box250
                      (by norm_num [box250] <;> linarith only [split251]) (by norm_num [box250] <;> linarith only [split242]) (by norm_num [box250] <;> linarith only [split250]) (by norm_num [box250] <;> linarith only [split115]) (by norm_num [box250] <;> linarith only [jl]) (by norm_num [box250] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price250))
          · rcases le_total g ((3613/1000):ℝ) with split252|split252
            · rcases le_total a ((81/40):ℝ) with split253|split253
              · exact leaf (9/5) (81/40) 0 1 (53/125) box251
                    (by norm_num [box251] <;> linarith only [split242]) (by norm_num [box251] <;> linarith only [split253]) (by norm_num [box251] <;> linarith only [split116]) (by norm_num [box251] <;> linarith only [split252]) (by norm_num [box251] <;> linarith only [jl]) (by norm_num [box251] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price251))
              · exact leaf (81/40) (9/4) 0 1 (77/200) box252
                    (by norm_num [box252] <;> linarith only [split253]) (by norm_num [box252] <;> linarith only [au]) (by norm_num [box252] <;> linarith only [split116]) (by norm_num [box252] <;> linarith only [split252]) (by norm_num [box252] <;> linarith only [jl]) (by norm_num [box252] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price252))
            · rcases le_total a (2:ℝ) with split254|split254
              · rcases le_total a ((19/10):ℝ) with split255|split255
                · exact leaf (9/5) (19/10) 0 1 (223/500) box253
                      (by norm_num [box253] <;> linarith only [split242]) (by norm_num [box253] <;> linarith only [split255]) (by norm_num [box253] <;> linarith only [split252]) (by norm_num [box253] <;> linarith only [split115]) (by norm_num [box253] <;> linarith only [jl]) (by norm_num [box253] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price253))
                · exact leaf (19/10) 2 0 1 (213/500) box254
                      (by norm_num [box254] <;> linarith only [split255]) (by norm_num [box254] <;> linarith only [split254]) (by norm_num [box254] <;> linarith only [split252]) (by norm_num [box254] <;> linarith only [split115]) (by norm_num [box254] <;> linarith only [jl]) (by norm_num [box254] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price254))
              · rcases le_total g ((933/250):ℝ) with split256|split256
                · exact leaf 2 (9/4) 0 1 (48/125) box255
                      (by norm_num [box255] <;> linarith only [split254]) (by norm_num [box255] <;> linarith only [au]) (by norm_num [box255] <;> linarith only [split252]) (by norm_num [box255] <;> linarith only [split256]) (by norm_num [box255] <;> linarith only [jl]) (by norm_num [box255] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price255))
                · exact leaf 2 (9/4) 0 1 (191/500) box256
                      (by norm_num [box256] <;> linarith only [split254]) (by norm_num [box256] <;> linarith only [au]) (by norm_num [box256] <;> linarith only [split256]) (by norm_num [box256] <;> linarith only [split115]) (by norm_num [box256] <;> linarith only [jl]) (by norm_num [box256] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price256))
    · rcases le_total g ((173/40):ℝ) with split257|split257
      · rcases le_total a ((3/10):ℝ) with split258|split258
        · exact leaf (1/5) (3/10) 0 1 (191/200) box257
              (by norm_num [box257] <;> linarith only [al]) (by norm_num [box257] <;> linarith only [split258]) (by norm_num [box257] <;> linarith only [split115]) (by norm_num [box257] <;> linarith only [split257]) (by norm_num [box257] <;> linarith only [jl]) (by norm_num [box257] <;> linarith only [ju])
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price257))
        · rcases le_total a ((2/5):ℝ) with split259|split259
          · exact leaf (3/10) (2/5) 0 1 (933/1000) box258
                (by norm_num [box258] <;> linarith only [split258]) (by norm_num [box258] <;> linarith only [split259]) (by norm_num [box258] <;> linarith only [split115]) (by norm_num [box258] <;> linarith only [split257]) (by norm_num [box258] <;> linarith only [jl]) (by norm_num [box258] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price258))
          · rcases le_total a ((9/5):ℝ) with split260|split260
            · rcases le_total a ((7/5):ℝ) with split261|split261
              · rcases le_total j ((23/100):ℝ) with split262|split262
                · exact leaf (2/5) (7/5) 0 (23/100) (567/1000) box259
                      (by norm_num [box259] <;> linarith only [split259]) (by norm_num [box259] <;> linarith only [split261]) (by norm_num [box259] <;> linarith only [split115]) (by norm_num [box259] <;> linarith only [split257]) (by norm_num [box259] <;> linarith only [jl]) (by norm_num [box259] <;> linarith only [split262])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price259))
                · rcases le_total j ((1/4):ℝ) with split263|split263
                  · exact leaf (2/5) (7/5) (23/100) (1/4) (567/1000) box260
                        (by norm_num [box260] <;> linarith only [split259]) (by norm_num [box260] <;> linarith only [split261]) (by norm_num [box260] <;> linarith only [split115]) (by norm_num [box260] <;> linarith only [split257]) (by norm_num [box260] <;> linarith only [split262]) (by norm_num [box260] <;> linarith only [split263])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price260))
                  · rcases le_total a ((1/2):ℝ) with split264|split264
                    · exact leaf (2/5) (1/2) (1/4) 1 (907/1000) box261
                          (by norm_num [box261] <;> linarith only [split259]) (by norm_num [box261] <;> linarith only [split264]) (by norm_num [box261] <;> linarith only [split115]) (by norm_num [box261] <;> linarith only [split257]) (by norm_num [box261] <;> linarith only [split263]) (by norm_num [box261] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price261))
                    · rcases le_total g ((511/125):ℝ) with split265|split265
                      · rcases le_total a (1:ℝ) with split266|split266
                        · rcases le_total j ((2/5):ℝ) with split267|split267
                          · exact leaf (1/2) 1 (1/4) (2/5) (723/1000) box262
                                (by norm_num [box262] <;> linarith only [split264]) (by norm_num [box262] <;> linarith only [split266]) (by norm_num [box262] <;> linarith only [split115]) (by norm_num [box262] <;> linarith only [split265]) (by norm_num [box262] <;> linarith only [split263]) (by norm_num [box262] <;> linarith only [split267])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price262))
                          · rcases le_total j ((7/10):ℝ) with split268|split268
                            · rcases le_total g ((3969/1000):ℝ) with split269|split269
                              · rcases le_total a ((3/4):ℝ) with split270|split270
                                · exact leaf (1/2) (3/4) (2/5) (7/10) (83/100) box263
                                      (by norm_num [box263] <;> linarith only [split264]) (by norm_num [box263] <;> linarith only [split270]) (by norm_num [box263] <;> linarith only [split115]) (by norm_num [box263] <;> linarith only [split269]) (by norm_num [box263] <;> linarith only [split267]) (by norm_num [box263] <;> linarith only [split268])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price263))
                                · rcases le_total a ((7/8):ℝ) with split271|split271
                                  · exact leaf (3/4) (7/8) (2/5) (7/10) (779/1000) box264
                                        (by norm_num [box264] <;> linarith only [split270]) (by norm_num [box264] <;> linarith only [split271]) (by norm_num [box264] <;> linarith only [split115]) (by norm_num [box264] <;> linarith only [split269]) (by norm_num [box264] <;> linarith only [split267]) (by norm_num [box264] <;> linarith only [split268])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price264))
                                  · exact leaf (7/8) 1 (2/5) (7/10) (727/1000) box265
                                        (by norm_num [box265] <;> linarith only [split271]) (by norm_num [box265] <;> linarith only [split266]) (by norm_num [box265] <;> linarith only [split115]) (by norm_num [box265] <;> linarith only [split269]) (by norm_num [box265] <;> linarith only [split267]) (by norm_num [box265] <;> linarith only [split268])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price265))
                              · rcases le_total a ((3/4):ℝ) with split272|split272
                                · exact leaf (1/2) (3/4) (2/5) (7/10) (827/1000) box266
                                      (by norm_num [box266] <;> linarith only [split264]) (by norm_num [box266] <;> linarith only [split272]) (by norm_num [box266] <;> linarith only [split269]) (by norm_num [box266] <;> linarith only [split265]) (by norm_num [box266] <;> linarith only [split267]) (by norm_num [box266] <;> linarith only [split268])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price266))
                                · rcases le_total a ((7/8):ℝ) with split273|split273
                                  · exact leaf (3/4) (7/8) (2/5) (7/10) (97/125) box267
                                        (by norm_num [box267] <;> linarith only [split272]) (by norm_num [box267] <;> linarith only [split273]) (by norm_num [box267] <;> linarith only [split269]) (by norm_num [box267] <;> linarith only [split265]) (by norm_num [box267] <;> linarith only [split267]) (by norm_num [box267] <;> linarith only [split268])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price267))
                                  · exact leaf (7/8) 1 (2/5) (7/10) (723/1000) box268
                                        (by norm_num [box268] <;> linarith only [split273]) (by norm_num [box268] <;> linarith only [split266]) (by norm_num [box268] <;> linarith only [split269]) (by norm_num [box268] <;> linarith only [split265]) (by norm_num [box268] <;> linarith only [split267]) (by norm_num [box268] <;> linarith only [split268])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price268))
                            · exact leaf (1/2) 1 (7/10) 1 (723/1000) box269
                                  (by norm_num [box269] <;> linarith only [split264]) (by norm_num [box269] <;> linarith only [split266]) (by norm_num [box269] <;> linarith only [split115]) (by norm_num [box269] <;> linarith only [split265]) (by norm_num [box269] <;> linarith only [split268]) (by norm_num [box269] <;> linarith only [ju])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                        · rcases le_total a ((6/5):ℝ) with split274|split274
                          · rcases le_total g ((3969/1000):ℝ) with split275|split275
                            · rcases le_total a ((11/10):ℝ) with split276|split276
                              · exact leaf 1 (11/10) (1/4) 1 (137/200) box270
                                    (by norm_num [box270] <;> linarith only [split266]) (by norm_num [box270] <;> linarith only [split276]) (by norm_num [box270] <;> linarith only [split115]) (by norm_num [box270] <;> linarith only [split275]) (by norm_num [box270] <;> linarith only [split263]) (by norm_num [box270] <;> linarith only [ju])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price270))
                              · rcases le_total j ((5/8):ℝ) with split277|split277
                                · rcases le_total j ((2/5):ℝ) with split278|split278
                                  · exact leaf (11/10) (6/5) (1/4) (2/5) (323/500) box271
                                        (by norm_num [box271] <;> linarith only [split276]) (by norm_num [box271] <;> linarith only [split274]) (by norm_num [box271] <;> linarith only [split115]) (by norm_num [box271] <;> linarith only [split275]) (by norm_num [box271] <;> linarith only [split263]) (by norm_num [box271] <;> linarith only [split278])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price271))
                                  · rcases le_total g ((391/100):ℝ) with split279|split279
                                    · rcases le_total a ((23/20):ℝ) with split280|split280
                                      · exact leaf (11/10) (23/20) (2/5) (5/8) (667/1000) box272
                                            (by norm_num [box272] <;> linarith only [split276]) (by norm_num [box272] <;> linarith only [split280]) (by norm_num [box272] <;> linarith only [split115]) (by norm_num [box272] <;> linarith only [split279]) (by norm_num [box272] <;> linarith only [split278]) (by norm_num [box272] <;> linarith only [split277])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price272))
                                      · exact leaf (23/20) (6/5) (2/5) (5/8) (647/1000) box273
                                            (by norm_num [box273] <;> linarith only [split280]) (by norm_num [box273] <;> linarith only [split274]) (by norm_num [box273] <;> linarith only [split115]) (by norm_num [box273] <;> linarith only [split279]) (by norm_num [box273] <;> linarith only [split278]) (by norm_num [box273] <;> linarith only [split277])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price273))
                                    · rcases le_total a ((23/20):ℝ) with split281|split281
                                      · exact leaf (11/10) (23/20) (2/5) (5/8) (133/200) box274
                                            (by norm_num [box274] <;> linarith only [split276]) (by norm_num [box274] <;> linarith only [split281]) (by norm_num [box274] <;> linarith only [split279]) (by norm_num [box274] <;> linarith only [split275]) (by norm_num [box274] <;> linarith only [split278]) (by norm_num [box274] <;> linarith only [split277])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price274))
                                      · exact leaf (23/20) (6/5) (2/5) (5/8) (323/500) box275
                                            (by norm_num [box275] <;> linarith only [split281]) (by norm_num [box275] <;> linarith only [split274]) (by norm_num [box275] <;> linarith only [split279]) (by norm_num [box275] <;> linarith only [split275]) (by norm_num [box275] <;> linarith only [split278]) (by norm_num [box275] <;> linarith only [split277])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price275))
                                · exact leaf (11/10) (6/5) (5/8) 1 (323/500) box276
                                      (by norm_num [box276] <;> linarith only [split276]) (by norm_num [box276] <;> linarith only [split274]) (by norm_num [box276] <;> linarith only [split115]) (by norm_num [box276] <;> linarith only [split275]) (by norm_num [box276] <;> linarith only [split277]) (by norm_num [box276] <;> linarith only [ju])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                            · rcases le_total a ((11/10):ℝ) with split282|split282
                              · exact leaf 1 (11/10) (1/4) 1 (341/500) box277
                                    (by norm_num [box277] <;> linarith only [split266]) (by norm_num [box277] <;> linarith only [split282]) (by norm_num [box277] <;> linarith only [split275]) (by norm_num [box277] <;> linarith only [split265]) (by norm_num [box277] <;> linarith only [split263]) (by norm_num [box277] <;> linarith only [ju])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price277))
                              · rcases le_total j ((2/5):ℝ) with split283|split283
                                · exact leaf (11/10) (6/5) (1/4) (2/5) (643/1000) box278
                                      (by norm_num [box278] <;> linarith only [split282]) (by norm_num [box278] <;> linarith only [split274]) (by norm_num [box278] <;> linarith only [split275]) (by norm_num [box278] <;> linarith only [split265]) (by norm_num [box278] <;> linarith only [split263]) (by norm_num [box278] <;> linarith only [split283])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price278))
                                · rcases le_total j ((7/10):ℝ) with split284|split284
                                  · rcases le_total g ((4029/1000):ℝ) with split285|split285
                                    · exact leaf (11/10) (6/5) (2/5) (7/10) (161/250) box279
                                          (by norm_num [box279] <;> linarith only [split282]) (by norm_num [box279] <;> linarith only [split274]) (by norm_num [box279] <;> linarith only [split275]) (by norm_num [box279] <;> linarith only [split285]) (by norm_num [box279] <;> linarith only [split283]) (by norm_num [box279] <;> linarith only [split284])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price279))
                                    · exact leaf (11/10) (6/5) (2/5) (7/10) (643/1000) box280
                                          (by norm_num [box280] <;> linarith only [split282]) (by norm_num [box280] <;> linarith only [split274]) (by norm_num [box280] <;> linarith only [split285]) (by norm_num [box280] <;> linarith only [split265]) (by norm_num [box280] <;> linarith only [split283]) (by norm_num [box280] <;> linarith only [split284])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price280))
                                  · exact leaf (11/10) (6/5) (7/10) 1 (643/1000) box281
                                        (by norm_num [box281] <;> linarith only [split282]) (by norm_num [box281] <;> linarith only [split274]) (by norm_num [box281] <;> linarith only [split275]) (by norm_num [box281] <;> linarith only [split265]) (by norm_num [box281] <;> linarith only [split284]) (by norm_num [box281] <;> linarith only [ju])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                          · rcases le_total g ((3969/1000):ℝ) with split286|split286
                            · rcases le_total j ((2/5):ℝ) with split287|split287
                              · exact leaf (6/5) (7/5) (1/4) (2/5) (23/40) box282
                                    (by norm_num [box282] <;> linarith only [split274]) (by norm_num [box282] <;> linarith only [split261]) (by norm_num [box282] <;> linarith only [split115]) (by norm_num [box282] <;> linarith only [split286]) (by norm_num [box282] <;> linarith only [split263]) (by norm_num [box282] <;> linarith only [split287])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price282))
                              · rcases le_total j ((7/10):ℝ) with split288|split288
                                · rcases le_total a ((13/10):ℝ) with split289|split289
                                  · rcases le_total g ((391/100):ℝ) with split290|split290
                                    · rcases le_total a ((5/4):ℝ) with split291|split291
                                      · rcases le_total g ((97/25):ℝ) with split292|split292
                                        · exact leaf (6/5) (5/4) (2/5) (7/10) (629/1000) box283
                                              (by norm_num [box283] <;> linarith only [split274]) (by norm_num [box283] <;> linarith only [split291]) (by norm_num [box283] <;> linarith only [split115]) (by norm_num [box283] <;> linarith only [split292]) (by norm_num [box283] <;> linarith only [split287]) (by norm_num [box283] <;> linarith only [split288])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price283))
                                        · exact leaf (6/5) (5/4) (2/5) (7/10) (157/250) box284
                                              (by norm_num [box284] <;> linarith only [split274]) (by norm_num [box284] <;> linarith only [split291]) (by norm_num [box284] <;> linarith only [split292]) (by norm_num [box284] <;> linarith only [split290]) (by norm_num [box284] <;> linarith only [split287]) (by norm_num [box284] <;> linarith only [split288])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price284))
                                      · rcases le_total g ((97/25):ℝ) with split293|split293
                                        · rcases le_total a ((51/40):ℝ) with split294|split294
                                          · exact leaf (5/4) (51/40) (2/5) (7/10) (31/50) box285
                                                (by norm_num [box285] <;> linarith only [split291]) (by norm_num [box285] <;> linarith only [split294]) (by norm_num [box285] <;> linarith only [split115]) (by norm_num [box285] <;> linarith only [split293]) (by norm_num [box285] <;> linarith only [split287]) (by norm_num [box285] <;> linarith only [split288])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price285))
                                          · rcases le_total a ((161/125):ℝ) with split295|split295
                                            · exact leaf (51/40) (161/125) (2/5) (7/10) (123/200) box286
                                                  (by norm_num [box286] <;> linarith only [split294]) (by norm_num [box286] <;> linarith only [split295]) (by norm_num [box286] <;> linarith only [split115]) (by norm_num [box286] <;> linarith only [split293]) (by norm_num [box286] <;> linarith only [split287]) (by norm_num [box286] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price286))
                                            · rcases le_total j ((11/20):ℝ) with split296|split296
                                              · exact leaf (161/125) (13/10) (2/5) (11/20) (611/1000) box287
                                                    (by norm_num [box287] <;> linarith only [split295]) (by norm_num [box287] <;> linarith only [split289]) (by norm_num [box287] <;> linarith only [split115]) (by norm_num [box287] <;> linarith only [split293]) (by norm_num [box287] <;> linarith only [split287]) (by norm_num [box287] <;> linarith only [split296])
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price287))
                                              · rcases le_total j ((5/8):ℝ) with split297|split297
                                                · rcases le_total j ((147/250):ℝ) with split298|split298
                                                  · rcases le_total g ((773/200):ℝ) with split299|split299
                                                    · exact leaf (161/125) (13/10) (11/20) (147/250) (611/1000) box288
                                                          (by norm_num [box288] <;> linarith only [split295]) (by norm_num [box288] <;> linarith only [split289]) (by norm_num [box288] <;> linarith only [split115]) (by norm_num [box288] <;> linarith only [split299]) (by norm_num [box288] <;> linarith only [split296]) (by norm_num [box288] <;> linarith only [split298])
                                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price288))
                                                    · exact leaf (161/125) (13/10) (11/20) (147/250) (611/1000) box289
                                                          (by norm_num [box289] <;> linarith only [split295]) (by norm_num [box289] <;> linarith only [split289]) (by norm_num [box289] <;> linarith only [split299]) (by norm_num [box289] <;> linarith only [split293]) (by norm_num [box289] <;> linarith only [split296]) (by norm_num [box289] <;> linarith only [split298])
                                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price289))
                                                  · exact leaf (161/125) (13/10) (147/250) (5/8) (611/1000) box290
                                                        (by norm_num [box290] <;> linarith only [split295]) (by norm_num [box290] <;> linarith only [split289]) (by norm_num [box290] <;> linarith only [split115]) (by norm_num [box290] <;> linarith only [split293]) (by norm_num [box290] <;> linarith only [split298]) (by norm_num [box290] <;> linarith only [split297])
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                                · exact leaf (161/125) (13/10) (5/8) (7/10) (611/1000) box291
                                                      (by norm_num [box291] <;> linarith only [split295]) (by norm_num [box291] <;> linarith only [split289]) (by norm_num [box291] <;> linarith only [split115]) (by norm_num [box291] <;> linarith only [split293]) (by norm_num [box291] <;> linarith only [split297]) (by norm_num [box291] <;> linarith only [split288])
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                        · rcases le_total j ((11/20):ℝ) with split300|split300
                                          · exact leaf (5/4) (13/10) (2/5) (11/20) (61/100) box292
                                                (by norm_num [box292] <;> linarith only [split291]) (by norm_num [box292] <;> linarith only [split289]) (by norm_num [box292] <;> linarith only [split293]) (by norm_num [box292] <;> linarith only [split290]) (by norm_num [box292] <;> linarith only [split287]) (by norm_num [box292] <;> linarith only [split300])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price292))
                                          · rcases le_total j ((5/8):ℝ) with split301|split301
                                            · rcases le_total a ((51/40):ℝ) with split302|split302
                                              · exact leaf (5/4) (51/40) (11/20) (5/8) (619/1000) box293
                                                    (by norm_num [box293] <;> linarith only [split291]) (by norm_num [box293] <;> linarith only [split302]) (by norm_num [box293] <;> linarith only [split293]) (by norm_num [box293] <;> linarith only [split290]) (by norm_num [box293] <;> linarith only [split300]) (by norm_num [box293] <;> linarith only [split301])
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price293))
                                              · rcases le_total g ((779/200):ℝ) with split303|split303
                                                · rcases le_total a ((161/125):ℝ) with split304|split304
                                                  · exact leaf (51/40) (161/125) (11/20) (5/8) (123/200) box294
                                                        (by norm_num [box294] <;> linarith only [split302]) (by norm_num [box294] <;> linarith only [split304]) (by norm_num [box294] <;> linarith only [split293]) (by norm_num [box294] <;> linarith only [split303]) (by norm_num [box294] <;> linarith only [split300]) (by norm_num [box294] <;> linarith only [split301])
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price294))
                                                  · exact leaf (161/125) (13/10) (11/20) (5/8) (611/1000) box295
                                                        (by norm_num [box295] <;> linarith only [split304]) (by norm_num [box295] <;> linarith only [split289]) (by norm_num [box295] <;> linarith only [split293]) (by norm_num [box295] <;> linarith only [split303]) (by norm_num [box295] <;> linarith only [split300]) (by norm_num [box295] <;> linarith only [split301])
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price295))
                                                · rcases le_total a ((161/125):ℝ) with split305|split305
                                                  · exact leaf (51/40) (161/125) (11/20) (5/8) (123/200) box296
                                                        (by norm_num [box296] <;> linarith only [split302]) (by norm_num [box296] <;> linarith only [split305]) (by norm_num [box296] <;> linarith only [split303]) (by norm_num [box296] <;> linarith only [split290]) (by norm_num [box296] <;> linarith only [split300]) (by norm_num [box296] <;> linarith only [split301])
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price296))
                                                  · exact leaf (161/125) (13/10) (11/20) (5/8) (61/100) box297
                                                        (by norm_num [box297] <;> linarith only [split305]) (by norm_num [box297] <;> linarith only [split289]) (by norm_num [box297] <;> linarith only [split303]) (by norm_num [box297] <;> linarith only [split290]) (by norm_num [box297] <;> linarith only [split300]) (by norm_num [box297] <;> linarith only [split301])
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price297))
                                            · exact leaf (5/4) (13/10) (5/8) (7/10) (61/100) box298
                                                  (by norm_num [box298] <;> linarith only [split291]) (by norm_num [box298] <;> linarith only [split289]) (by norm_num [box298] <;> linarith only [split293]) (by norm_num [box298] <;> linarith only [split290]) (by norm_num [box298] <;> linarith only [split301]) (by norm_num [box298] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                    · rcases le_total a ((5/4):ℝ) with split306|split306
                                      · rcases le_total g ((197/50):ℝ) with split307|split307
                                        · exact leaf (6/5) (5/4) (2/5) (7/10) (157/250) box299
                                              (by norm_num [box299] <;> linarith only [split274]) (by norm_num [box299] <;> linarith only [split306]) (by norm_num [box299] <;> linarith only [split290]) (by norm_num [box299] <;> linarith only [split307]) (by norm_num [box299] <;> linarith only [split287]) (by norm_num [box299] <;> linarith only [split288])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price299))
                                        · exact leaf (6/5) (5/4) (2/5) (7/10) (627/1000) box300
                                              (by norm_num [box300] <;> linarith only [split274]) (by norm_num [box300] <;> linarith only [split306]) (by norm_num [box300] <;> linarith only [split307]) (by norm_num [box300] <;> linarith only [split286]) (by norm_num [box300] <;> linarith only [split287]) (by norm_num [box300] <;> linarith only [split288])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price300))
                                      · rcases le_total g ((197/50):ℝ) with split308|split308
                                        · rcases le_total j ((11/20):ℝ) with split309|split309
                                          · exact leaf (5/4) (13/10) (2/5) (11/20) (61/100) box301
                                                (by norm_num [box301] <;> linarith only [split306]) (by norm_num [box301] <;> linarith only [split289]) (by norm_num [box301] <;> linarith only [split290]) (by norm_num [box301] <;> linarith only [split308]) (by norm_num [box301] <;> linarith only [split287]) (by norm_num [box301] <;> linarith only [split309])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price301))
                                          · rcases le_total j ((5/8):ℝ) with split310|split310
                                            · rcases le_total a ((51/40):ℝ) with split311|split311
                                              · exact leaf (5/4) (51/40) (11/20) (5/8) (619/1000) box302
                                                    (by norm_num [box302] <;> linarith only [split306]) (by norm_num [box302] <;> linarith only [split311]) (by norm_num [box302] <;> linarith only [split290]) (by norm_num [box302] <;> linarith only [split308]) (by norm_num [box302] <;> linarith only [split309]) (by norm_num [box302] <;> linarith only [split310])
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price302))
                                              · rcases le_total g ((157/40):ℝ) with split312|split312
                                                · exact leaf (51/40) (13/10) (11/20) (5/8) (61/100) box303
                                                      (by norm_num [box303] <;> linarith only [split311]) (by norm_num [box303] <;> linarith only [split289]) (by norm_num [box303] <;> linarith only [split290]) (by norm_num [box303] <;> linarith only [split312]) (by norm_num [box303] <;> linarith only [split309]) (by norm_num [box303] <;> linarith only [split310])
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price303))
                                                · exact leaf (51/40) (13/10) (11/20) (5/8) (61/100) box304
                                                      (by norm_num [box304] <;> linarith only [split311]) (by norm_num [box304] <;> linarith only [split289]) (by norm_num [box304] <;> linarith only [split312]) (by norm_num [box304] <;> linarith only [split308]) (by norm_num [box304] <;> linarith only [split309]) (by norm_num [box304] <;> linarith only [split310])
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price304))
                                            · exact leaf (5/4) (13/10) (5/8) (7/10) (61/100) box305
                                                  (by norm_num [box305] <;> linarith only [split306]) (by norm_num [box305] <;> linarith only [split289]) (by norm_num [box305] <;> linarith only [split290]) (by norm_num [box305] <;> linarith only [split308]) (by norm_num [box305] <;> linarith only [split310]) (by norm_num [box305] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                        · rcases le_total j ((11/20):ℝ) with split313|split313
                                          · exact leaf (5/4) (13/10) (2/5) (11/20) (609/1000) box306
                                                (by norm_num [box306] <;> linarith only [split306]) (by norm_num [box306] <;> linarith only [split289]) (by norm_num [box306] <;> linarith only [split308]) (by norm_num [box306] <;> linarith only [split286]) (by norm_num [box306] <;> linarith only [split287]) (by norm_num [box306] <;> linarith only [split313])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price306))
                                          · rcases le_total j ((5/8):ℝ) with split314|split314
                                            · rcases le_total a ((51/40):ℝ) with split315|split315
                                              · exact leaf (5/4) (51/40) (11/20) (5/8) (309/500) box307
                                                    (by norm_num [box307] <;> linarith only [split306]) (by norm_num [box307] <;> linarith only [split315]) (by norm_num [box307] <;> linarith only [split308]) (by norm_num [box307] <;> linarith only [split286]) (by norm_num [box307] <;> linarith only [split313]) (by norm_num [box307] <;> linarith only [split314])
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price307))
                                              · rcases le_total g ((791/200):ℝ) with split316|split316
                                                · exact leaf (51/40) (13/10) (11/20) (5/8) (609/1000) box308
                                                      (by norm_num [box308] <;> linarith only [split315]) (by norm_num [box308] <;> linarith only [split289]) (by norm_num [box308] <;> linarith only [split308]) (by norm_num [box308] <;> linarith only [split316]) (by norm_num [box308] <;> linarith only [split313]) (by norm_num [box308] <;> linarith only [split314])
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price308))
                                                · exact leaf (51/40) (13/10) (11/20) (5/8) (609/1000) box309
                                                      (by norm_num [box309] <;> linarith only [split315]) (by norm_num [box309] <;> linarith only [split289]) (by norm_num [box309] <;> linarith only [split316]) (by norm_num [box309] <;> linarith only [split286]) (by norm_num [box309] <;> linarith only [split313]) (by norm_num [box309] <;> linarith only [split314])
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price309))
                                            · exact leaf (5/4) (13/10) (5/8) (7/10) (609/1000) box310
                                                  (by norm_num [box310] <;> linarith only [split306]) (by norm_num [box310] <;> linarith only [split289]) (by norm_num [box310] <;> linarith only [split308]) (by norm_num [box310] <;> linarith only [split286]) (by norm_num [box310] <;> linarith only [split314]) (by norm_num [box310] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                  · rcases le_total a ((27/20):ℝ) with split317|split317
                                    · rcases le_total g ((391/100):ℝ) with split318|split318
                                      · rcases le_total a ((53/40):ℝ) with split319|split319
                                        · rcases le_total a ((1313/1000):ℝ) with split320|split320
                                          · rcases le_total g ((97/25):ℝ) with split321|split321
                                            · exact leaf (13/10) (1313/1000) (2/5) (7/10) (303/500) box311
                                                  (by norm_num [box311] <;> linarith only [split289]) (by norm_num [box311] <;> linarith only [split320]) (by norm_num [box311] <;> linarith only [split115]) (by norm_num [box311] <;> linarith only [split321]) (by norm_num [box311] <;> linarith only [split287]) (by norm_num [box311] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price311))
                                            · exact leaf (13/10) (1313/1000) (2/5) (7/10) (303/500) box312
                                                  (by norm_num [box312] <;> linarith only [split289]) (by norm_num [box312] <;> linarith only [split320]) (by norm_num [box312] <;> linarith only [split321]) (by norm_num [box312] <;> linarith only [split318]) (by norm_num [box312] <;> linarith only [split287]) (by norm_num [box312] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price312))
                                          · exact leaf (1313/1000) (53/40) (2/5) (7/10) (301/500) box313
                                                (by norm_num [box313] <;> linarith only [split320]) (by norm_num [box313] <;> linarith only [split319]) (by norm_num [box313] <;> linarith only [split115]) (by norm_num [box313] <;> linarith only [split318]) (by norm_num [box313] <;> linarith only [split287]) (by norm_num [box313] <;> linarith only [split288])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price313))
                                        · exact leaf (53/40) (27/20) (2/5) (7/10) (593/1000) box314
                                              (by norm_num [box314] <;> linarith only [split319]) (by norm_num [box314] <;> linarith only [split317]) (by norm_num [box314] <;> linarith only [split115]) (by norm_num [box314] <;> linarith only [split318]) (by norm_num [box314] <;> linarith only [split287]) (by norm_num [box314] <;> linarith only [split288])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price314))
                                      · rcases le_total a ((53/40):ℝ) with split322|split322
                                        · rcases le_total a ((1313/1000):ℝ) with split323|split323
                                          · rcases le_total g ((197/50):ℝ) with split324|split324
                                            · exact leaf (13/10) (1313/1000) (2/5) (7/10) (121/200) box315
                                                  (by norm_num [box315] <;> linarith only [split289]) (by norm_num [box315] <;> linarith only [split323]) (by norm_num [box315] <;> linarith only [split318]) (by norm_num [box315] <;> linarith only [split324]) (by norm_num [box315] <;> linarith only [split287]) (by norm_num [box315] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price315))
                                            · exact leaf (13/10) (1313/1000) (2/5) (7/10) (151/250) box316
                                                  (by norm_num [box316] <;> linarith only [split289]) (by norm_num [box316] <;> linarith only [split323]) (by norm_num [box316] <;> linarith only [split324]) (by norm_num [box316] <;> linarith only [split286]) (by norm_num [box316] <;> linarith only [split287]) (by norm_num [box316] <;> linarith only [split288])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price316))
                                          · exact leaf (1313/1000) (53/40) (2/5) (7/10) (3/5) box317
                                                (by norm_num [box317] <;> linarith only [split323]) (by norm_num [box317] <;> linarith only [split322]) (by norm_num [box317] <;> linarith only [split318]) (by norm_num [box317] <;> linarith only [split286]) (by norm_num [box317] <;> linarith only [split287]) (by norm_num [box317] <;> linarith only [split288])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price317))
                                        · exact leaf (53/40) (27/20) (2/5) (7/10) (74/125) box318
                                              (by norm_num [box318] <;> linarith only [split322]) (by norm_num [box318] <;> linarith only [split317]) (by norm_num [box318] <;> linarith only [split318]) (by norm_num [box318] <;> linarith only [split286]) (by norm_num [box318] <;> linarith only [split287]) (by norm_num [box318] <;> linarith only [split288])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price318))
                                    · rcases le_total g ((391/100):ℝ) with split325|split325
                                      · exact leaf (27/20) (7/5) (2/5) (7/10) (72/125) box319
                                            (by norm_num [box319] <;> linarith only [split317]) (by norm_num [box319] <;> linarith only [split261]) (by norm_num [box319] <;> linarith only [split115]) (by norm_num [box319] <;> linarith only [split325]) (by norm_num [box319] <;> linarith only [split287]) (by norm_num [box319] <;> linarith only [split288])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price319))
                                      · exact leaf (27/20) (7/5) (2/5) (7/10) (23/40) box320
                                            (by norm_num [box320] <;> linarith only [split317]) (by norm_num [box320] <;> linarith only [split261]) (by norm_num [box320] <;> linarith only [split325]) (by norm_num [box320] <;> linarith only [split286]) (by norm_num [box320] <;> linarith only [split287]) (by norm_num [box320] <;> linarith only [split288])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price320))
                                · exact leaf (6/5) (7/5) (7/10) 1 (23/40) box321
                                      (by norm_num [box321] <;> linarith only [split274]) (by norm_num [box321] <;> linarith only [split261]) (by norm_num [box321] <;> linarith only [split115]) (by norm_num [box321] <;> linarith only [split286]) (by norm_num [box321] <;> linarith only [split288]) (by norm_num [box321] <;> linarith only [ju])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                            · rcases le_total j ((2/5):ℝ) with split326|split326
                              · exact leaf (6/5) (7/5) (1/4) (2/5) (143/250) box322
                                    (by norm_num [box322] <;> linarith only [split274]) (by norm_num [box322] <;> linarith only [split261]) (by norm_num [box322] <;> linarith only [split286]) (by norm_num [box322] <;> linarith only [split265]) (by norm_num [box322] <;> linarith only [split263]) (by norm_num [box322] <;> linarith only [split326])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price322))
                              · rcases le_total j ((7/10):ℝ) with split327|split327
                                · rcases le_total a ((13/10):ℝ) with split328|split328
                                  · rcases le_total g ((4029/1000):ℝ) with split329|split329
                                    · rcases le_total a ((5/4):ℝ) with split330|split330
                                      · exact leaf (6/5) (5/4) (2/5) (7/10) (5/8) box323
                                            (by norm_num [box323] <;> linarith only [split274]) (by norm_num [box323] <;> linarith only [split330]) (by norm_num [box323] <;> linarith only [split286]) (by norm_num [box323] <;> linarith only [split329]) (by norm_num [box323] <;> linarith only [split326]) (by norm_num [box323] <;> linarith only [split327])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price323))
                                      · rcases le_total j ((11/20):ℝ) with split331|split331
                                        · exact leaf (5/4) (13/10) (2/5) (11/20) (607/1000) box324
                                              (by norm_num [box324] <;> linarith only [split330]) (by norm_num [box324] <;> linarith only [split328]) (by norm_num [box324] <;> linarith only [split286]) (by norm_num [box324] <;> linarith only [split329]) (by norm_num [box324] <;> linarith only [split326]) (by norm_num [box324] <;> linarith only [split331])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price324))
                                        · rcases le_total j ((5/8):ℝ) with split332|split332
                                          · rcases le_total g ((3999/1000):ℝ) with split333|split333
                                            · rcases le_total a ((51/40):ℝ) with split334|split334
                                              · exact leaf (5/4) (51/40) (11/20) (5/8) (617/1000) box325
                                                    (by norm_num [box325] <;> linarith only [split330]) (by norm_num [box325] <;> linarith only [split334]) (by norm_num [box325] <;> linarith only [split286]) (by norm_num [box325] <;> linarith only [split333]) (by norm_num [box325] <;> linarith only [split331]) (by norm_num [box325] <;> linarith only [split332])
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price325))
                                              · exact leaf (51/40) (13/10) (11/20) (5/8) (76/125) box326
                                                    (by norm_num [box326] <;> linarith only [split334]) (by norm_num [box326] <;> linarith only [split328]) (by norm_num [box326] <;> linarith only [split286]) (by norm_num [box326] <;> linarith only [split333]) (by norm_num [box326] <;> linarith only [split331]) (by norm_num [box326] <;> linarith only [split332])
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price326))
                                            · exact leaf (5/4) (13/10) (11/20) (5/8) (607/1000) box327
                                                  (by norm_num [box327] <;> linarith only [split330]) (by norm_num [box327] <;> linarith only [split328]) (by norm_num [box327] <;> linarith only [split333]) (by norm_num [box327] <;> linarith only [split329]) (by norm_num [box327] <;> linarith only [split331]) (by norm_num [box327] <;> linarith only [split332])
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price327))
                                          · exact leaf (5/4) (13/10) (5/8) (7/10) (607/1000) box328
                                                (by norm_num [box328] <;> linarith only [split330]) (by norm_num [box328] <;> linarith only [split328]) (by norm_num [box328] <;> linarith only [split286]) (by norm_num [box328] <;> linarith only [split329]) (by norm_num [box328] <;> linarith only [split332]) (by norm_num [box328] <;> linarith only [split327])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                    · rcases le_total a ((5/4):ℝ) with split335|split335
                                      · exact leaf (6/5) (5/4) (2/5) (7/10) (78/125) box329
                                            (by norm_num [box329] <;> linarith only [split274]) (by norm_num [box329] <;> linarith only [split335]) (by norm_num [box329] <;> linarith only [split329]) (by norm_num [box329] <;> linarith only [split265]) (by norm_num [box329] <;> linarith only [split326]) (by norm_num [box329] <;> linarith only [split327])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price329))
                                      · rcases le_total g ((4059/1000):ℝ) with split336|split336
                                        · exact leaf (5/4) (13/10) (2/5) (7/10) (607/1000) box330
                                              (by norm_num [box330] <;> linarith only [split335]) (by norm_num [box330] <;> linarith only [split328]) (by norm_num [box330] <;> linarith only [split329]) (by norm_num [box330] <;> linarith only [split336]) (by norm_num [box330] <;> linarith only [split326]) (by norm_num [box330] <;> linarith only [split327])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price330))
                                        · exact leaf (5/4) (13/10) (2/5) (7/10) (303/500) box331
                                              (by norm_num [box331] <;> linarith only [split335]) (by norm_num [box331] <;> linarith only [split328]) (by norm_num [box331] <;> linarith only [split336]) (by norm_num [box331] <;> linarith only [split265]) (by norm_num [box331] <;> linarith only [split326]) (by norm_num [box331] <;> linarith only [split327])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price331))
                                  · rcases le_total a ((27/20):ℝ) with split337|split337
                                    · rcases le_total g ((4029/1000):ℝ) with split338|split338
                                      · rcases le_total a ((53/40):ℝ) with split339|split339
                                        · rcases le_total g ((3999/1000):ℝ) with split340|split340
                                          · exact leaf (13/10) (53/40) (2/5) (7/10) (599/1000) box332
                                                (by norm_num [box332] <;> linarith only [split328]) (by norm_num [box332] <;> linarith only [split339]) (by norm_num [box332] <;> linarith only [split286]) (by norm_num [box332] <;> linarith only [split340]) (by norm_num [box332] <;> linarith only [split326]) (by norm_num [box332] <;> linarith only [split327])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price332))
                                          · exact leaf (13/10) (53/40) (2/5) (7/10) (599/1000) box333
                                                (by norm_num [box333] <;> linarith only [split328]) (by norm_num [box333] <;> linarith only [split339]) (by norm_num [box333] <;> linarith only [split340]) (by norm_num [box333] <;> linarith only [split338]) (by norm_num [box333] <;> linarith only [split326]) (by norm_num [box333] <;> linarith only [split327])
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price333))
                                        · exact leaf (53/40) (27/20) (2/5) (7/10) (59/100) box334
                                              (by norm_num [box334] <;> linarith only [split339]) (by norm_num [box334] <;> linarith only [split337]) (by norm_num [box334] <;> linarith only [split286]) (by norm_num [box334] <;> linarith only [split338]) (by norm_num [box334] <;> linarith only [split326]) (by norm_num [box334] <;> linarith only [split327])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price334))
                                      · rcases le_total a ((53/40):ℝ) with split341|split341
                                        · exact leaf (13/10) (53/40) (2/5) (7/10) (597/1000) box335
                                              (by norm_num [box335] <;> linarith only [split328]) (by norm_num [box335] <;> linarith only [split341]) (by norm_num [box335] <;> linarith only [split338]) (by norm_num [box335] <;> linarith only [split265]) (by norm_num [box335] <;> linarith only [split326]) (by norm_num [box335] <;> linarith only [split327])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price335))
                                        · exact leaf (53/40) (27/20) (2/5) (7/10) (589/1000) box336
                                              (by norm_num [box336] <;> linarith only [split341]) (by norm_num [box336] <;> linarith only [split337]) (by norm_num [box336] <;> linarith only [split338]) (by norm_num [box336] <;> linarith only [split265]) (by norm_num [box336] <;> linarith only [split326]) (by norm_num [box336] <;> linarith only [split327])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price336))
                                    · rcases le_total g ((4029/1000):ℝ) with split342|split342
                                      · exact leaf (27/20) (7/5) (2/5) (7/10) (287/500) box337
                                            (by norm_num [box337] <;> linarith only [split337]) (by norm_num [box337] <;> linarith only [split261]) (by norm_num [box337] <;> linarith only [split286]) (by norm_num [box337] <;> linarith only [split342]) (by norm_num [box337] <;> linarith only [split326]) (by norm_num [box337] <;> linarith only [split327])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price337))
                                      · exact leaf (27/20) (7/5) (2/5) (7/10) (143/250) box338
                                            (by norm_num [box338] <;> linarith only [split337]) (by norm_num [box338] <;> linarith only [split261]) (by norm_num [box338] <;> linarith only [split342]) (by norm_num [box338] <;> linarith only [split265]) (by norm_num [box338] <;> linarith only [split326]) (by norm_num [box338] <;> linarith only [split327])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price338))
                                · exact leaf (6/5) (7/5) (7/10) 1 (143/250) box339
                                      (by norm_num [box339] <;> linarith only [split274]) (by norm_num [box339] <;> linarith only [split261]) (by norm_num [box339] <;> linarith only [split286]) (by norm_num [box339] <;> linarith only [split265]) (by norm_num [box339] <;> linarith only [split327]) (by norm_num [box339] <;> linarith only [ju])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                      · rcases le_total j ((2/5):ℝ) with split343|split343
                        · exact leaf (1/2) (7/5) (1/4) (2/5) (567/1000) box340
                              (by norm_num [box340] <;> linarith only [split264]) (by norm_num [box340] <;> linarith only [split261]) (by norm_num [box340] <;> linarith only [split265]) (by norm_num [box340] <;> linarith only [split257]) (by norm_num [box340] <;> linarith only [split263]) (by norm_num [box340] <;> linarith only [split343])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price340))
                        · rcases le_total g ((4207/1000):ℝ) with split344|split344
                          · rcases le_total a (1:ℝ) with split345|split345
                            · exact leaf (1/2) 1 (2/5) 1 (18/25) box341
                                  (by norm_num [box341] <;> linarith only [split264]) (by norm_num [box341] <;> linarith only [split345]) (by norm_num [box341] <;> linarith only [split265]) (by norm_num [box341] <;> linarith only [split344]) (by norm_num [box341] <;> linarith only [split343]) (by norm_num [box341] <;> linarith only [ju])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price341))
                            · rcases le_total a ((6/5):ℝ) with split346|split346
                              · rcases le_total j ((7/10):ℝ) with split347|split347
                                · rcases le_total a ((11/10):ℝ) with split348|split348
                                  · exact leaf 1 (11/10) (2/5) (7/10) (679/1000) box342
                                        (by norm_num [box342] <;> linarith only [split345]) (by norm_num [box342] <;> linarith only [split348]) (by norm_num [box342] <;> linarith only [split265]) (by norm_num [box342] <;> linarith only [split344]) (by norm_num [box342] <;> linarith only [split343]) (by norm_num [box342] <;> linarith only [split347])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price342))
                                  · exact leaf (11/10) (6/5) (2/5) (7/10) (16/25) box343
                                        (by norm_num [box343] <;> linarith only [split348]) (by norm_num [box343] <;> linarith only [split346]) (by norm_num [box343] <;> linarith only [split265]) (by norm_num [box343] <;> linarith only [split344]) (by norm_num [box343] <;> linarith only [split343]) (by norm_num [box343] <;> linarith only [split347])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price343))
                                · exact leaf 1 (6/5) (7/10) 1 (16/25) box344
                                      (by norm_num [box344] <;> linarith only [split345]) (by norm_num [box344] <;> linarith only [split346]) (by norm_num [box344] <;> linarith only [split265]) (by norm_num [box344] <;> linarith only [split344]) (by norm_num [box344] <;> linarith only [split347]) (by norm_num [box344] <;> linarith only [ju])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                              · rcases le_total a ((13/10):ℝ) with split349|split349
                                · rcases le_total j ((7/10):ℝ) with split350|split350
                                  · rcases le_total g ((1037/250):ℝ) with split351|split351
                                    · exact leaf (6/5) (13/10) (2/5) (7/10) (121/200) box345
                                          (by norm_num [box345] <;> linarith only [split346]) (by norm_num [box345] <;> linarith only [split349]) (by norm_num [box345] <;> linarith only [split265]) (by norm_num [box345] <;> linarith only [split351]) (by norm_num [box345] <;> linarith only [split343]) (by norm_num [box345] <;> linarith only [split350])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price345))
                                    · exact leaf (6/5) (13/10) (2/5) (7/10) (603/1000) box346
                                          (by norm_num [box346] <;> linarith only [split346]) (by norm_num [box346] <;> linarith only [split349]) (by norm_num [box346] <;> linarith only [split351]) (by norm_num [box346] <;> linarith only [split344]) (by norm_num [box346] <;> linarith only [split343]) (by norm_num [box346] <;> linarith only [split350])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price346))
                                  · exact leaf (6/5) (13/10) (7/10) 1 (603/1000) box347
                                        (by norm_num [box347] <;> linarith only [split346]) (by norm_num [box347] <;> linarith only [split349]) (by norm_num [box347] <;> linarith only [split265]) (by norm_num [box347] <;> linarith only [split344]) (by norm_num [box347] <;> linarith only [split350]) (by norm_num [box347] <;> linarith only [ju])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                · rcases le_total j ((7/10):ℝ) with split352|split352
                                  · rcases le_total a ((27/20):ℝ) with split353|split353
                                    · rcases le_total g ((1037/250):ℝ) with split354|split354
                                      · rcases le_total a ((53/40):ℝ) with split355|split355
                                        · exact leaf (13/10) (53/40) (2/5) (7/10) (149/250) box348
                                              (by norm_num [box348] <;> linarith only [split349]) (by norm_num [box348] <;> linarith only [split355]) (by norm_num [box348] <;> linarith only [split265]) (by norm_num [box348] <;> linarith only [split354]) (by norm_num [box348] <;> linarith only [split343]) (by norm_num [box348] <;> linarith only [split352])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price348))
                                        · exact leaf (53/40) (27/20) (2/5) (7/10) (587/1000) box349
                                              (by norm_num [box349] <;> linarith only [split355]) (by norm_num [box349] <;> linarith only [split353]) (by norm_num [box349] <;> linarith only [split265]) (by norm_num [box349] <;> linarith only [split354]) (by norm_num [box349] <;> linarith only [split343]) (by norm_num [box349] <;> linarith only [split352])
                                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price349))
                                      · exact leaf (13/10) (27/20) (2/5) (7/10) (293/500) box350
                                            (by norm_num [box350] <;> linarith only [split349]) (by norm_num [box350] <;> linarith only [split353]) (by norm_num [box350] <;> linarith only [split354]) (by norm_num [box350] <;> linarith only [split344]) (by norm_num [box350] <;> linarith only [split343]) (by norm_num [box350] <;> linarith only [split352])
                                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price350))
                                    · exact leaf (27/20) (7/5) (2/5) (7/10) (57/100) box351
                                          (by norm_num [box351] <;> linarith only [split353]) (by norm_num [box351] <;> linarith only [split261]) (by norm_num [box351] <;> linarith only [split265]) (by norm_num [box351] <;> linarith only [split344]) (by norm_num [box351] <;> linarith only [split343]) (by norm_num [box351] <;> linarith only [split352])
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price351))
                                  · exact leaf (13/10) (7/5) (7/10) 1 (57/100) box352
                                        (by norm_num [box352] <;> linarith only [split349]) (by norm_num [box352] <;> linarith only [split261]) (by norm_num [box352] <;> linarith only [split265]) (by norm_num [box352] <;> linarith only [split344]) (by norm_num [box352] <;> linarith only [split352]) (by norm_num [box352] <;> linarith only [ju])
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                          · rcases le_total a (1:ℝ) with split356|split356
                            · exact leaf (1/2) 1 (2/5) 1 (717/1000) box353
                                  (by norm_num [box353] <;> linarith only [split264]) (by norm_num [box353] <;> linarith only [split356]) (by norm_num [box353] <;> linarith only [split344]) (by norm_num [box353] <;> linarith only [split257]) (by norm_num [box353] <;> linarith only [split343]) (by norm_num [box353] <;> linarith only [ju])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price353))
                            · rcases le_total a ((6/5):ℝ) with split357|split357
                              · exact leaf 1 (6/5) (2/5) 1 (637/1000) box354
                                    (by norm_num [box354] <;> linarith only [split356]) (by norm_num [box354] <;> linarith only [split357]) (by norm_num [box354] <;> linarith only [split344]) (by norm_num [box354] <;> linarith only [split257]) (by norm_num [box354] <;> linarith only [split343]) (by norm_num [box354] <;> linarith only [ju])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price354))
                              · rcases le_total a ((13/10):ℝ) with split358|split358
                                · exact leaf (6/5) (13/10) (2/5) 1 (601/1000) box355
                                      (by norm_num [box355] <;> linarith only [split357]) (by norm_num [box355] <;> linarith only [split358]) (by norm_num [box355] <;> linarith only [split344]) (by norm_num [box355] <;> linarith only [split257]) (by norm_num [box355] <;> linarith only [split343]) (by norm_num [box355] <;> linarith only [ju])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price355))
                                · exact leaf (13/10) (7/5) (2/5) 1 (567/1000) box356
                                      (by norm_num [box356] <;> linarith only [split358]) (by norm_num [box356] <;> linarith only [split261]) (by norm_num [box356] <;> linarith only [split344]) (by norm_num [box356] <;> linarith only [split257]) (by norm_num [box356] <;> linarith only [split343]) (by norm_num [box356] <;> linarith only [ju])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price356))
              · rcases le_total g ((511/125):ℝ) with split359|split359
                · rcases le_total a ((8/5):ℝ) with split360|split360
                  · rcases le_total a ((3/2):ℝ) with split361|split361
                    · rcases le_total g ((3969/1000):ℝ) with split362|split362
                      · rcases le_total a ((29/20):ℝ) with split363|split363
                        · exact leaf (7/5) (29/20) 0 1 (559/1000) box357
                              (by norm_num [box357] <;> linarith only [split261]) (by norm_num [box357] <;> linarith only [split363]) (by norm_num [box357] <;> linarith only [split115]) (by norm_num [box357] <;> linarith only [split362]) (by norm_num [box357] <;> linarith only [jl]) (by norm_num [box357] <;> linarith only [ju])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price357))
                        · exact leaf (29/20) (3/2) 0 1 (68/125) box358
                              (by norm_num [box358] <;> linarith only [split363]) (by norm_num [box358] <;> linarith only [split361]) (by norm_num [box358] <;> linarith only [split115]) (by norm_num [box358] <;> linarith only [split362]) (by norm_num [box358] <;> linarith only [jl]) (by norm_num [box358] <;> linarith only [ju])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price358))
                      · rcases le_total j ((23/100):ℝ) with split364|split364
                        · exact leaf (7/5) (3/2) 0 (23/100) (541/1000) box359
                              (by norm_num [box359] <;> linarith only [split261]) (by norm_num [box359] <;> linarith only [split361]) (by norm_num [box359] <;> linarith only [split362]) (by norm_num [box359] <;> linarith only [split359]) (by norm_num [box359] <;> linarith only [jl]) (by norm_num [box359] <;> linarith only [split364])
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price359))
                        · rcases le_total j ((123/200):ℝ) with split365|split365
                          · rcases le_total j ((1/4):ℝ) with split366|split366
                            · exact leaf (7/5) (3/2) (23/100) (1/4) (541/1000) box360
                                  (by norm_num [box360] <;> linarith only [split261]) (by norm_num [box360] <;> linarith only [split361]) (by norm_num [box360] <;> linarith only [split362]) (by norm_num [box360] <;> linarith only [split359]) (by norm_num [box360] <;> linarith only [split364]) (by norm_num [box360] <;> linarith only [split366])
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price360))
                            · rcases le_total j ((2/5):ℝ) with split367|split367
                              · exact leaf (7/5) (3/2) (1/4) (2/5) (541/1000) box361
                                    (by norm_num [box361] <;> linarith only [split261]) (by norm_num [box361] <;> linarith only [split361]) (by norm_num [box361] <;> linarith only [split362]) (by norm_num [box361] <;> linarith only [split359]) (by norm_num [box361] <;> linarith only [split366]) (by norm_num [box361] <;> linarith only [split367])
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price361))
                              · rcases le_total a ((29/20):ℝ) with split368|split368
                                · exact leaf (7/5) (29/20) (2/5) (123/200) (139/250) box362
                                      (by norm_num [box362] <;> linarith only [split261]) (by norm_num [box362] <;> linarith only [split368]) (by norm_num [box362] <;> linarith only [split362]) (by norm_num [box362] <;> linarith only [split359]) (by norm_num [box362] <;> linarith only [split367]) (by norm_num [box362] <;> linarith only [split365])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price362))
                                · exact leaf (29/20) (3/2) (2/5) (123/200) (541/1000) box363
                                      (by norm_num [box363] <;> linarith only [split368]) (by norm_num [box363] <;> linarith only [split361]) (by norm_num [box363] <;> linarith only [split362]) (by norm_num [box363] <;> linarith only [split359]) (by norm_num [box363] <;> linarith only [split367]) (by norm_num [box363] <;> linarith only [split365])
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price363))
                          · exact leaf (7/5) (3/2) (123/200) 1 (541/1000) box364
                                (by norm_num [box364] <;> linarith only [split261]) (by norm_num [box364] <;> linarith only [split361]) (by norm_num [box364] <;> linarith only [split362]) (by norm_num [box364] <;> linarith only [split359]) (by norm_num [box364] <;> linarith only [split365]) (by norm_num [box364] <;> linarith only [ju])
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    · rcases le_total g ((3969/1000):ℝ) with split369|split369
                      · exact leaf (3/2) (8/5) 0 1 (103/200) box365
                            (by norm_num [box365] <;> linarith only [split361]) (by norm_num [box365] <;> linarith only [split360]) (by norm_num [box365] <;> linarith only [split115]) (by norm_num [box365] <;> linarith only [split369]) (by norm_num [box365] <;> linarith only [jl]) (by norm_num [box365] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price365))
                      · exact leaf (3/2) (8/5) 0 1 (513/1000) box366
                            (by norm_num [box366] <;> linarith only [split361]) (by norm_num [box366] <;> linarith only [split360]) (by norm_num [box366] <;> linarith only [split369]) (by norm_num [box366] <;> linarith only [split359]) (by norm_num [box366] <;> linarith only [jl]) (by norm_num [box366] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price366))
                  · rcases le_total a ((17/10):ℝ) with split370|split370
                    · rcases le_total g ((3969/1000):ℝ) with split371|split371
                      · exact leaf (8/5) (17/10) 0 1 (489/1000) box367
                            (by norm_num [box367] <;> linarith only [split360]) (by norm_num [box367] <;> linarith only [split370]) (by norm_num [box367] <;> linarith only [split115]) (by norm_num [box367] <;> linarith only [split371]) (by norm_num [box367] <;> linarith only [jl]) (by norm_num [box367] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price367))
                      · exact leaf (8/5) (17/10) 0 1 (487/1000) box368
                            (by norm_num [box368] <;> linarith only [split360]) (by norm_num [box368] <;> linarith only [split370]) (by norm_num [box368] <;> linarith only [split371]) (by norm_num [box368] <;> linarith only [split359]) (by norm_num [box368] <;> linarith only [jl]) (by norm_num [box368] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price368))
                    · exact leaf (17/10) (9/5) 0 1 (58/125) box369
                          (by norm_num [box369] <;> linarith only [split370]) (by norm_num [box369] <;> linarith only [split260]) (by norm_num [box369] <;> linarith only [split115]) (by norm_num [box369] <;> linarith only [split359]) (by norm_num [box369] <;> linarith only [jl]) (by norm_num [box369] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price369))
                · rcases le_total a ((8/5):ℝ) with split372|split372
                  · rcases le_total a ((3/2):ℝ) with split373|split373
                    · rcases le_total g ((4207/1000):ℝ) with split374|split374
                      · exact leaf (7/5) (3/2) 0 1 (539/1000) box370
                            (by norm_num [box370] <;> linarith only [split261]) (by norm_num [box370] <;> linarith only [split373]) (by norm_num [box370] <;> linarith only [split359]) (by norm_num [box370] <;> linarith only [split374]) (by norm_num [box370] <;> linarith only [jl]) (by norm_num [box370] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price370))
                      · exact leaf (7/5) (3/2) 0 1 (537/1000) box371
                            (by norm_num [box371] <;> linarith only [split261]) (by norm_num [box371] <;> linarith only [split373]) (by norm_num [box371] <;> linarith only [split374]) (by norm_num [box371] <;> linarith only [split257]) (by norm_num [box371] <;> linarith only [jl]) (by norm_num [box371] <;> linarith only [ju])
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price371))
                    · exact leaf (3/2) (8/5) 0 1 (509/1000) box372
                          (by norm_num [box372] <;> linarith only [split373]) (by norm_num [box372] <;> linarith only [split372]) (by norm_num [box372] <;> linarith only [split359]) (by norm_num [box372] <;> linarith only [split257]) (by norm_num [box372] <;> linarith only [jl]) (by norm_num [box372] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price372))
                  · rcases le_total g ((4207/1000):ℝ) with split375|split375
                    · exact leaf (8/5) (9/5) 0 1 (231/500) box373
                          (by norm_num [box373] <;> linarith only [split372]) (by norm_num [box373] <;> linarith only [split260]) (by norm_num [box373] <;> linarith only [split359]) (by norm_num [box373] <;> linarith only [split375]) (by norm_num [box373] <;> linarith only [jl]) (by norm_num [box373] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price373))
                    · exact leaf (8/5) (9/5) 0 1 (23/50) box374
                          (by norm_num [box374] <;> linarith only [split372]) (by norm_num [box374] <;> linarith only [split260]) (by norm_num [box374] <;> linarith only [split375]) (by norm_num [box374] <;> linarith only [split257]) (by norm_num [box374] <;> linarith only [jl]) (by norm_num [box374] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price374))
            · rcases le_total g ((511/125):ℝ) with split376|split376
              · rcases le_total a (2:ℝ) with split377|split377
                · rcases le_total g ((3969/1000):ℝ) with split378|split378
                  · exact leaf (9/5) 2 0 1 (53/125) box375
                        (by norm_num [box375] <;> linarith only [split260]) (by norm_num [box375] <;> linarith only [split377]) (by norm_num [box375] <;> linarith only [split115]) (by norm_num [box375] <;> linarith only [split378]) (by norm_num [box375] <;> linarith only [jl]) (by norm_num [box375] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price375))
                  · exact leaf (9/5) 2 0 1 (211/500) box376
                        (by norm_num [box376] <;> linarith only [split260]) (by norm_num [box376] <;> linarith only [split377]) (by norm_num [box376] <;> linarith only [split378]) (by norm_num [box376] <;> linarith only [split376]) (by norm_num [box376] <;> linarith only [jl]) (by norm_num [box376] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price376))
                · rcases le_total g ((3969/1000):ℝ) with split379|split379
                  · exact leaf 2 (9/4) 0 1 (381/1000) box377
                        (by norm_num [box377] <;> linarith only [split377]) (by norm_num [box377] <;> linarith only [au]) (by norm_num [box377] <;> linarith only [split115]) (by norm_num [box377] <;> linarith only [split379]) (by norm_num [box377] <;> linarith only [jl]) (by norm_num [box377] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price377))
                  · exact leaf 2 (9/4) 0 1 (379/1000) box378
                        (by norm_num [box378] <;> linarith only [split377]) (by norm_num [box378] <;> linarith only [au]) (by norm_num [box378] <;> linarith only [split379]) (by norm_num [box378] <;> linarith only [split376]) (by norm_num [box378] <;> linarith only [jl]) (by norm_num [box378] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price378))
              · rcases le_total a (2:ℝ) with split380|split380
                · exact leaf (9/5) 2 0 1 (419/1000) box379
                      (by norm_num [box379] <;> linarith only [split260]) (by norm_num [box379] <;> linarith only [split380]) (by norm_num [box379] <;> linarith only [split376]) (by norm_num [box379] <;> linarith only [split257]) (by norm_num [box379] <;> linarith only [jl]) (by norm_num [box379] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price379))
                · exact leaf 2 (9/4) 0 1 (47/125) box380
                      (by norm_num [box380] <;> linarith only [split380]) (by norm_num [box380] <;> linarith only [au]) (by norm_num [box380] <;> linarith only [split376]) (by norm_num [box380] <;> linarith only [split257]) (by norm_num [box380] <;> linarith only [jl]) (by norm_num [box380] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price380))
      · rcases le_total a ((9/5):ℝ) with split381|split381
        · rcases le_total a ((3/10):ℝ) with split382|split382
          · exact leaf (1/5) (3/10) 0 1 (19/20) box381
                (by norm_num [box381] <;> linarith only [al]) (by norm_num [box381] <;> linarith only [split382]) (by norm_num [box381] <;> linarith only [split257]) (by norm_num [box381] <;> linarith only [gu]) (by norm_num [box381] <;> linarith only [jl]) (by norm_num [box381] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price381))
          · rcases le_total a ((2/5):ℝ) with split383|split383
            · exact leaf (3/10) (2/5) 0 1 (463/500) box382
                  (by norm_num [box382] <;> linarith only [split382]) (by norm_num [box382] <;> linarith only [split383]) (by norm_num [box382] <;> linarith only [split257]) (by norm_num [box382] <;> linarith only [gu]) (by norm_num [box382] <;> linarith only [jl]) (by norm_num [box382] <;> linarith only [ju])
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price382))
            · rcases le_total a ((1/2):ℝ) with split384|split384
              · exact leaf (2/5) (1/2) 0 1 (449/500) box383
                    (by norm_num [box383] <;> linarith only [split383]) (by norm_num [box383] <;> linarith only [split384]) (by norm_num [box383] <;> linarith only [split257]) (by norm_num [box383] <;> linarith only [gu]) (by norm_num [box383] <;> linarith only [jl]) (by norm_num [box383] <;> linarith only [ju])
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price383))
              · rcases le_total g ((4563/1000):ℝ) with split385|split385
                · rcases le_total a ((7/5):ℝ) with split386|split386
                  · exact leaf (1/2) (7/5) 0 1 (281/500) box384
                        (by norm_num [box384] <;> linarith only [split384]) (by norm_num [box384] <;> linarith only [split386]) (by norm_num [box384] <;> linarith only [split257]) (by norm_num [box384] <;> linarith only [split385]) (by norm_num [box384] <;> linarith only [jl]) (by norm_num [box384] <;> linarith only [ju])
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price384))
                  · rcases le_total a ((8/5):ℝ) with split387|split387
                    · exact leaf (7/5) (8/5) 0 1 (63/125) box385
                          (by norm_num [box385] <;> linarith only [split386]) (by norm_num [box385] <;> linarith only [split387]) (by norm_num [box385] <;> linarith only [split257]) (by norm_num [box385] <;> linarith only [split385]) (by norm_num [box385] <;> linarith only [jl]) (by norm_num [box385] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price385))
                    · exact leaf (8/5) (9/5) 0 1 (57/125) box386
                          (by norm_num [box386] <;> linarith only [split387]) (by norm_num [box386] <;> linarith only [split381]) (by norm_num [box386] <;> linarith only [split257]) (by norm_num [box386] <;> linarith only [split385]) (by norm_num [box386] <;> linarith only [jl]) (by norm_num [box386] <;> linarith only [ju])
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price386))
                · exact leaf (1/2) (9/5) 0 1 (113/250) box387
                      (by norm_num [box387] <;> linarith only [split384]) (by norm_num [box387] <;> linarith only [split381]) (by norm_num [box387] <;> linarith only [split385]) (by norm_num [box387] <;> linarith only [gu]) (by norm_num [box387] <;> linarith only [jl]) (by norm_num [box387] <;> linarith only [ju])
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price387))
        · rcases le_total g ((4563/1000):ℝ) with split388|split388
          · exact leaf (9/5) (9/4) 0 1 (187/500) box388
                (by norm_num [box388] <;> linarith only [split381]) (by norm_num [box388] <;> linarith only [au]) (by norm_num [box388] <;> linarith only [split257]) (by norm_num [box388] <;> linarith only [split388]) (by norm_num [box388] <;> linarith only [jl]) (by norm_num [box388] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price388))
          · exact leaf (9/5) (9/4) 0 1 (371/1000) box389
                (by norm_num [box389] <;> linarith only [split381]) (by norm_num [box389] <;> linarith only [au]) (by norm_num [box389] <;> linarith only [split388]) (by norm_num [box389] <;> linarith only [gu]) (by norm_num [box389] <;> linarith only [jl]) (by norm_num [box389] <;> linarith only [ju])
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price389))
end Borcea.ScaledDrift

namespace Borcea
open BorceaVariance
theorem EndpointViolation.compact_moderate_hundredth_1500 {m : ℕ} (hm : 1500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False :=
  ScaledDrift.physical1500 hm (by norm_num) (by exact_mod_cast hm) (by norm_num) (by norm_num)
    ScaledDrift.covers1500 v ζ hζ ha ha6 hlo hscale
end Borcea
