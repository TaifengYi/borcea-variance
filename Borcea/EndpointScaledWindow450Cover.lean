import Borcea.EndpointScaledWindow450Data0
import Borcea.EndpointScaledWindow450Data1
import Borcea.EndpointScaledWindow450Data2
import Borcea.EndpointScaledWindow450Data3
import Borcea.EndpointScaledWindow450Data4
import Borcea.EndpointScaledWindow450Data5
import Borcea.EndpointScaledWindow450Data6

namespace Borcea.ScaledDrift.Window.M450
open BorceaVariance Interior300
set_option maxHeartbeats 0
set_option maxRecDepth 120000

theorem cover : Window.Covers 450 (53/250) (1/4) (9/4) (9/500) (1/20) := by
  intro a X g j stat vari joint al au gl gu jl ju
  let result := ∃ (b : Box) (j₀ A Z v d B T : ℚ), 0<(b.root:ℝ) ∧ (b.root:ℝ)≤X ∧ 0<(b.lo:ℝ) ∧
      (b.lo:ℝ)≤g ∧ g≤(b.hi:ℝ) ∧ (b.hi:ℝ)≤53/10 ∧ (j₀:ℝ)≤j ∧ j≤(b.imag:ℝ) ∧
      a≤(A:ℝ) ∧ (DirectPrice (9/500) (1/20) b ∨ (b.imag<1/2 ∧ GaussOK b.lo b.imag Z v d B T ∧ AdjointPrice (9/500) (1/20) b j₀ A Z))
  change result
  have leaf (b : Box) (l A j₀ j₁ c Z v d B T : ℚ)
      (al' : (l:ℝ)≤a) (au' : a≤(A:ℝ)) (gl' : (b.lo:ℝ)≤g) (gu' : g≤(b.hi:ℝ)) (jl' : (j₀:ℝ)≤j) (ju' : j≤(j₁:ℝ))
      (num : 0≤j₀ ∧ 0<b.root ∧ 0<b.lo ∧ b.hi≤53/10)
      (rt : RootOK 450 l A b.hi j₀ b.root c ∨ VariableOK 450 l A b.hi b.root)
      (im : ImagOK l A j₁ b)
      (test : b.imag<j₀ ∨ DirectPrice (9/500) (1/20) b ∨ (b.imag<1/2 ∧ GaussOK b.lo b.imag Z v d B T ∧ AdjointPrice (9/500) (1/20) b j₀ A Z)) : result := by
    have bound : (b.root:ℝ)≤X := by
      rcases rt with h|h
      · exact root_from_stats stat (n:=450) rfl (by norm_num) al' au' gu' jl' (by exact_mod_cast num.1) (by exact_mod_cast num.2.1) h
      · exact variable_root stat vari (n:=450) rfl al' au' gu' h
    have ij := imag_from_stats stat b al' au' gu' ju' bound im
    rcases test with bad|good
    · exact False.elim (((Rat.cast_lt (K:=ℝ)).mpr bad).not_ge (jl'.trans ij))
    exact ⟨b,j₀,A,Z,v,d,B,T,by exact_mod_cast num.2.1,bound,by exact_mod_cast num.2.2.1,gl',gu',
      by simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr num.2.2.2,jl',ij,au',good⟩
  norm_num at al au gl gu
  rcases le_total a ((9/5):ℝ) with h1|h1
  ·
    rcases le_total g ((29/10):ℝ) with h2|h2
    ·
      rcases le_total g (2:ℝ) with h3|h3
      ·
        rcases le_total a ((7/5):ℝ) with h4|h4
        ·
          rcases le_total g ((7/5):ℝ) with h5|h5
          ·
            rcases le_total j ((23/100):ℝ) with h6|h6
            ·
              rcases le_total g ((403/500):ℝ) with h7|h7
              ·
                rcases le_total g ((509/1000):ℝ) with h8|h8
                ·
                  rcases le_total a ((33/40):ℝ) with h9|h9
                  ·
                    exact leaf box1 (1/4) (33/40) 0 (23/100) (923/1000) (17/20) (2733/5000) (417/5000) (2367/2500) (25419/10000)
                      (by simpa only [box1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h9) (by simpa only [box1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h8) (by simpa only [box1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box1, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6)
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price1⟩))
                  ·
                    exact leaf box2 (33/40) (7/5) 0 (23/100) (333/500) (17/20) (873/2000) (417/5000) (5183/5000) (25419/10000)
                      (by simpa only [box2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h9) (by simpa only [box2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h8) (by simpa only [box2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box2, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6)
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price2⟩))
                ·
                  exact leaf box3 (1/4) (7/5) 0 (23/100) (129/200) (17/20) (2733/5000) (417/5000) (6219/5000) (61031/10000)
                    (by simpa only [box3, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box3, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box3, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h8) (by simpa only [box3, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h7) (by simpa only [box3, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box3, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price3⟩))
              ·
                exact leaf box4 (1/4) (7/5) 0 (23/100) (61/100) (17/20) (2733/5000) (417/5000) (963/625) (48321/5000)
                  (by simpa only [box4, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box4, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box4, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h7) (by simpa only [box4, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box4, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box4, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price4⟩))
            ·
              rcases le_total g ((403/500):ℝ) with h10|h10
              ·
                rcases le_total j ((123/200):ℝ) with h11|h11
                ·
                  rcases le_total a (1:ℝ) with h12|h12
                  ·
                    rcases le_total g ((509/1000):ℝ) with h13|h13
                    ·
                      rcases le_total g ((361/1000):ℝ) with h14|h14
                      ·
                        exact leaf box5 (1/4) 1 (23/100) (123/200) (877/1000) (17/20) (2461/5000) (417/5000) (993/1000) (25419/10000)
                          (by simpa only [box5, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box5, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h12) (by simpa only [box5, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box5, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h14) (by simpa only [box5, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box5, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                      ·
                        rcases le_total a ((2/5):ℝ) with h15|h15
                        ·
                          rcases le_total g ((87/200):ℝ) with h16|h16
                          ·
                            exact leaf box6 (1/4) (2/5) (23/100) (123/200) (493/500) (17/20) (5141/10000) (417/5000) (5619/5000) (8657/2000)
                              (by simpa only [box6, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box6, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h15) (by simpa only [box6, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h14) (by simpa only [box6, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h16) (by simpa only [box6, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box6, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                          ·
                            exact leaf box7 (1/4) (2/5) (23/100) (123/200) (123/125) (367/500) (5697/10000) (417/5000) (11491/10000) (26079/5000)
                              (by simpa only [box7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h15) (by simpa only [box7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h16) (by simpa only [box7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h13) (by simpa only [box7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box7, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price7⟩))
                        ·
                          exact leaf box8 (2/5) 1 (23/100) (123/200) (107/125) (17/20) (2477/5000) (417/5000) (5697/5000) (8657/2000)
                            (by simpa only [box8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h15) (by simpa only [box8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h12) (by simpa only [box8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h14) (by simpa only [box8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h13) (by simpa only [box8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box8, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    ·
                      rcases le_total a ((1/2):ℝ) with h17|h17
                      ·
                        rcases le_total g ((329/500):ℝ) with h18|h18
                        ·
                          rcases le_total g ((73/125):ℝ) with h19|h19
                          ·
                            exact leaf box9 (1/4) (1/2) (23/100) (123/200) (973/1000) (17/20) (6299/10000) (417/5000) (5831/5000) (61031/10000)
                              (by simpa only [box9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h17) (by simpa only [box9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h13) (by simpa only [box9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h19) (by simpa only [box9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box9, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price9⟩))
                          ·
                            exact leaf box10 (1/4) (1/2) (23/100) (123/200) (97/100) (841/1000) (1719/2500) (999/10000) (11823/10000) (29229/5000)
                              (by simpa only [box10, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box10, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h17) (by simpa only [box10, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h19) (by simpa only [box10, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h18) (by simpa only [box10, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box10, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price10⟩))
                        ·
                          rcases le_total g ((183/250):ℝ) with h20|h20
                          ·
                            exact leaf box11 (1/4) (1/2) (23/100) (123/200) (967/1000) (349/500) (1867/2500) (349/2500) (11909/10000) (23567/5000)
                              (by simpa only [box11, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box11, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h17) (by simpa only [box11, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h18) (by simpa only [box11, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h20) (by simpa only [box11, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box11, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price11⟩))
                          ·
                            rcases le_total a ((3/10):ℝ) with h21|h21
                            ·
                              rcases le_total g ((769/1000):ℝ) with h22|h22
                              ·
                                exact leaf box12 (1/4) (3/10) (23/100) (123/200) (123/125) (77/100) (479/625) (1523/10000) (12419/10000) (48063/10000)
                                  (by simpa only [box12, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box12, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h21) (by simpa only [box12, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h20) (by simpa only [box12, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h22) (by simpa only [box12, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box12, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price12⟩))
                              ·
                                exact leaf box13 (1/4) (3/10) (23/100) (123/200) (123/125) (143/200) (7963/10000) (1713/10000) (6211/5000) (11223/2500)
                                  (by simpa only [box13, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box13, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h21) (by simpa only [box13, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h22) (by simpa only [box13, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box13, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box13, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price13⟩))
                            ·
                              exact leaf box14 (3/10) (1/2) (23/100) (123/200) (241/250) (17/20) (3613/5000) (309/2500) (12923/10000) (59223/10000)
                                (by simpa only [box14, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h21) (by simpa only [box14, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h17) (by simpa only [box14, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h20) (by simpa only [box14, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box14, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box14, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price14⟩))
                      ·
                        exact leaf box15 (1/2) 1 (23/100) (123/200) (823/1000) (17/20) (3103/5000) (417/5000) (11753/10000) (61031/10000)
                          (by simpa only [box15, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h17) (by simpa only [box15, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h12) (by simpa only [box15, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h13) (by simpa only [box15, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box15, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box15, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price15⟩))
                  ·
                    rcases le_total a ((6/5):ℝ) with h23|h23
                    ·
                      exact leaf box16 1 (6/5) (23/100) (123/200) (73/100) (17/20) (1289/2500) (417/5000) (1947/2000) (25419/10000)
                        (by simpa only [box16, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h12) (by simpa only [box16, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h23) (by simpa only [box16, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box16, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box16, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box16, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    ·
                      exact leaf box17 (6/5) (7/5) (23/100) (123/200) (129/200) (17/20) (5141/10000) (417/5000) (2437/2500) (25419/10000)
                        (by simpa only [box17, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h23) (by simpa only [box17, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box17, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box17, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box17, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box17, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                ·
                  exact leaf box18 (1/4) (7/5) (123/200) 1 (129/200) 0 (12071/10000) (79/200) 0 (5367/10000)
                    (by simpa only [box18, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box18, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box18, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box18, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box18, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h11) (by simpa only [box18, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
              ·
                rcases le_total a ((33/40):ℝ) with h24|h24
                ·
                  rcases le_total a ((1/2):ℝ) with h25|h25
                  ·
                    rcases le_total j ((123/200):ℝ) with h26|h26
                    ·
                      rcases le_total j ((1/4):ℝ) with h27|h27
                      ·
                        exact leaf box19 (1/4) (1/2) (23/100) (1/4) (941/1000) (17/20) (2887/5000) (417/5000) (15131/10000) (48321/5000)
                          (by simpa only [box19, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box19, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box19, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box19, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box19, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box19, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h27)
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price19⟩))
                      ·
                        rcases le_total j ((2/5):ℝ) with h28|h28
                        ·
                          exact leaf box20 (1/4) (1/2) (1/4) (2/5) (941/1000) (141/200) (1633/2000) (23/125) (3133/2500) (10951/2500)
                            (by simpa only [box20, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box20, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box20, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box20, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box20, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h27) (by simpa only [box20, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28)
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price20⟩))
                        ·
                          rcases le_total j ((127/250):ℝ) with h29|h29
                          ·
                            rcases le_total g ((1103/1000):ℝ) with h30|h30
                            ·
                              rcases le_total a ((2/5):ℝ) with h31|h31
                              ·
                                rcases le_total a ((13/40):ℝ) with h32|h32
                                ·
                                  rcases le_total j ((227/500):ℝ) with h33|h33
                                  ·
                                    rcases le_total g ((191/200):ℝ) with h34|h34
                                    ·
                                      rcases le_total a ((3/10):ℝ) with h35|h35
                                      ·
                                        rcases le_total g ((881/1000):ℝ) with h36|h36
                                        ·
                                          rcases le_total g ((211/250):ℝ) with h37|h37
                                          ·
                                            rcases le_total g ((33/40):ℝ) with h38|h38
                                            ·
                                              exact leaf box21 (1/4) (3/10) (2/5) (227/500) (983/1000) (727/1000) (1623/2000) (1809/10000) (6299/5000) (8911/2000)
                                                (by simpa only [box21, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box21, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h35) (by simpa only [box21, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box21, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h38) (by simpa only [box21, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box21, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                            ·
                                              exact leaf box22 (1/4) (3/10) (2/5) (227/500) (983/1000) (351/500) (2067/2500) (1903/10000) (2517/2000) (5419/1250)
                                                (by simpa only [box22, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box22, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h35) (by simpa only [box22, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h38) (by simpa only [box22, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h37) (by simpa only [box22, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box22, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price22⟩))
                                          ·
                                            rcases le_total a ((11/40):ℝ) with h39|h39
                                            ·
                                              rcases le_total j ((427/1000):ℝ) with h40|h40
                                              ·
                                                rcases le_total g ((863/1000):ℝ) with h41|h41
                                                ·
                                                  exact leaf box23 (1/4) (11/40) (2/5) (427/1000) (123/125) (337/500) (8423/10000) (999/5000) (12563/10000) (21121/5000)
                                                    (by simpa only [box23, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box23, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h39) (by simpa only [box23, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h37) (by simpa only [box23, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h41) (by simpa only [box23, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box23, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h40)
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price23⟩))
                                                ·
                                                  rcases le_total a ((263/1000):ℝ) with h42|h42
                                                  ·
                                                    rcases le_total a ((257/1000):ℝ) with h43|h43
                                                    ·
                                                      exact leaf box24 (1/4) (257/1000) (2/5) (427/1000) (197/200) (339/500) (851/1000) (2051/10000) (1263/1000) (42077/10000)
                                                        (by simpa only [box24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h43) (by simpa only [box24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h41) (by simpa only [box24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h40)
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price24⟩))
                                                    ·
                                                      exact leaf box25 (257/1000) (263/1000) (2/5) (427/1000) (197/200) (717/1000) (8423/10000) (999/5000) (12753/10000) (43193/10000)
                                                        (by simpa only [box25, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h43) (by simpa only [box25, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h42) (by simpa only [box25, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h41) (by simpa only [box25, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box25, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box25, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h40)
                                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price25⟩))
                                                  ·
                                                    exact leaf box26 (263/1000) (11/40) (2/5) (427/1000) (123/125) (771/1000) (1657/2000) (957/5000) (6471/5000) (2818/625)
                                                      (by simpa only [box26, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h42) (by simpa only [box26, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h39) (by simpa only [box26, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h41) (by simpa only [box26, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box26, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box26, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h40)
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price26⟩))
                                              ·
                                                exact leaf box27 (1/4) (11/40) (427/1000) (227/500) (123/125) (593/1000) (429/500) (2093/10000) (6169/5000) (10081/2500)
                                                  (by simpa only [box27, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box27, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h39) (by simpa only [box27, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h37) (by simpa only [box27, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box27, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h40) (by simpa only [box27, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                            ·
                                              exact leaf box28 (11/40) (3/10) (2/5) (227/500) (491/500) (411/500) (8047/10000) (883/5000) (6533/5000) (47791/10000)
                                                (by simpa only [box28, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h39) (by simpa only [box28, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h35) (by simpa only [box28, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h37) (by simpa only [box28, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box28, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box28, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                        ·
                                          rcases le_total a ((11/40):ℝ) with h44|h44
                                          ·
                                            rcases le_total j ((427/1000):ℝ) with h45|h45
                                            ·
                                              rcases le_total j ((207/500):ℝ) with h46|h46
                                              ·
                                                exact leaf box29 (1/4) (11/40) (2/5) (207/500) (983/1000) (19/25) (4203/5000) (497/2500) (12957/10000) (8863/2000)
                                                  (by simpa only [box29, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box29, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h44) (by simpa only [box29, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box29, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h34) (by simpa only [box29, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box29, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h46)
                                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price29⟩))
                                              ·
                                                rcases le_total g ((459/500):ℝ) with h47|h47
                                                ·
                                                  rcases le_total a ((263/1000):ℝ) with h48|h48
                                                  ·
                                                    exact leaf box30 (1/4) (263/1000) (207/500) (427/1000) (123/125) (703/1000) (1709/2000) (259/1250) (12759/10000) (42519/10000)
                                                      (by simpa only [box30, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box30, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h48) (by simpa only [box30, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box30, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h47) (by simpa only [box30, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h46) (by simpa only [box30, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h45)
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price30⟩))
                                                  ·
                                                    exact leaf box31 (263/1000) (11/40) (207/500) (427/1000) (983/1000) (86/125) (429/500) (2093/10000) (3177/2500) (10523/2500)
                                                      (by simpa only [box31, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h48) (by simpa only [box31, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h44) (by simpa only [box31, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box31, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h47) (by simpa only [box31, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h46) (by simpa only [box31, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h45)
                                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price31⟩))
                                                ·
                                                  exact leaf box32 (1/4) (11/40) (207/500) (427/1000) (983/1000) (3/4) (1723/2000) (1057/5000) (13027/10000) (2714/625)
                                                    (by simpa only [box32, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box32, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h44) (by simpa only [box32, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h47) (by simpa only [box32, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h34) (by simpa only [box32, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h46) (by simpa only [box32, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h45)
                                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price32⟩))
                                            ·
                                              exact leaf box33 (1/4) (11/40) (427/1000) (227/500) (983/1000) (84/125) (1723/2000) (1057/5000) (12657/10000) (20837/5000)
                                                (by simpa only [box33, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box33, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h44) (by simpa only [box33, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box33, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h34) (by simpa only [box33, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h45) (by simpa only [box33, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                          ·
                                            rcases le_total g ((459/500):ℝ) with h49|h49
                                            ·
                                              exact leaf box34 (11/40) (3/10) (2/5) (227/500) (981/1000) (157/200) (8337/10000) (973/5000) (3263/2500) (5659/1250)
                                                (by simpa only [box34, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h44) (by simpa only [box34, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h35) (by simpa only [box34, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h36) (by simpa only [box34, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h49) (by simpa only [box34, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box34, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price34⟩))
                                            ·
                                              exact leaf box35 (11/40) (3/10) (2/5) (227/500) (981/1000) (3/4) (1723/2000) (1057/5000) (13027/10000) (2714/625)
                                                (by simpa only [box35, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h44) (by simpa only [box35, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h35) (by simpa only [box35, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h49) (by simpa only [box35, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h34) (by simpa only [box35, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box35, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price35⟩))
                                      ·
                                        exact leaf box36 (3/10) (13/40) (2/5) (227/500) (489/500) (141/200) (1633/2000) (23/125) (3133/2500) (10951/2500)
                                          (by simpa only [box36, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h35) (by simpa only [box36, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h32) (by simpa only [box36, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box36, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h34) (by simpa only [box36, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box36, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price36⟩))
                                    ·
                                      exact leaf box37 (1/4) (13/40) (2/5) (227/500) (39/40) (71/100) (8901/10000) (571/2500) (2591/2000) (10453/2500)
                                        (by simpa only [box37, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box37, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h32) (by simpa only [box37, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h34) (by simpa only [box37, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h30) (by simpa only [box37, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box37, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33)
                                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price37⟩))
                                  ·
                                    exact leaf box38 (1/4) (13/40) (227/500) (127/250) (39/40) (201/1000) (8901/10000) (571/2500) (2293/2000) (4411/1250)
                                      (by simpa only [box38, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box38, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h32) (by simpa only [box38, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box38, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h30) (by simpa only [box38, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h33) (by simpa only [box38, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                ·
                                  rcases le_total g ((191/200):ℝ) with h50|h50
                                  ·
                                    exact leaf box39 (13/40) (2/5) (2/5) (127/250) (971/1000) (209/250) (7829/10000) (407/2500) (6479/5000) (12377/2500)
                                      (by simpa only [box39, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h32) (by simpa only [box39, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h31) (by simpa only [box39, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box39, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h50) (by simpa only [box39, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box39, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                                  ·
                                    exact leaf box40 (13/40) (2/5) (2/5) (127/250) (967/1000) (731/1000) (8847/10000) (563/2500) (6521/5000) (21203/5000)
                                      (by simpa only [box40, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h32) (by simpa only [box40, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h31) (by simpa only [box40, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h50) (by simpa only [box40, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h30) (by simpa only [box40, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box40, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price40⟩))
                              ·
                                exact leaf box41 (2/5) (1/2) (2/5) (127/250) (119/125) (807/1000) (7913/10000) (841/5000) (2571/2000) (47919/10000)
                                  (by simpa only [box41, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h31) (by simpa only [box41, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box41, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box41, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h30) (by simpa only [box41, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box41, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                            ·
                              rcases le_total a ((2/5):ℝ) with h51|h51
                              ·
                                exact leaf box42 (1/4) (2/5) (2/5) (127/250) (479/500) (799/1000) (9361/10000) (2549/10000) (13599/10000) (43271/10000)
                                  (by simpa only [box42, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box42, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h51) (by simpa only [box42, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h30) (by simpa only [box42, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box42, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box42, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price42⟩))
                              ·
                                rcases le_total g ((313/250):ℝ) with h52|h52
                                ·
                                  exact leaf box43 (2/5) (1/2) (2/5) (127/250) (473/500) (17/20) (8847/10000) (563/2500) (7261/5000) (24489/5000)
                                    (by simpa only [box43, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h51) (by simpa only [box43, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box43, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h30) (by simpa only [box43, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h52) (by simpa only [box43, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box43, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price43⟩))
                                ·
                                  exact leaf box44 (2/5) (1/2) (2/5) (127/250) (941/1000) (17/20) (9861/10000) (707/2500) (13703/10000) (44271/10000)
                                    (by simpa only [box44, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h51) (by simpa only [box44, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box44, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h52) (by simpa only [box44, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box44, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h28) (by simpa only [box44, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29)
                                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price44⟩))
                          ·
                            exact leaf box45 (1/4) (1/2) (127/250) (123/200) (941/1000) 0 (10021/10000) (583/2000) 0 (553/200)
                              (by simpa only [box45, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box45, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box45, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box45, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box45, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h29) (by simpa only [box45, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h26)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                    ·
                      exact leaf box46 (1/4) (1/2) (123/200) 1 (941/1000) 0 (10021/10000) (583/2000) 0 (553/200)
                        (by simpa only [box46, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box46, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box46, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box46, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box46, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h26) (by simpa only [box46, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
                  ·
                    rcases le_total g ((1103/1000):ℝ) with h53|h53
                    ·
                      exact leaf box47 (1/2) (33/40) (23/100) 1 (217/250) (17/20) (3/4) (177/1250) (13351/10000) (1423/250)
                        (by simpa only [box47, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box47, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h24) (by simpa only [box47, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box47, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h53) (by simpa only [box47, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box47, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price47⟩))
                    ·
                      rcases le_total a ((663/1000):ℝ) with h54|h54
                      ·
                        exact leaf box48 (1/2) (663/1000) (23/100) 1 (901/1000) (17/20) (1773/2000) (2263/10000) (7247/5000) (2437/500)
                          (by simpa only [box48, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h25) (by simpa only [box48, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h54) (by simpa only [box48, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h53) (by simpa only [box48, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box48, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box48, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price48⟩))
                      ·
                        exact leaf box49 (663/1000) (33/40) (23/100) 1 (423/500) (17/20) (8047/10000) (883/5000) (1957/1250) (62457/10000)
                          (by simpa only [box49, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h54) (by simpa only [box49, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h24) (by simpa only [box49, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h53) (by simpa only [box49, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box49, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box49, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price49⟩))
                ·
                  rcases le_total g ((1103/1000):ℝ) with h55|h55
                  ·
                    rcases le_total a ((139/125):ℝ) with h56|h56
                    ·
                      exact leaf box50 (33/40) (139/125) (23/100) 1 (373/500) (17/20) (418/625) (869/10000) (178/125) (371/40)
                        (by simpa only [box50, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h24) (by simpa only [box50, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h56) (by simpa only [box50, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box50, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h55) (by simpa only [box50, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box50, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price50⟩))
                    ·
                      exact leaf box51 (139/125) (7/5) (23/100) 1 (313/500) (17/20) (6829/10000) (967/10000) (14093/10000) (1667/200)
                        (by simpa only [box51, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h56) (by simpa only [box51, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box51, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h10) (by simpa only [box51, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h55) (by simpa only [box51, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box51, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price51⟩))
                  ·
                    rcases le_total a ((139/125):ℝ) with h57|h57
                    ·
                      exact leaf box52 (33/40) (139/125) (23/100) 1 (29/40) (17/20) (8251/10000) (1893/10000) (3847/2500) (58267/10000)
                        (by simpa only [box52, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h24) (by simpa only [box52, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h57) (by simpa only [box52, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h55) (by simpa only [box52, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box52, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box52, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price52⟩))
                    ·
                      exact leaf box53 (139/125) (7/5) (23/100) 1 (61/100) (17/20) (2097/2500) (1977/10000) (15201/10000) (55791/10000)
                        (by simpa only [box53, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h57) (by simpa only [box53, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box53, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h55) (by simpa only [box53, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box53, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h6) (by simpa only [box53, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price53⟩))
          ·
            rcases le_total a (1:ℝ) with h58|h58
            ·
              rcases le_total j ((23/100):ℝ) with h59|h59
              ·
                exact leaf box54 (1/4) 1 0 (23/100) (92/125) (17/20) (2733/5000) (417/5000) (5337/2500) (33573/2000)
                  (by simpa only [box54, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box54, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box54, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box54, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box54, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box54, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h59)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price54⟩))
              ·
                rcases le_total j ((1/4):ℝ) with h60|h60
                ·
                  exact leaf box55 (1/4) 1 (23/100) (1/4) (92/125) (17/20) (2887/5000) (417/5000) (21071/10000) (33573/2000)
                    (by simpa only [box55, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box55, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box55, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box55, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box55, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h59) (by simpa only [box55, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h60)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price55⟩))
                ·
                  rcases le_total j ((2/5):ℝ) with h61|h61
                  ·
                    exact leaf box56 (1/4) 1 (1/4) (2/5) (92/125) (17/20) (1633/2000) (23/125) (2309/1250) (38043/5000)
                      (by simpa only [box56, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box56, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box56, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box56, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box56, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h60) (by simpa only [box56, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61)
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price56⟩))
                  ·
                    rcases le_total j ((7/10):ℝ) with h62|h62
                    ·
                      rcases le_total a ((3/10):ℝ) with h63|h63
                      ·
                        exact leaf box57 (1/4) (3/10) (2/5) (7/10) (961/1000) (17/20) (8757/10000) (2199/10000) (17633/10000) (12733/2000)
                          (by simpa only [box57, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box57, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h63) (by simpa only [box57, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box57, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box57, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61) (by simpa only [box57, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62)
                          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price57⟩))
                      ·
                        rcases le_total a ((2/5):ℝ) with h64|h64
                        ·
                          exact leaf box58 (3/10) (2/5) (2/5) (7/10) (471/500) (17/20) (9361/10000) (2549/10000) (16569/10000) (54923/10000)
                            (by simpa only [box58, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h63) (by simpa only [box58, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h64) (by simpa only [box58, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box58, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box58, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61) (by simpa only [box58, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62)
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price58⟩))
                        ·
                          rcases le_total a ((7/10):ℝ) with h65|h65
                          ·
                            rcases le_total g ((17/10):ℝ) with h66|h66
                            ·
                              exact leaf box59 (2/5) (7/10) (2/5) (7/10) (873/1000) 0 (2861/2500) (228/625) 0 (38377/10000)
                                (by simpa only [box59, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h64) (by simpa only [box59, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h65) (by simpa only [box59, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box59, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h66) (by simpa only [box59, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61) (by simpa only [box59, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62)
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price59))
                            ·
                              exact leaf box60 (2/5) (7/10) (2/5) (7/10) (429/500) 0 (2861/2500) (228/625) 0 (233/50)
                                (by simpa only [box60, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h64) (by simpa only [box60, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h65) (by simpa only [box60, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h66) (by simpa only [box60, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box60, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61) (by simpa only [box60, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62)
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price60))
                          ·
                            rcases le_total g ((17/10):ℝ) with h67|h67
                            ·
                              exact leaf box61 (7/10) 1 (2/5) (7/10) (377/500) 0 (10409/10000) (1561/5000) 0 (44843/10000)
                                (by simpa only [box61, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h65) (by simpa only [box61, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box61, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box61, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h67) (by simpa only [box61, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61) (by simpa only [box61, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62)
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price61))
                            ·
                              exact leaf box62 (7/10) 1 (2/5) (7/10) (92/125) 0 (1607/1250) (431/1000) 0 (39443/10000)
                                (by simpa only [box62, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h65) (by simpa only [box62, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box62, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h67) (by simpa only [box62, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box62, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h61) (by simpa only [box62, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62)
                                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price62))
                    ·
                      exact leaf box63 (1/4) 1 (7/10) 1 (92/125) 0 (14153/10000) (2433/5000) 0 (28771/10000)
                        (by simpa only [box63, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box63, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box63, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box63, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box63, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h62) (by simpa only [box63, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))
            ·
              rcases le_total g ((17/10):ℝ) with h68|h68
              ·
                rcases le_total g ((31/20):ℝ) with h69|h69
                ·
                  exact leaf box64 1 (7/5) 0 1 (603/1000) (17/20) (9783/10000) (557/2000) (15483/10000) (50269/10000)
                    (by simpa only [box64, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box64, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box64, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h5) (by simpa only [box64, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h69) (by simpa only [box64, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box64, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price64))
                ·
                  exact leaf box65 1 (7/5) 0 1 (149/250) 0 (2167/2000) (3343/10000) 0 (9273/2000)
                    (by simpa only [box65, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box65, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box65, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h69) (by simpa only [box65, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h68) (by simpa only [box65, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box65, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price65))
              ·
                rcases le_total a ((6/5):ℝ) with h70|h70
                ·
                  exact leaf box66 1 (6/5) 0 1 (327/500) 0 (1469/1250) (1899/5000) 0 (1119/250)
                    (by simpa only [box66, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h58) (by simpa only [box66, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h70) (by simpa only [box66, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h68) (by simpa only [box66, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box66, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box66, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price66))
                ·
                  exact leaf box67 (6/5) (7/5) 0 1 (291/500) 0 (3043/2500) (3997/10000) 0 (42531/10000)
                    (by simpa only [box67, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h70) (by simpa only [box67, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box67, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h68) (by simpa only [box67, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box67, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box67, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price67))
        ·
          rcases le_total g ((553/500):ℝ) with h71|h71
          ·
            rcases le_total g ((659/1000):ℝ) with h72|h72
            ·
              exact leaf box68 (7/5) (9/5) 0 1 (521/1000) (17/20) (4381/10000) (417/5000) (5177/5000) (25419/10000)
                (by simpa only [box68, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box68, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box68, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box68, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h72) (by simpa only [box68, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box68, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price68⟩))
            ·
              rcases le_total g ((883/1000):ℝ) with h73|h73
              ·
                exact leaf box69 (7/5) (9/5) 0 1 (511/1000) (17/20) (5389/10000) (417/5000) (7003/5000) (9877/1250)
                  (by simpa only [box69, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box69, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box69, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h72) (by simpa only [box69, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h73) (by simpa only [box69, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box69, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price69⟩))
              ·
                exact leaf box70 (7/5) (9/5) 0 1 (251/500) (17/20) (6423/10000) (417/5000) (15279/10000) (847/80)
                  (by simpa only [box70, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box70, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box70, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h73) (by simpa only [box70, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h71) (by simpa only [box70, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box70, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price70⟩))
          ·
            rcases le_total g ((1553/1000):ℝ) with h74|h74
            ·
              rcases le_total a ((8/5):ℝ) with h75|h75
              ·
                exact leaf box71 (7/5) (8/5) 0 1 (539/1000) (17/20) (4091/5000) (37/200) (15509/10000) (59783/10000)
                  (by simpa only [box71, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box71, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h75) (by simpa only [box71, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h71) (by simpa only [box71, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h74) (by simpa only [box71, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box71, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price71⟩))
              ·
                exact leaf box72 (8/5) (9/5) 0 1 (243/500) (17/20) (389/500) (1597/10000) (16019/10000) (34627/5000)
                  (by simpa only [box72, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h75) (by simpa only [box72, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box72, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h71) (by simpa only [box72, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h74) (by simpa only [box72, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box72, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price72⟩))
            ·
              rcases le_total a ((8/5):ℝ) with h76|h76
              ·
                exact leaf box73 (7/5) (8/5) 0 1 (261/500) 0 (11123/10000) (3489/10000) 0 (44511/10000)
                  (by simpa only [box73, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h4) (by simpa only [box73, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h76) (by simpa only [box73, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h74) (by simpa only [box73, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box73, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box73, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price73))
              ·
                exact leaf box74 (8/5) (9/5) 0 1 (471/1000) 0 (5081/5000) (2991/10000) 0 (25961/5000)
                  (by simpa only [box74, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h76) (by simpa only [box74, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box74, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h74) (by simpa only [box74, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box74, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box74, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price74))
      ·
        rcases le_total a ((3/10):ℝ) with h77|h77
        ·
          exact leaf box75 (1/4) (3/10) 0 1 (189/200) (17/20) (8757/10000) (2199/10000) (23633/10000) (1819/200)
            (by simpa only [box75, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box75, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h77) (by simpa only [box75, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box75, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box75, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box75, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price75⟩))
        ·
          rcases le_total j ((23/100):ℝ) with h78|h78
          ·
            exact leaf box76 (3/10) (9/5) 0 (23/100) (89/200) (17/20) (2733/5000) (417/5000) (6837/2500) (14988/625)
              (by simpa only [box76, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h77) (by simpa only [box76, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box76, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box76, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box76, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box76, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h78)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price76⟩))
          ·
            rcases le_total j ((1/4):ℝ) with h79|h79
            ·
              exact leaf box77 (3/10) (9/5) (23/100) (1/4) (89/200) (17/20) (2887/5000) (417/5000) (27071/10000) (14988/625)
                (by simpa only [box77, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h77) (by simpa only [box77, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box77, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box77, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box77, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h78) (by simpa only [box77, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h79)
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price77))
            ·
              rcases le_total a ((2/5):ℝ) with h80|h80
              ·
                exact leaf box78 (3/10) (2/5) (1/4) 1 (23/25) (17/20) (9361/10000) (2549/10000) (22569/10000) (39231/5000)
                  (by simpa only [box78, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h77) (by simpa only [box78, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h80) (by simpa only [box78, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box78, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box78, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h79) (by simpa only [box78, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                  (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price78))
              ·
                rcases le_total a ((1/2):ℝ) with h81|h81
                ·
                  exact leaf box79 (2/5) (1/2) (1/4) 1 (89/100) 0 (10021/10000) (583/2000) 0 (6861/1000)
                    (by simpa only [box79, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h80) (by simpa only [box79, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h81) (by simpa only [box79, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box79, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box79, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h79) (by simpa only [box79, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                    (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price79))
                ·
                  rcases le_total j ((2/5):ℝ) with h82|h82
                  ·
                    exact leaf box80 (1/2) (9/5) (1/4) (2/5) (89/200) (17/20) (1633/2000) (23/125) (3059/1250) (21739/2000)
                      (by simpa only [box80, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h81) (by simpa only [box80, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box80, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box80, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box80, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h79) (by simpa only [box80, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82)
                      (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price80))
                  ·
                    rcases le_total a (1:ℝ) with h83|h83
                    ·
                      exact leaf box81 (1/2) 1 (2/5) 1 (173/250) 0 (14153/10000) (2433/5000) 0 (41101/10000)
                        (by simpa only [box81, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h81) (by simpa only [box81, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h83) (by simpa only [box81, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box81, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box81, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box81, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                        (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price81))
                    ·
                      rcases le_total a ((7/5):ℝ) with h84|h84
                      ·
                        rcases le_total g ((49/20):ℝ) with h85|h85
                        ·
                          rcases le_total g ((89/40):ℝ) with h86|h86
                          ·
                            exact leaf box82 1 (7/5) (2/5) 1 (573/1000) 0 (16697/10000) (5837/10000) 0 (4283/1250)
                              (by simpa only [box82, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h83) (by simpa only [box82, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h84) (by simpa only [box82, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box82, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h86) (by simpa only [box82, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box82, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price82))
                          ·
                            exact leaf box83 1 (7/5) (2/5) 1 (141/250) 0 (20063/10000) (1731/2500) 0 (16067/5000)
                              (by simpa only [box83, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h83) (by simpa only [box83, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h84) (by simpa only [box83, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h86) (by simpa only [box83, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h85) (by simpa only [box83, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box83, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price83))
                        ·
                          exact leaf box84 1 (7/5) (2/5) 1 (137/250) 0 (20063/10000) (1731/2500) 0 (4423/1250)
                            (by simpa only [box84, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h83) (by simpa only [box84, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h84) (by simpa only [box84, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h85) (by simpa only [box84, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box84, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box84, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price84))
                      ·
                        rcases le_total g ((49/20):ℝ) with h87|h87
                        ·
                          rcases le_total a ((8/5):ℝ) with h88|h88
                          ·
                            exact leaf box85 (7/5) (8/5) (2/5) 1 (253/500) 0 (15957/10000) (557/1000) 0 (17953/5000)
                              (by simpa only [box85, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h84) (by simpa only [box85, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h88) (by simpa only [box85, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box85, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h87) (by simpa only [box85, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box85, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price85))
                          ·
                            exact leaf box86 (8/5) (9/5) (2/5) 1 (457/1000) 0 (13719/10000) (937/2000) 0 (42689/10000)
                              (by simpa only [box86, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h88) (by simpa only [box86, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box86, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h3) (by simpa only [box86, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h87) (by simpa only [box86, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box86, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price86))
                        ·
                          rcases le_total a ((8/5):ℝ) with h89|h89
                          ·
                            exact leaf box87 (7/5) (8/5) (2/5) 1 (123/250) 0 (6383/2500) (2083/2500) 0 (7351/2500)
                              (by simpa only [box87, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h84) (by simpa only [box87, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h89) (by simpa only [box87, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h87) (by simpa only [box87, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box87, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box87, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price87))
                          ·
                            exact leaf box88 (8/5) (9/5) (2/5) 1 (89/200) 0 (20851/10000) (7151/10000) 0 (1713/500)
                              (by simpa only [box88, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h89) (by simpa only [box88, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box88, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h87) (by simpa only [box88, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box88, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h82) (by simpa only [box88, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price88))
    ·
      rcases le_total g ((77/20):ℝ) with h90|h90
      ·
        exact leaf box89 (1/4) (9/5) 0 1 (211/500) 0 (37619/10000) (5233/5000) 0 (6927/2500)
          (by simpa only [box89, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box89, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box89, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h2) (by simpa only [box89, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h90) (by simpa only [box89, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box89, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price89))
      ·
        exact leaf box90 (1/4) (9/5) 0 1 (201/500) 0 (37619/10000) (5233/5000) 0 (7357/2000)
          (by simpa only [box90, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using al) (by simpa only [box90, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box90, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h90) (by simpa only [box90, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gu) (by simpa only [box90, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box90, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price90))
  ·
    rcases le_total g ((29/10):ℝ) with h91|h91
    ·
      rcases le_total g (2:ℝ) with h92|h92
      ·
        rcases le_total g ((553/500):ℝ) with h93|h93
        ·
          rcases le_total g ((659/1000):ℝ) with h94|h94
          ·
            rcases le_total g ((109/250):ℝ) with h95|h95
            ·
              exact leaf box91 (9/5) (9/4) 0 1 (429/1000) (17/20) (419/1250) (417/5000) (11053/10000) (25419/10000)
                (by simpa only [box91, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box91, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box91, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gl) (by simpa only [box91, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h95) (by simpa only [box91, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box91, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price91⟩))
            ·
              exact leaf box92 (9/5) (9/4) 0 1 (421/1000) (17/20) (43/100) (417/5000) (6327/5000) (26139/5000)
                (by simpa only [box92, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box92, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box92, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h95) (by simpa only [box92, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h94) (by simpa only [box92, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box92, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
                (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price92⟩))
          ·
            exact leaf box93 (9/5) (9/4) 0 1 (51/125) (17/20) (384/625) (417/5000) (13313/10000) (9877/1250)
              (by simpa only [box93, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box93, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box93, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h94) (by simpa only [box93, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h93) (by simpa only [box93, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box93, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price93⟩))
        ·
          rcases le_total g ((1553/1000):ℝ) with h96|h96
          ·
            exact leaf box94 (9/5) (9/4) 0 1 (99/250) (17/20) (1633/2000) (23/125) (3883/2500) (15027/2500)
              (by simpa only [box94, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box94, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box94, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h93) (by simpa only [box94, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h96) (by simpa only [box94, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box94, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inr ⟨by decide +kernel,by decide +kernel,price94⟩))
          ·
            exact leaf box95 (9/5) (9/4) 0 1 (77/200) 0 (1077/1000) (331/1000) 0 (23459/5000)
              (by simpa only [box95, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box95, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box95, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h96) (by simpa only [box95, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h92) (by simpa only [box95, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box95, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price95))
      ·
        rcases le_total g ((49/20):ℝ) with h97|h97
        ·
          exact leaf box96 (9/5) (9/4) 0 1 (3/8) 0 (926/625) (2567/5000) 0 (7791/2000)
            (by simpa only [box96, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box96, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box96, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h92) (by simpa only [box96, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h97) (by simpa only [box96, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box96, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price96))
        ·
          exact leaf box97 (9/5) (9/4) 0 1 (73/200) 0 (11997/5000) (7973/10000) 0 (3841/1250)
            (by simpa only [box97, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box97, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box97, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h97) (by simpa only [box97, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h91) (by simpa only [box97, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box97, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price97))
    ·
      rcases le_total g ((77/20):ℝ) with h98|h98
      ·
        exact leaf box98 (9/5) (9/4) 0 1 (347/1000) 0 0 0 0 0
          (by simpa only [box98, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box98, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box98, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h91) (by simpa only [box98, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h98) (by simpa only [box98, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box98, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price98))
      ·
        exact leaf box99 (9/5) (9/4) 0 1 (331/1000) 0 0 0 0 0
          (by simpa only [box99, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h1) (by simpa only [box99, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using au) (by simpa only [box99, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using h98) (by simpa only [box99, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using gu) (by simpa only [box99, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using jl) (by simpa only [box99, Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using ju)
          (by decide +kernel) (by decide +kernel) (by decide +kernel) (Or.inr (Or.inl price99))

end Borcea.ScaledDrift.Window.M450
