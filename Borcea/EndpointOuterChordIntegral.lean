import Borcea.EndpointOuterChordQuadrature

namespace Borcea.OuterChord
open BorceaVariance MeasureTheory Set

theorem integral_bound (b : Box) (N : ℕ) (hn : 0<N) (cost : sumCost b N (N+1)<890000)
    (F : ℝ→ℝ) (cont : Continuous F) {B : ℝ} (bp : 0<B) (cap : B≤46)
    (cells : ∀j<N+1,∀t∈Icc (0:ℝ) 1,(node N j:ℝ)≤B*t → B*t≤(node N (j+1):ℝ) →
      F t≤B^2*(nodePrice b (node N j) (node N (j+1)):ℝ)) :
    (∫t in (0:ℝ)..1,t*F t)<89/100 := by
  let P (j : ℕ) := (node N j:ℝ)
  let U (j : ℕ) := (nodePrice b (node N j) (node N (j+1)):ℝ)
  have npos : 0<(N:ℝ) := by exact_mod_cast hn
  have base : P 0=0 := by simp [P,node]
  have top : B≤P (N+1) := by simpa [P,node] using cap
  have non j : 0≤P j := by dsimp [P,node];split_ifs <;> push_cast <;> positivity
  have inc j (hj : j<N+1) : P j≤P (j+1) := by
    have il : j≤N := by omega
    simp only [P,node,if_pos il]
    split_ifs with h
    · push_cast
      apply div_le_div_of_nonneg_right _ npos.le
      linarith
    · have eq : j=N := by omega
      subst j
      push_cast
      apply (div_le_iff₀ npos).mpr
      all_goals try nlinarith only [npos]
  have expNon (y : ℚ) : 0≤FockArithmetic.expUp y := by
    unfold FockArithmetic.expUp FockArithmetic.scale;positivity
  have priceNon j (_ : j<N+1) : 0≤U j := by
    apply Rat.cast_nonneg.mpr
    dsimp only [nodePrice]
    split_ifs
    · apply le_min <;> apply mul_nonneg (by norm_num) (expNon _)
    · apply mul_nonneg (by norm_num) (expNon _)
  have h := clipped_quadrature P U F cont bp base top non inc priceNon cells
  apply h.trans_lt
  have total : (∑j∈Finset.range (N+1),(P (j+1)^2-P j^2)/2*U j)≤(sumCost b N (N+1):ℝ)/1000000 := by
    simp only [sumCost,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_le_sum
    intro j _
    let y := 1000000*((node N (j+1))^2-(node N j)^2)/2*nodePrice b (node N j) (node N (j+1))
    have hy := (Rat.cast_le (K:=ℝ)).mpr (Nat.le_ceil y)
    dsimp only [y] at hy
    dsimp only [P,U,panelPrice]
    push_cast at hy ⊢
    linarith only [hy]
  apply total.trans_lt
  have sc : (sumCost b N (N+1):ℝ)<890000 := by exact_mod_cast cost
  linarith only [sc]

end Borcea.OuterChord