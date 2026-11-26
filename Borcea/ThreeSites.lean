import Borcea.Cubic
import Borcea.Analytic
import Borcea.Monotonicity
import Borcea.Variance

namespace Borcea

open Polynomial
open scoped ComplexConjugate

private lemma apolar_weights {m k : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ q : ℂ, ‖q‖ ≤ k ∧ ‖1-q‖ ≤ m ∧
      ((m+k : ℝ) : ℂ) * (q + conj q) = 2 * (k : ℂ) ∧
      ((m+k : ℝ) : ℂ) * (q * conj q) = (k : ℂ) * (m+1) := by
  have hs : 0 < m+k := by linarith
  let r := k / (m+k)
  let H := k*(m+1)/(m+k)
  have hdiff : H-r^2 = k*m*(m+k+1)/(m+k)^2 := by dsimp [H,r]; field_simp; ring
  have hd : 0 ≤ H-r^2 := by rw [hdiff]; positivity
  let q : ℂ := ⟨r, Real.sqrt (H-r^2)⟩
  have hy := Real.sq_sqrt hd
  have hnorm : ‖q‖^2 = H := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change r*r + _ = _
    nlinarith [hy]
  have hnorm' : ‖1-q‖^2 = m*(k+1)/(m+k) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [q]
    calc
      _ = 1 - 2*r + H := by nlinarith [hy]
      _ = _ := by dsimp [H,r]; field_simp; ring
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · have h : H ≤ k := by
      apply (div_le_iff₀ hs).2
      nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hk)]
    nlinarith [mul_nonneg (show 0 ≤ k by linarith) (sub_nonneg.mpr hk), norm_nonneg q]
  · have h : m*(k+1)/(m+k) ≤ m := by
      apply (div_le_iff₀ hs).2
      nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm)]
    nlinarith [mul_nonneg (show 0 ≤ m by linarith) (sub_nonneg.mpr hm), norm_nonneg (1-q)]
  · apply Complex.ext <;> simp [q,r,Complex.mul_re,Complex.mul_im]
    field_simp
    ring
  · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    dsimp [H]
    push_cast
    field_simp [show (m : ℂ)+(k : ℂ) ≠ 0 by exact_mod_cast hs.ne']

private lemma weighted_three_mark (a b c d : ℂ) {m k : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ w : ℂ, (w-b)*(w-c) + (m : ℂ)*(w-a)*(w-c) + (k : ℂ)*(w-a)*(w-b) = 0 ∧
      dist a w ≤ (dist a d + m * dist b d + k * dist c d) / (1+m+k) := by
  let B := b-a
  let C := c-a
  let N : ℂ := 1+(m : ℂ)+(k : ℂ)
  let L : ℂ := (k+1)*B + (m+1)*C
  have hsR : 0 < m+k := by linarith
  have hs : (m : ℂ)+(k : ℂ) ≠ 0 := by exact_mod_cast hsR.ne'
  have hnR : 0 < 1+m+k := by linarith
  have hn : N ≠ 0 := by dsimp [N]; exact_mod_cast hnR.ne'
  obtain ⟨q, hq, hq', hsum, hprod⟩ := apolar_weights hm hk
  push_cast at hsum hprod
  let h (w : ℂ) := (1-w)*B+w*C
  let R := dist a d + m*dist b d + k*dist c d
  have bound (t : ℂ) (ht : ‖t‖ ≤ k) (ht' : ‖1-t‖ ≤ m) : ‖h t‖ ≤ R := by
    have he : h t = (d-a)+(1-t)*(b-d)+t*(c-d) := by dsimp [h,B,C]; ring
    rw [he]
    calc
      _ ≤ (‖d-a‖ + ‖1-t‖*‖b-d‖) + ‖t‖*‖c-d‖ := by
        grw [norm_add_le, norm_add_le, norm_mul, norm_mul]
      _ ≤ R := by
        dsimp [R]
        simp only [dist_eq_norm, norm_sub_rev (a := d) (b := a)]
        gcongr
  have hbq := bound q hq hq'
  have hbr := bound (conj q) (by simpa using hq)
    (by rw [show 1-conj q = conj (1-q) by simp, Complex.norm_conj]; exact hq')
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (L^2-4*N*B*C) (by decide : 0<2)
  let u := (L+x)/2
  let v := (L-x)/2
  have huv : u+v=L := by dsimp [u,v]; ring
  have hprod' : u*v = N*B*C := by dsimp [u,v]; linear_combination -hx/4
  have hap : 2*u*v - (h q+h (conj q))*(u+v) + 2*h q*h (conj q) = 0 := by
    rw [show 2*u*v = 2*(u*v) by ring, hprod', huv]
    apply mul_left_cancel₀ hs
    dsimp [N,L,h]
    linear_combination (B-C)*(((k:ℂ)+1)*B+((m:ℂ)+1)*C-2*B)*hsum +
      2*(C-B)^2*hprod
  have hdisc := quadratic_apolar_disk hbq hbr hap
  have crit (y : ℂ) (hy : y^2-L*y+N*B*C=0) (hyr : ‖y‖ ≤ R) :
      ∃ w : ℂ, (w-b)*(w-c) + (m : ℂ)*(w-a)*(w-c) + (k : ℂ)*(w-a)*(w-b) = 0 ∧
        dist a w ≤ R / (1+m+k) := by
    refine ⟨a+y/N, ?_, ?_⟩
    · field_simp [hn]
      dsimp [N,L,B,C] at hy ⊢
      linear_combination (1+(m:ℂ)+(k:ℂ))*hy
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_div]
      have hnorm : ‖N‖ = 1+m+k := by
        rw [show N = ((1+m+k : ℝ) : ℂ) by simp [N], Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hnR]
      rw [hnorm]
      exact div_le_div_of_nonneg_right hyr hnR.le
  rcases hdisc with hu | hv
  · apply crit u _ hu
    dsimp [u]
    linear_combination hx/4
  · apply crit v _ hv
    dsimp [v]
    linear_combination hx/4

private theorem endpoint_of_other_two {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (b c : ℂ) (h : ∀ j, j ≠ i → z j = b ∨ z j = c) :
    MarkedBound 1 z i := by
  classical
  let s := Finset.univ.erase i
  let S := s.filter (fun j => z j = b)
  let T := s.filter (fun j => z j ≠ b)
  have hS (j) (hj : j ∈ S) : z j = b := (Finset.mem_filter.mp hj).2
  have hT (j) (hj : j ∈ T) : z j = c := by
    obtain ⟨hjs,hjb⟩ := Finset.mem_filter.mp hj
    exact (h j (Finset.mem_erase.mp hjs).1).resolve_left hjb
  by_cases hSne : S.Nonempty
  swap
  · apply markedBound_of_two_sites hn z i (z i) c
    intro j
    by_cases hji : j = i
    · exact Or.inl (congrArg z hji)
    · right
      exact (h j hji).resolve_left (fun hzb => hSne ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hji, by simp⟩, hzb⟩⟩)
  by_cases hTne : T.Nonempty
  swap
  · apply markedBound_of_two_sites hn z i (z i) b
    intro j
    by_cases hji : j = i
    · exact Or.inl (congrArg z hji)
    · right
      by_contra hzb
      exact hTne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, by simp⟩, hzb⟩⟩
  obtain ⟨M,hM⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hSne)
  obtain ⟨K,hK⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hTne)
  have hcards : S.card + T.card = n-1 := by
    simpa [s] using Finset.card_filter_add_card_filter_not (s := s) (p := fun j => z j = b)
  have hnR : (n : ℝ) = 1+((M:ℝ)+1)+((K:ℝ)+1) := by
    exact_mod_cast (show n=1+(M+1)+(K+1) by omega)
  have hP : rootPoly z = (X - C (z i)) * (X-C b)^(M+1) * (X-C c)^(K+1) := by
    rw [rootPoly, ← Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i),
      mul_assoc]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun j => z j=b)]
    congr 1
    · calc
        _ = ∏ _j ∈ S, (X - C b) := Finset.prod_congr rfl fun j hj => by rw [hS j hj]
        _ = _ := by simp [hM]
    · calc
        _ = ∏ _j ∈ T, (X - C c) := Finset.prod_congr rfl fun j hj => by rw [hT j hj]
        _ = _ := by simp [hK]
  intro d
  obtain ⟨w,hw,hcost⟩ := weighted_three_mark (z i) b c d
    (m := (M:ℝ)+1) (k := (K:ℝ)+1)
    (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by linarith [Nat.cast_nonneg (α := ℝ) K])
  refine ⟨w, ?_, ?_⟩
  · rw [hP]
    simp only [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one,
      one_mul, eval_add, eval_mul, eval_X, eval_sub, eval_C,
      eval_pow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ (w-b) M,
      pow_succ (w-c) K]
    push_cast at hw
    linear_combination (w-b)^M * (w-c)^K * hw
  · have hsum : ∑ j, dist (z j) d = dist (z i) d +
          ((M:ℝ)+1)*dist b d + ((K:ℝ)+1)*dist c d := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => dist (z j) d) (Finset.mem_univ i),
        add_assoc]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => z j=b)]
      congr 1
      · calc
          _ = ∑ _j ∈ S, dist b d := Finset.sum_congr rfl fun j hj => by rw [hS j hj]
          _ = _ := by simp [hM,nsmul_eq_mul]
      · calc
          _ = ∑ _j ∈ T, dist c d := Finset.sum_congr rfl fun j hj => by rw [hT j hj]
          _ = _ := by simp [hK,nsmul_eq_mul]
    simpa only [Real.rpow_one, hsum, hnR] using! hcost

/-- All degrees and arbitrary multiplicities when the tuple has at most
three distinct values, as in the manuscript's three-site endpoint theorem. -/
theorem markedBound_of_three_sites {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (z : Fin n → ℂ) (i : Fin n) (a b c : ℂ)
    (h : ∀ j, z j = a ∨ z j = b ∨ z j = c) : MarkedBound p z i := by
  apply MarkedBound.mono (p := 1) _ zero_lt_one hp
  by_cases hrep : ∃ j, j ≠ i ∧ z j = z i
  · obtain ⟨j,hji,he⟩ := hrep
    exact markedBound_of_repetition zero_lt_one z hji he
  · rcases h i with hi | hi | hi
    · exact endpoint_of_other_two hn z i b c fun j hj =>
        (h j).resolve_left fun he => hrep ⟨j,hj,he.trans hi.symm⟩
    · apply endpoint_of_other_two hn z i a c
      intro j hj
      rcases h j with he | he | he
      · exact Or.inl he
      · exact (hrep ⟨j,hj,he.trans hi.symm⟩).elim
      · exact Or.inr he
    · apply endpoint_of_other_two hn z i a b
      intro j hj
      rcases h j with he | he | he
      · exact Or.inl he
      · exact Or.inr he
      · exact (hrep ⟨j,hj,he.trans hi.symm⟩).elim

/-- Polynomial version of the three-site theorem. The hypothesis counts
distinct roots, while the moment in the conclusion counts their multiplicities. -/
theorem polynomial_three_sites {P : Polynomial ℂ} (hn : 2 ≤ P.natDegree)
    (hsites : P.roots.toFinset.card ≤ 3) {p : ℝ} (hp : 1 ≤ p) {a : ℂ} (ha : P.IsRoot a) :
    ∃ w : ℂ, P.derivative.IsRoot w ∧
      dist a w ≤ ⨅ c : ℂ,
        ((P.roots.map (fun b => dist b c ^ p)).sum / (P.natDegree : ℝ)) ^ p⁻¹ := by
  classical
  have hP : P ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨s,hsub,hcard⟩ := Infinite.exists_superset_card_eq P.roots.toFinset 3 hsites
  obtain ⟨x,y,v,_,_,_,hs⟩ := Finset.card_eq_three.mp hcard
  apply polynomial_of_marked_bounds (lt_of_lt_of_le zero_lt_one hp) hP _ ha
  intro n z hdeg hz i
  apply markedBound_of_three_sites (hdeg ▸ hn) hp z i x y v
  intro j
  have hmem := hsub (Multiset.mem_toFinset.mpr (hz j))
  simpa [hs] using hmem

end Borcea
