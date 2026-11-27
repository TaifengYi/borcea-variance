import Borcea.EndpointShortcut

namespace Borcea

/-- A coefficient-ratio test for a normalized beta polynomial. Its first two
coefficients are one and each subsequent ratio is at most `r < 1`. -/
theorem endpointBeta_polynomial_lower (k : ℕ) (c : ℕ → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : ∀ j, 0 ≤ c j)
    (h0 : c 0 = 1) (h1 : r ≤ c 1) (hEnd : c (k+3) = 0)
    (hstep : ∀ j, j < k+2 → c (j+2) ≤ r*c (j+1))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (1-r)*c 2-(1+r)*(c 1-1) ≤ (1+r)*‖∑ j ∈ Finset.range (k+3), (c j:ℂ)*z^j‖ := by
  let F := ∑ j ∈ Finset.range (k+3), (c j:ℂ)*z^j
  let d (j : ℕ) := r*c (j+1)-c (j+2)
  let E := ∑ j ∈ Finset.range (k+2), (d j:ℂ)*z^(j+2)
  have hterm : (1-(r:ℂ)*z)*F=1+((c 1-r:ℝ):ℂ)*z-E := by
    have telescope (m : ℕ) :
        (1-(r:ℂ)*z)*(∑ j ∈ Finset.range (m+2), (c j:ℂ)*z^j) =
          1+((c 1-r:ℝ):ℂ)*z-(∑ j ∈ Finset.range m, (d j:ℂ)*z^(j+2))-
            (r:ℂ)*(c (m+1):ℂ)*z^(m+2) := by
      induction m with
      | zero => simp [Finset.sum_range_succ,h0]; ring
      | succ m ih =>
        rw [show m+1+2=m+2+1 by omega,Finset.sum_range_succ, mul_add,ih,Finset.sum_range_succ (n:=m)]
        dsimp [d]; push_cast; rw [pow_succ z (m+2)]; ring
    have h := telescope (k+1)
    dsimp [F,E]
    rw [Finset.sum_range_succ (n:=k+1)]
    simp only [d,show k+1+2=k+3 by omega,hEnd,sub_zero] at *
    push_cast at h ⊢
    linear_combination h
  have hd : ‖E‖ ≤ ∑ j ∈ Finset.range (k+2), d j := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    have hp : 0 ≤ d j := sub_nonneg.mpr (hstep j (Finset.mem_range.mp hj))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,norm_pow]
    exact mul_le_of_le_one_right hp (pow_le_one₀ (norm_nonneg _) hz)
  have hsum (m : ℕ) : (∑ j ∈ Finset.range m,d j) =
      (r-1)*(∑ j ∈ Finset.range m,c (j+1)) + c 1-c (m+1) := by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      simp only [Finset.sum_range_succ,ih,d]
      ring
  have h₂ : c 1+c 2 ≤ ∑ j ∈ Finset.range (k+2),c (j+1) := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show 2 ≤ k+2 by omega)) (fun i _ _ => hc (i+1)))
    simp [Finset.sum_range_succ,h1]
  have hb := hsum (k+2)
  rw [show k+2+1=k+3 by omega,hEnd,sub_zero] at hb
  have hmono := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr')
  have hs : 1=(1-(r:ℂ)*z)*F-((c 1-r:ℝ):ℂ)*z+E := by linear_combination hterm.symm
  have hab := norm_add_le ((1-(r:ℂ)*z)*F-((c 1-r:ℝ):ℂ)*z) E
  rw [← hs,norm_one] at hab
  have hsub := norm_sub_le ((1-(r:ℂ)*z)*F) (((c 1-r:ℝ):ℂ)*z)
  have hG := norm_sub_le (1:ℂ) ((r:ℂ)*z)
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr,
    Real.norm_of_nonneg (sub_nonneg.mpr h1)] at hG hsub
  have hG' := mul_le_mul_of_nonneg_right hG (norm_nonneg F)
  have hG'' := mul_le_mul_of_nonneg_right
    (show (1:ℝ)+r*‖z‖ ≤ 1+r by linarith [mul_le_of_le_one_right hr hz]) (norm_nonneg F)
  change _ ≤ (1+r)*‖F‖
  nlinarith only [hmono,hd,hb,hab,hsub,hG',hG'',mul_le_of_le_one_right (sub_nonneg.mpr h1) hz]

end Borcea
