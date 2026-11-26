import Borcea.CriticalMoments
import Borcea.ExteriorIntegral

/-! The signed reciprocal budget used in the degree-149 beta bridge.
The source is `signed_beta_budget.tex` and the endpoint continuation's
`beta_bridge/proof.tex`. The sums below use the manuscript's inequality
multiplied by the degree, which removes the normalization denominators. -/

namespace Borcea

private theorem large_reciprocal_phase {q : ℂ} {τ : ℝ} (ht : 0 < τ)
    (hs : τ ≤ ‖q‖) (hu : ‖q‖ ≤ 1) :
    τ*q⁻¹.re ≤ q.re + 1-τ := by
  have hq := ht.trans_le hs
  have hτ := hs.trans hu
  have habs : |τ-‖q‖^2| ≤ (1-τ)*‖q‖ := by
    rw [abs_le]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ ‖q‖+τ by linarith)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 1+‖q‖ by linarith)]
  have hproduct := mul_le_mul habs (Complex.abs_re_le_norm q) (abs_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hτ) hq.le)
  rw [← abs_mul] at hproduct
  have hreal := (le_abs_self _).trans hproduct
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hq)]
  linarith only [show (τ-‖q‖^2)*q.re ≤ (1-τ)*‖q‖*‖q‖ by exact hreal]

/-- The cutoff subset contains exactly the critical occurrences with reciprocal
norm at most τ. Its complement contributes the signed term −a per occurrence. -/
theorem signed_beta_budget {m : ℕ} {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ)
    (ζ : Fin m → ℂ) (hsep : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖)
    (hbudget : ∑ j, ‖ζ j‖ ≤ m) (s : Finset (Fin m))
    (hs : ∀ j, j ∈ s ↔ ‖((a:ℂ)-ζ j)⁻¹‖ ≤ τ) :
    let q := fun j => ((a:ℂ)-ζ j)⁻¹
    (a-1)*(∑ j ∈ s, ‖(a:ℂ)*q j-1‖) ≤
      (a*τ-1)*((s.card:ℝ)-a*(sᶜ.card:ℝ))+a*∑ j, (q j).re := by
  classical
  let q (j : Fin m) := ((a:ℂ)-ζ j)⁻¹
  have ha0 : 0 ≤ a := by linarith
  have hq (j : Fin m) : ‖q j‖ ≤ 1 := by
    simpa [q] using inv_le_one_of_one_le₀ (hsep j)
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hsep j))
  let g (j : Fin m) := a*(q j).re + (a*τ)*(‖ζ j‖-1)
  have hsmall (j : Fin m) (hj : j ∈ s) :
      (a-1)*‖(a:ℂ)*q j-1‖ ≤ (a*τ-1)+g j := by
    have hid : (a:ℂ)*q j-1=ζ j*q j := by
      dsimp [q]; field_simp [hne j]; ring
    have hdiff : ‖(a:ℂ)*q j-1‖ ≤ ‖ζ j‖*τ := by
      rw [hid,norm_mul]; exact mul_le_mul_of_nonneg_left ((hs j).mp hj) (norm_nonneg _)
    have hreal := Complex.re_le_norm (1-(a:ℂ)*q j)
    rw [norm_sub_rev] at hreal
    simp only [Complex.sub_re,Complex.one_re,Complex.re_ofReal_mul] at hreal
    dsimp [g]
    nlinarith only [mul_le_mul_of_nonneg_left hdiff ha0,hreal]
  have hlarge (j : Fin m) (hj : j ∈ sᶜ) : 0 ≤ -a*(a*τ-1)+g j := by
    have hgt : τ ≤ ‖q j‖ := le_of_not_ge (fun h => (Finset.mem_compl.mp hj) ((hs j).mpr h))
    have he := large_reciprocal_phase hτ hgt (hq j)
    have hi : (q j)⁻¹.re = a-(ζ j).re := by simp [q]
    rw [hi] at he
    dsimp [g]
    nlinarith only [mul_le_mul_of_nonneg_left he ha0,
      mul_le_mul_of_nonneg_left (Complex.re_le_norm (ζ j)) (mul_nonneg ha0 hτ.le)]
  have hl := Finset.sum_le_sum hsmall
  have hr := Finset.sum_le_sum hlarge
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hl hr
  have hg : ∑ j, g j ≤ a*∑ j, (q j).re := by
    simp only [g,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    nlinarith only [mul_nonneg (mul_nonneg ha0 hτ.le) (sub_nonneg.mpr hbudget)]
  rw [← s.sum_add_sum_compl g] at hg
  change _ ≤ _ + a*∑ j, (q j).re
  nlinarith only [hl,hr,hg]

/-- The signed beta budget applied to the normalized ordinary roots and all
critical occurrences with multiplicity. -/
theorem physical_signed_beta_budget {m : ℕ} (hm : 1 ≤ m) (z : Fin (m+1) → ℂ)
    {a τ : ℝ} (ha : 1 < a) (hτ : 0 < τ) (hmean : ∑ i, ‖z i‖ = (m+1:ℕ))
    (hfar : ∀ ξ, (rootPoly z).derivative.eval ξ = 0 → 1 ≤ dist (a:ℂ) ξ)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (s : Finset (Fin m)) (hs : ∀ j, j ∈ s ↔ ‖((a:ℂ)-ζ j)⁻¹‖ ≤ τ) :
    let q := fun j => ((a:ℂ)-ζ j)⁻¹
    (a-1)*(∑ j ∈ s, ‖(a:ℂ)*q j-1‖) ≤
      (a*τ-1)*((s.card:ℝ)-a*(sᶜ.card:ℝ))+a*∑ j, (q j).re := by
  apply signed_beta_budget ha hτ ζ _ _ s hs
  · intro j
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    simpa only [dist_eq_norm] using hfar _ (Polynomial.isRoot_of_mem_roots hj)
  · have h := critical_convex_average (by omega : 2 ≤ m+1) z
      (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
      (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
    rw [hmean,div_self (by positivity)] at h
    rw [← hζ] at h
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Multiset.map_coe,Multiset.sum_coe,
      List.map_ofFn,List.sum_ofFn,Function.comp_def] at h
    exact (div_le_one (by exact_mod_cast (show 0 < m by omega))).mp h

/-- Exact finite-degree right side for the signed beta integral. This is the
stronger endpoint used below radius five in the degree-149 receipts. -/
theorem physical_beta_threshold {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ)
    (i : Fin (m+1)) {a : ℝ} (ha : 0 < a) (hi : z i = (a:ℂ))
    (hmean : ∑ j, ‖z j‖ = (m+1:ℕ))
    (hfar : ∀ ξ, (rootPoly z).derivative.eval ξ = 0 → 1 ≤ dist (a:ℂ) ξ) :
    ((m:ℝ)+1)*‖∫ t : ℝ in 0..1, ((rootPoly z).derivative.roots.map
        (fun ξ => 1+((a:ℂ)-ξ)⁻¹*((-(a:ℂ))*t))).prod‖ ≤ (((m:ℝ)+1-a)/m)^m := by
  classical
  let P := rootPoly z
  have hder : (m:ℝ)+1 ≤ ‖P.derivative.eval (z i)‖ := by
    rw [norm_derivative_eq_critical_product,hi,Nat.cast_add,Nat.cast_one]
    apply le_mul_of_one_le_right (by positivity)
    apply Multiset.one_le_prod
    intro x hx
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
    exact hfar w (Polynomial.isRoot_of_mem_roots hw)
  have hn : 0 < (m:ℝ)+1 := by positivity
  have hsimple := norm_pos_iff.mp (hn.trans_le hder)
  have h := congrArg norm (marked_integral_identity z i 0 hsimple)
  simp only [norm_mul, rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, norm_prod,zero_sub,norm_neg] at h
  change ‖z i‖*‖P.derivative.eval (z i)‖ * _ = ∏ j, ‖z j‖ at h
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i),mul_assoc] at h
  have hni : ‖z i‖ = a := by simp [hi,abs_of_pos ha]
  have h' := mul_left_cancel₀ (by simpa only [hni] using ha.ne') h
  let S := Finset.univ.erase i
  have hc : S.card = m := by simp [S]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => ‖z j‖) (Finset.mem_univ i)
  change (∑ j ∈ S, ‖z j‖)+‖z i‖ = _ at hsum
  rw [hmean,hni,Nat.cast_add,Nat.cast_one] at hsum
  have hprod := prod_le_mean_pow S (fun j => ‖z j‖) (by omega) (fun _ _ => norm_nonneg _)
  rw [hc,show (∑ j ∈ S, ‖z j‖) = (m:ℝ)+1-a by linarith] at hprod
  rw [hi] at h'
  exact (mul_le_mul_of_nonneg_right (hi ▸ hder) (norm_nonneg _)).trans (h'.le.trans hprod)

end Borcea
