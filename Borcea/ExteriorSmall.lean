import Borcea.ExteriorPhase

namespace Borcea

/-- The unscaled complex drift and imaginary quadratic moment in the
low-drift exterior sector. The derivative roots are counted with multiplicity. -/
theorem exterior_small_moments {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots.map (fun w => ((a:ℂ)-w)⁻¹)
    let K := ((n:ℝ)-1)/a
    let M := s.sum
    let Q := (s.map (fun q => q^2)).sum
    let W := (s.map (fun q => ‖q‖^2)).sum
    ‖M‖^2 ≤ 2*K*M.re ∧ Q.im^2 ≤ (28/3)*W*M.re := by
  classical
  let c := (rootPoly z).derivative.roots
  let m := c.card
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hap : 0<a := by linarith
  have hmc : (m:ℝ) = (n:ℝ)-1 := by
    dsimp [m,c]; rw [BorceaVariance.roots_card,Polynomial.natDegree_derivative]
    simp [rootPoly,Nat.cast_sub (by omega : 1 ≤ n)]
  obtain ⟨v,hv⟩ := BorceaVariance.multiset_fin_enumeration c
  let q (j : Fin m) := ((a:ℂ)-v j)⁻¹
  have hsum {α : Type} [AddCommMonoid α] (F : ℂ → α) : (c.map F).sum = ∑ j,F (v j) := by
    calc
      _ = (((List.ofFn v : List ℂ) : Multiset ℂ).map F).sum :=
        congrArg (fun t : Multiset ℂ => (t.map F).sum) hv.symm
      _ = _ := by simp [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hq (j : Fin m) : 1 ≤ ‖(a:ℂ)-v j‖ := by
    rw [← dist_eq_norm]
    apply hsep
    apply Polynomial.isRoot_of_mem_roots
    change v j ∈ c
    rw [← hv]; simp [List.mem_ofFn]
  have hvq (j : Fin m) : ‖1-(a:ℂ)*q j‖ ≤ ‖v j‖ := by
    have hd : (a:ℂ)-v j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hq j))
    have he : 1-(a:ℂ)*q j = -(v j*q j) := by dsimp [q]; field_simp; ring
    rw [he,norm_neg,norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    dsimp [q]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hq j)
  have hnorm := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean,div_self (by linarith : (n:ℝ) ≠ 0),div_le_one (by linarith)] at hnorm
  change (c.map norm).sum ≤ (n:ℝ)-1 at hnorm
  rw [hsum,← hmc] at hnorm
  let M := ∑ j,q j
  let Q := ∑ j,(q j)^2
  let W := ∑ j,‖q j‖^2
  let J := ∑ j,(q j).im^2
  have hW : 0 ≤ W := Finset.sum_nonneg (by intros; positivity)
  have hJ : 0 ≤ J := Finset.sum_nonneg (by intros; positivity)
  have hM : M.re = ∑ j,(q j).re := by simp [M,Complex.re_sum]
  have hsp : ‖(m:ℂ)-(a:ℂ)*M‖ ≤ (m:ℝ) := by
    have hh := (norm_sum_le Finset.univ (fun j => 1-(a:ℂ)*q j)).trans
      ((Finset.sum_le_sum (fun j _ => hvq j)).trans hnorm)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Finset.mul_sum,M] using hh
  have h1 : ‖M‖^2 ≤ 2*(((n:ℝ)-1)/a)*M.re := by
    have sq := pow_le_pow_left₀ (norm_nonneg _) hsp 2
    rw [Complex.sq_norm, Complex.normSq_sub] at sq
    simp [Complex.normSq_mul,Complex.mul_re] at sq
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hap)).mp
    have he : a^2 * (2*(((n:ℝ)-1)/a)*M.re) = 2*a*(m:ℝ)*M.re := by
      rw [hmc]; field_simp
    rw [he,Complex.sq_norm]; nlinarith only [sq]
  have hang := (angular_trace_floor hn z hap hmean hsep).2
  change a*(c.map _).sum ≤ 2*(1+a)*(c.map _).sum at hang
  rw [hsum,hsum] at hang
  change a*J ≤ 2*(1+a)*(∑ j,(q j).re) at hang
  rw [← hM] at hang
  have hMr : 0 ≤ M.re := by
    have h := (mul_nonneg hap.le hJ).trans hang
    exact nonneg_of_mul_nonneg_right h (by linarith : 0<2*(1+a))
  have hj : J ≤ (7/3)*M.re := by
    apply (mul_le_mul_iff_right₀ hap).mp
    nlinarith only [hang,mul_nonneg hMr (show 0≤a-6 by linarith)]
  have hQ : Q.im = 2*∑ j,(q j).re*(q j).im := by
    dsimp [Q]; rw [Complex.im_sum,Finset.mul_sum]; apply Finset.sum_congr rfl
    intro j _; simp [pow_two,Complex.mul_im]; ring
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (q j).re) (fun j=> (q j).im)
  have hr : (∑ j,(q j).re^2) ≤ W := by
    apply Finset.sum_le_sum; intro j _; rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq_nonneg (q j).im]
  have h2 : Q.im^2 ≤ (28/3)*W*M.re := by
    rw [hQ]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hr hJ,mul_le_mul_of_nonneg_left hj hW]
  dsimp only
  simp only [Multiset.map_map,Function.comp_def]
  change ‖(c.map _).sum‖^2 ≤ _ ∧ Complex.im ((c.map _).sum)^2 ≤ _ * (c.map _).sum * Complex.re ((c.map _).sum)
  change ‖(c.map _).sum‖^2 ≤ 2*(((n:ℝ)-1)/a)*Complex.re ((c.map _).sum) ∧ _
  simp only [hsum]; exact ⟨h1,h2⟩

end Borcea
