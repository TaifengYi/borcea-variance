import Borcea.LargeDegree

/-! Translation to a geometric median, division by the mean radius and rotation
of the marked zero onto the nonnegative real axis. -/

namespace Borcea

/-- A unit multiplier rotates a complex number onto the nonnegative real axis. -/
theorem exists_rotating_unit (v : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u * v = (‖v‖ : ℂ) := by
  by_cases hv : v = 0
  · exact ⟨1, norm_one, by simp [hv]⟩
  have hp := norm_pos_iff.mpr hv
  refine ⟨(starRingEnd ℂ v) / (‖v‖ : ℂ), ?_, ?_⟩
  · simp [hp.ne']
  · rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

/-- Normalization preserves the geometric median and the scaled critical-disk
product. The marked zero may coincide with the median. -/
theorem normalize_at_mark_affine {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (hrsum : (∑ j, dist (z j) c) = (n : ℝ) * r)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d) :
    ∃ (y : Fin n → ℂ) (k : ℂ), k ≠ 0 ∧ y = (fun j => k*(z j-c)) ∧
      y i = (dist (z i) c / r : ℝ) ∧
      (∑ j, ‖y j‖) = n ∧ (∀ d : ℂ, (∑ j, ‖y j‖) ≤ ∑ j, dist (y j) d) ∧
      ∀ x w : ℂ, dist (k*(x-c)) (k*(w-c)) = dist x w / r := by
  obtain ⟨u, hu, hui⟩ := exists_rotating_unit (z i - c)
  let F := fun x : ℂ => u * (x - c) / (r : ℂ)
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have hr0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hFc : F c = 0 := by simp [F]
  have hscale (x y : ℂ) : dist (F x) (F y) = dist x y / r := by
    simp only [F, dist_eq_norm, ← sub_div, ← mul_sub, sub_sub_sub_cancel_right,
      norm_div, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hnorm (j : Fin n) : ‖F (z j)‖ = dist (z j) c / r := by
    simpa [hFc] using hscale (z j) c
  have hsurj : Function.Surjective F := by
    intro d
    refine ⟨d * r / u + c, ?_⟩
    dsimp [F]
    rw [add_sub_cancel_right]
    field_simp
  refine ⟨F ∘ z, u/r, div_ne_zero hu0 hr0, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    simp [F, div_mul_eq_mul_div]
  · simp [F, hui, dist_eq_norm]
  · change (∑ j, ‖F (z j)‖) = n
    simp_rw [hnorm]
    rw [← Finset.sum_div, hrsum, mul_div_cancel_right₀ _ hr.ne']
  · intro d
    obtain ⟨e, rfl⟩ := hsurj d
    change (∑ j, ‖F (z j)‖) ≤ ∑ j, dist (F (z j)) (F e)
    simp_rw [hnorm, hscale, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hm e) hr.le
  · intro x w
    simpa only [F, div_mul_eq_mul_div] using hscale x w

/-- The scalar checker uses the marked distances of the normalized tuple. -/
theorem normalize_at_mark {n : ℕ} (z : Fin n → ℂ) (i : Fin n) (c : ℂ) {r : ℝ}
    (hr : 0 < r) (hrsum : (∑ j, dist (z j) c) = (n : ℝ) * r)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d) :
    ∃ y : Fin n → ℂ, y i = (dist (z i) c / r : ℝ) ∧
      (∑ j, ‖y j‖) = n ∧ (∀ d : ℂ, (∑ j, ‖y j‖) ≤ ∑ j, dist (y j) d) ∧
      ∀ j, dist (y i) (y j) = dist (z i) (z j) / r := by
  obtain ⟨y,k,_,hy,hi,hs,hm',hscale⟩ := normalize_at_mark_affine z i c hr hrsum hm
  exact ⟨y,hi,hs,hm',fun j => hy ▸ hscale (z i) (z j)⟩

/-- Transfer the scalar product test from a normalized tuple to the original
tuple and all trial centers. -/
theorem markedBound_of_normalized_product {n : ℕ} (hn : 2 ≤ n)
    (z y : Fin n → ℂ) (i : Fin n) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hrsum : (∑ j, dist (z j) c) = (n : ℝ) * r)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hscale : ∀ j, dist (y i) (y j) = dist (z i) (z j) / r)
    (hsq : (∏ j ∈ Finset.univ.erase i, dist (y i) (y j)) ^ 2 ≤ (n : ℝ)^2) :
    MarkedBound 1 z i := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase i
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hprod : (∏ j ∈ S, dist (y i) (y j)) ≤ n := by
    change (∏ j ∈ S, dist (y i) (y j)) ^ 2 ≤ _ at hsq
    nlinarith
  simp_rw [hscale] at hprod
  rw [Finset.prod_div_distrib, Finset.prod_const] at hprod
  have hc : S.card = n-1 := by simp [S]
  rw [hc] at hprod
  obtain ⟨w,hw,hdist⟩ := critical_in_disk_of_product hn z i hr.le
    ((div_le_iff₀ (pow_pos hr _)).mp hprod)
  intro d
  refine ⟨w,hw,?_⟩
  simp only [Real.rpow_one]
  apply hdist.trans
  apply (le_div_iff₀ hnpos).mpr
  rw [mul_comm, ← hrsum]
  exact hm d

end Borcea
