import Borcea.ExteriorBulk

/-! Reciprocal second moments and the positive-drift branch at exterior marks. -/

namespace Borcea

private lemma exterior_mass_point {a : ℝ} (ha : 6 ≤ a) (w : ℂ) (hd : 1 ≤ ‖(a:ℂ)-w‖) :
    a^2*‖((a:ℂ)-w)⁻¹‖^2 ≤ 1+(a+1)*‖w‖ := by
  let d := ‖(a:ℂ)-w‖
  have h1 : 1 ≤ d := hd
  have hp : 0 < d := by linarith
  have ht : a ≤ d+‖w‖ := by
    simpa [d,abs_of_nonneg (by linarith : 0 ≤ a)] using norm_sub_le_norm_sub_add_norm_sub (a:ℂ) w (0:ℂ)
  rw [norm_inv, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hp)]
  have h2 : a+d ≤ (a+1)*d^2 := by
    nlinarith only [mul_nonneg (by linarith : 0≤a) (show 0≤d^2-1 by nlinarith only [h1,sq_nonneg (d-1)]),
      mul_nonneg hp.le (sub_nonneg.mpr h1)]
  nlinarith only [mul_le_mul_of_nonneg_right (show a-d ≤ ‖w‖ by linarith) (by linarith : 0≤a+d),
    mul_le_mul_of_nonneg_right h2 (norm_nonneg w)]

private lemma exterior_mass_sum {a : ℝ} (ha : 6 ≤ a) (s : Multiset ℂ)
    (hs : ∀ v ∈ s, 1 ≤ ‖(a:ℂ)-v‖) :
    a^2*(s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum ≤ s.card + (a+1)*(s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have h1 := exterior_mass_point ha w (hs w (by simp))
    have h2 := ih (fun v hv => hs v (Multiset.mem_cons_of_mem hv))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,Nat.cast_one]
    linarith

/-- The bound k ≤ 4/3 for the actual reciprocal second moment. -/
theorem exterior_reciprocal_mass {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w) :
    ((rootPoly z).derivative.roots.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum ≤
      (4/3)*(((n:ℝ)-1)/a) := by
  let s := (rootPoly z).derivative.roots
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hap : 0 < a := by linarith
  have hc : (s.card:ℝ) = (n:ℝ)-1 := by
    dsimp [s]; rw [BorceaVariance.roots_card, Polynomial.natDegree_derivative]
    simp [rootPoly, Nat.cast_sub (by omega : 1 ≤ n)]
  have hnorm := critical_convex_average hn z
    (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  rw [hmean, div_self (by linarith : (n:ℝ) ≠ 0), div_le_one (by linarith)] at hnorm
  change (s.map norm).sum ≤ (n:ℝ)-1 at hnorm
  have h := exterior_mass_sum ha s (fun v hv => by
    simpa only [dist_eq_norm] using hsep v (Polynomial.isRoot_of_mem_roots hv))
  rw [hc] at h
  change (s.map _).sum ≤ _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hap)).mp
  have hscale : a^2*((4/3)*(((n:ℝ)-1)/a)) = (4/3)*a*((n:ℝ)-1) := by field_simp
  rw [hscale]
  nlinarith only [h, mul_le_mul_of_nonneg_left hnorm (by linarith : 0 ≤ a+1),
    mul_nonneg (show 0≤a-6 by linarith) (show 0≤(n:ℝ)-1 by linarith)]

end Borcea
