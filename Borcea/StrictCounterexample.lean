import Borcea.Counterexample

namespace Borcea

/-- A strict violation admits coordinates in which both the trial cost and
the separation inequalities are strict. This permits use of strict-separation
lemmas about reciprocals of the critical points. -/
theorem normalize_strict_counterexample {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    (z : Fin n → ℂ) (i : Fin n) (hbad : ¬ MarkedBound p z i) :
    ∃ (y : Fin n → ℂ) (a : ℝ) (c : ℂ), 0 ≤ a ∧ y i = (a : ℂ) ∧
      (∑ j, y j) = 0 ∧ (∑ j, dist (y j) c ^ p) < n ∧
      (∀ ξ, (rootPoly y).derivative.eval ξ = 0 → 1 < dist (y i) ξ) := by
  obtain ⟨y,a,c,ha,hi,hcent,hcost,hfar,_⟩ := normalize_counterexample hn hp z i hbad
  let A := ∑ j, dist (y j) c ^ p
  have hA : A < n := hcost
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  let B := ((n:ℝ)+1)/(A+1)
  have hden : 0 < A+1 := by positivity
  have hB : 1 < B := (one_lt_div hden).mpr (by linarith)
  have hBA : B*A < n := by
    dsimp [B]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  let k := B^(p⁻¹)
  have hk : 1 < k := Real.one_lt_rpow hB (inv_pos.mpr hp)
  have hk0 := zero_lt_one.trans hk
  have hkn : ‖(k:ℂ)‖ = k := by simp [Real.norm_of_nonneg hk0.le]
  have hkne : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hkp : k^p = B := Real.rpow_inv_rpow (zero_le_one.trans hB.le) hp.ne'
  refine ⟨fun j => (k:ℂ)*y j, k*a, (k:ℂ)*c, mul_nonneg hk0.le ha, by simp [hi],
    by rw [← Finset.mul_sum,hcent,mul_zero], ?_, ?_⟩
  · simpa only [dist_eq_norm, ← mul_sub, norm_mul, hkn, Real.mul_rpow hk0.le (norm_nonneg _),
      ← Finset.mul_sum, hkp, A] using! hBA
  · intro ξ hξ
    let w := ξ/(k:ℂ)
    have hw : (k:ℂ)*w = ξ := by simp [w,hkne,mul_comm (k:ℂ)]
    have he := derivative_eval_affine y (k:ℂ) 0 w
    simp only [sub_zero,hw,hξ] at he
    have hwc := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hkne)
    have h := hfar w hwc
    rw [← hw,dist_eq_norm, ← mul_sub,norm_mul,hkn, ← dist_eq_norm]
    exact hk.trans_le (le_mul_of_one_le_right hk0.le h)

end Borcea
