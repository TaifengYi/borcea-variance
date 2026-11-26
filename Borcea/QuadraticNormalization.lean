import Borcea.StrictCounterexample
import Borcea.StrictPowerMean
import Borcea.Cocircular
import Mathlib.Analysis.CStarAlgebra.Classes

/-! A second normalization for finite-exponent certificates. Dilation
preserves strict critical separation when the ordinary mean square is below
one. A strict centered power-mean inequality then preserves the trial cost. -/

namespace Borcea

private theorem dilate_to_unit_mean_square {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (y : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (hi : y i = (a:ℂ))
    (hz : ∑ j, y j = 0) (hf : ∀ w, (rootPoly y).derivative.eval w = 0 → 1 < dist (y i) w)
    (U : ℝ) (hU : (∑ j, ‖y j‖^2)/(n:ℝ) = U) (hpos : 0 < U) (hsmall : U < 1)
    (hcost : (∑ j, ‖y j‖^p)/(n:ℝ) < U^(p/2)) :
    ∃ (v : Fin n → ℂ) (b : ℝ) (c : ℂ), 0 ≤ b ∧ v i = (b:ℂ) ∧ (∑ j, v j) = 0 ∧
      (∑ j, dist (v j) c^p) < n ∧ 1 ≤ (∑ j, ‖v j‖^2)/(n:ℝ) ∧
      (∀ w, (rootPoly v).derivative.eval w = 0 → 1 < dist (v i) w) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let k := (Real.sqrt U)⁻¹
  have hroot : 0 < Real.sqrt U := Real.sqrt_pos.mpr hpos
  have hk : 0 < k := inv_pos.mpr hroot
  have hk1 : 1 ≤ k := (one_le_inv₀ hroot).2 (by nlinarith [Real.sq_sqrt hpos.le])
  have hkne : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have normk : ‖(k:ℂ)‖ = k := by simp [Real.norm_of_nonneg hk.le]
  have powk : k^p * U^(p/2) = 1 := by
    dsimp [k]
    rw [Real.inv_rpow hroot.le,Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    rw [show (1 / 2:ℝ)*p = p/2 by ring]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne'
  have sqk : k^2 * U = 1 := by
    dsimp [k]
    rw [inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  refine ⟨fun j => (k:ℂ)*y j, k*a, 0, mul_nonneg hk.le ha, by simp [hi],
    by rw [← Finset.mul_sum,hz,mul_zero], ?_, ?_, ?_⟩
  · simp only [dist_zero_right,norm_mul,normk,Real.mul_rpow hk.le (norm_nonneg _),← Finset.mul_sum]
    have h := mul_lt_mul_of_pos_left hcost (Real.rpow_pos_of_pos hk p)
    rw [powk, ← mul_div_assoc,div_lt_one hnR] at h
    exact h
  · simp only [norm_mul,normk,mul_pow,← Finset.mul_sum,mul_div_assoc,hU,sqk,le_refl]
  · intro ξ hξ
    let w := ξ/(k:ℂ)
    have hw : (k:ℂ)*w = ξ := by simp [w,hkne,mul_comm (k:ℂ)]
    have he := derivative_eval_affine y (k:ℂ) 0 w
    simp only [sub_zero,hw,hξ] at he
    have hwc := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hkne)
    rw [← hw,dist_eq_norm,← mul_sub,norm_mul,normk,← dist_eq_norm]
    exact (hf w hwc).trans_le (le_mul_of_one_le_left dist_nonneg hk1)

private theorem contradict_strict_configuration {n : ℕ} {p : ℝ} (hp : 0 < p)
    (y : Fin n → ℂ) (i : Fin n) (c : ℂ) (hcost : (∑ j, dist (y j) c^p) < n)
    (hf : ∀ w, (rootPoly y).derivative.eval w = 0 → 1 < dist (y i) w) :
    ¬ MarkedBound p y i := by
  intro hb
  obtain ⟨w,hw,hd⟩ := hb c
  have hupper := (div_lt_one (by exact_mod_cast i.pos : 0 < (n:ℝ))).2 hcost
  exact (not_lt_of_ge (Real.one_lt_rpow (hf w hw) hp).le) (hd.trans_lt hupper)

/-- At either finite-register exponent a violation forces a tuple with
strict critical clearance, strict trial cost and ordinary mean square at least
one. This uses no quadratic variance conjecture or finite certificate. -/
theorem normalize_counterexample_quadratic_floor {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 1 ≤ p) (hp2 : p < 2) (z : Fin n → ℂ) (i : Fin n) (hbad : ¬ MarkedBound p z i) :
    ∃ (v : Fin n → ℂ) (b : ℝ) (c : ℂ), 0 ≤ b ∧ v i = (b:ℂ) ∧ (∑ j, v j) = 0 ∧
      (∑ j, dist (v j) c^p) < n ∧ 1 ≤ (∑ j, ‖v j‖^2)/(n:ℝ) ∧
      (∀ w, (rootPoly v).derivative.eval w = 0 → 1 < dist (v i) w) := by
  have hp0 := zero_lt_one.trans_le hp
  have hdata := normalize_strict_counterexample hn hp0 z i hbad
  rcases hdata with ⟨y,a,c,ha,hi,hz,hcost,hf⟩
  let U := (∑ j, ‖y j‖^2)/(n:ℝ)
  by_cases hU : 1 ≤ U
  · exact ⟨y,a,c,ha,hi,hz,hcost,hU,hf⟩
  by_cases heq : ∀ k, ‖y k‖ = ‖y i‖
  · have hgood := markedBound_of_centered_cocircular hn y i 0 (R := ‖y i‖)
      (by simpa only [sub_zero] using hz) (by simpa only [dist_zero_right] using heq) hp
    exact (contradict_strict_configuration hp0 y i c hcost hf hgood).elim
  push Not at heq
  obtain ⟨k,hk⟩ := heq
  have hstrict := centered_cost_lt_quadratic y 0 hp0 hp2 (i := k) (j := i)
    (by simpa only [sub_zero] using hk)
  simp only [sub_zero] at hstrict
  have hpos : 0 < U := by
    have h0 : 0 ≤ U := by dsimp [U]; positivity
    refine lt_of_le_of_ne h0 ?_
    intro he
    change _ < U^(p/2) at hstrict
    rw [← he,Real.zero_rpow (by linarith : p/2 ≠ 0)] at hstrict
    exact (not_lt_of_ge (by positivity)) hstrict
  exact dilate_to_unit_mean_square hn y i ha hi hz hf U rfl hpos (lt_of_not_ge hU) hstrict

end Borcea
