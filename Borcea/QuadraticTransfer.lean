import Borcea.Monotonicity
import Borcea.CriticalBudget
import BorceaVariance.VarianceMinimum

/-! Transfer from Teng Zhang's polynomial statement of the quadratic theorem
to the marked tuple and its finite power means. -/

namespace Borcea

theorem quadratic_tuple_of_sigma2 {n : ℕ} (hn : 2 ≤ n)
    (H : ∀ P : Polynomial ℂ, P.natDegree = n → ∀ a : ℂ, P.eval a = 0 →
      ∃ w : ℂ, P.derivative.eval w = 0 ∧ ‖a-w‖ ≤ BorceaVariance.sigma2 P) :
    DegreeBound n 2 := by
  classical
  intro z i c
  let P := rootPoly z
  have hd : P.natDegree = n := by simp [P, rootPoly]
  have ha : P.eval (z i) = 0 := by
    apply Polynomial.isRoot_of_mem_roots
    rw [show P.roots = _ from rootPoly_roots_eq z]
    simp
  obtain ⟨w,hw,hdist⟩ := H P hd (z i) ha
  refine ⟨w,hw,?_⟩
  have hmin := BorceaVariance.centroid_minimizes_variance P (by omega) c
  rw [hd, show P.roots = _ from rootPoly_roots_eq z] at hmin
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn, Function.comp_def] at hmin
  simp only [Real.rpow_two, dist_eq_norm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hdist 2).trans
    ((BorceaVariance.sigma2_sq P).le.trans hmin)

/-- Normalizing the nearest critical distance to one forces the raw second
moment to be at least one in each degree with a quadratic theorem. -/
theorem quadratic_moment_lower_of_degreeBound {n : ℕ} (h : DegreeBound n 2)
    (z : Fin n → ℂ) (i : Fin n) (houtside : ∀ w, (rootPoly z).derivative.eval w=0 →
    1 ≤ dist (z i) w) : 1 ≤ (∑ j, ‖z j‖^2) / (n : ℝ) := by
  obtain ⟨w,hw,hd⟩ := h z i 0
  simp only [Real.rpow_two, dist_zero_right] at hd
  have hdist := houtside w hw
  exact (by nlinarith : 1 ≤ dist (z i) w ^ 2).trans hd

end Borcea
