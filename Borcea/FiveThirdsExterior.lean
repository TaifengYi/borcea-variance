import Borcea.CostComparison
import Borcea.FiniteOuterPrimitive

namespace Borcea.FiniteExclusions

/-- A single physical proof of the five-thirds exterior exclusion covers
the original upper register and its extension up to degree 179. -/
theorem fiveThirds_mark_lt_five {n : ℕ} (hn : 100 ≤ n) (hN : n ≤ 243)
    (z : Fin n → ℂ) (i : Fin n) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ)
    (hz : ∑ j, z j = 0) (hcost : (∑ j, dist (z j) c^(5/3:ℝ)) < n)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) : a < 5 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply outer_mark_lt_five_of_cap (by omega) z i a hi c hz _ _ hf
  · exact trial_cost_mono_unit (by omega) (by norm_num) (by norm_num)
      (fun j => dist (z j) c) (fun _ => dist_nonneg) hcost
  · exact fiveThirds_variance_le_three (by omega) hN z c hz hcost.le

/-- The same exterior exclusion in the selected seventeen-tenths register. -/
theorem seventeenTenths_mark_lt_five {n : ℕ} (hn : 100 ≤ n) (hN : n ≤ 243)
    (z : Fin n → ℂ) (i : Fin n) (a : ℝ) (hi : z i = (a:ℂ)) (c : ℂ)
    (hz : ∑ j, z j = 0) (hcost : (∑ j, dist (z j) c^(17/10:ℝ)) < n)
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) : a < 5 :=
  fiveThirds_mark_lt_five hn hN z i a hi c hz
    (trial_cost_mono_unit (by omega) (by norm_num) (by norm_num)
      (fun j => dist (z j) c) (fun _ => dist_nonneg) hcost) hf

end Borcea.FiniteExclusions
