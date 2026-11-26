import Borcea.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Multiset.Fintype

/-! The product test for a marked zero, used in the large-degree scalar branch.
The scalar specialization uses the rational cutoff in `modules/radial149/scalar.py`.
-/

namespace Borcea

open Polynomial

/-- Product formula for the distances from any point to the critical points,
counted with multiplicity. -/
theorem norm_derivative_eq_critical_product {n : ℕ} (z : Fin n → ℂ) (a : ℂ) :
    ‖(rootPoly z).derivative.eval a‖ =
      (n : ℝ) * ((rootPoly z).derivative.roots.map (dist a)).prod := by
  classical
  let P := rootPoly z
  have hdeg : P.natDegree = n := by simp [P, rootPoly]
  have hmonic : P.Monic := Polynomial.monic_prod_X_sub_C z _
  have hlead : P.derivative.leadingCoeff = (n : ℂ) := by
    simp [Polynomial.leadingCoeff_derivative, hmonic.leadingCoeff, hdeg]
  have heval := congrArg (fun c : ℂ => ‖c‖)
    ((IsAlgClosed.splits P.derivative).eval_eq_prod_roots a)
  simp only [hlead, norm_mul, Complex.norm_natCast] at heval
  have hprod : ‖(P.derivative.roots.map (a - ·)).prod‖ =
      (P.derivative.roots.map (dist a)).prod := by
    simpa [dist_eq_norm, Function.comp_def] using
      map_multiset_prod (normHom (α := ℂ)) (P.derivative.roots.map (a - ·))
  exact heval.trans (congrArg ((n : ℝ) * ·) hprod)

private lemma pow_card_lt_prod_dist {s : Multiset ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hs : s ≠ 0) (h : ∀ w ∈ s, r < dist a w) :
    r ^ s.card < (s.map (dist a)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons x s ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have ht : ∀ w ∈ s, r < dist a w := fun w hw => h w (Multiset.mem_cons_of_mem hw)
    by_cases he : s = 0
    · subst s
      simpa using hx
    · simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
      rw [mul_comm (r ^ _)]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx.le (ih he ht)
        (pow_nonneg hr _) (lt_of_le_of_lt hr hx)

/-- The strict failure of the critical disk test forces the product at the marked
point to exceed the degree times the radius to the power `n-1`. -/
theorem critical_in_disk_of_derivative_bound {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (a : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hb : ‖(rootPoly z).derivative.eval a‖ ≤ (n : ℝ) * r ^ (n - 1)) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist a w ≤ r := by
  classical
  let P := rootPoly z
  have hdeg : P.natDegree = n := by simp [P, rootPoly]
  have hd : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by omega)
  have hs := IsAlgClosed.splits P.derivative
  have hc : P.derivative.roots.card = n - 1 := by
    rw [hs.natDegree_eq_card_roots.symm, Polynomial.natDegree_derivative, hdeg]
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_contra! h
  have hg : r ^ P.derivative.roots.card < (P.derivative.roots.map (dist a)).prod :=
    pow_card_lt_prod_dist hr (by intro he; rw [he, Multiset.card_zero] at hc; omega)
      (fun w hw => h w ((Polynomial.mem_roots hd).mp hw))
  have heval := norm_derivative_eq_critical_product z a
  rw [hc] at hg
  exact (not_lt_of_ge hb) ((mul_lt_mul_of_pos_left hg hnpos).trans_eq heval.symm)

/-- The product of distances to the unmarked ordinary zeros suffices for the
marked critical disk test, including repeated ordinary or critical zeros. -/
theorem critical_in_disk_of_product {n : ℕ} (hn : 2 ≤ n)
    (z : Fin n → ℂ) (i : Fin n) {r : ℝ} (hr : 0 ≤ r)
    (hb : (∏ j ∈ Finset.univ.erase i, dist (z i) (z j)) ≤ (n : ℝ) * r ^ (n - 1)) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ r := by
  apply critical_in_disk_of_derivative_bound hn z (z i) hr
  simpa [derivative_eval_mark, norm_prod, dist_eq_norm] using hb

theorem prod_le_mean_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : 0 < s.card) (hf : ∀ j ∈ s, 0 ≤ f j) :
    (∏ j ∈ s, f j) ≤ ((∑ j ∈ s, f j) / s.card) ^ s.card := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast hs
  have hg := Real.geom_mean_le_arith_mean s (fun _ => 1) f (by simp)
    (by simpa using Finset.card_pos.mp hs) hf
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_one, one_mul] at hg
  have hprod := Finset.prod_nonneg hf
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hg s.card
  rwa [← Real.rpow_natCast ((∏ j ∈ s, f j) ^ (s.card : ℝ)⁻¹),
    ← Real.rpow_mul hprod, inv_mul_cancel₀ hc.ne', Real.rpow_one] at hh

/-- AM–GM for inverse squared critical distances. In the manuscript notation,
this is `D⁻² ≤ s^(n-1)`. -/
theorem reciprocal_second_moment_lower {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (a : ℂ) :
    ((‖(rootPoly z).derivative.eval a‖ / (n : ℝ)) ^ 2)⁻¹ ≤
      (((rootPoly z).derivative.roots.map (fun w => ((dist a w) ^ 2)⁻¹)).sum
        / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
  classical
  let crit := (rootPoly z).derivative.roots
  let vals := crit.map (fun w => ((dist a w) ^ 2)⁻¹)
  have hc : crit.card = n - 1 := by
    rw [show crit = _ from rfl, ← (IsAlgClosed.splits (rootPoly z).derivative).natDegree_eq_card_roots,
      Polynomial.natDegree_derivative]
    simp [rootPoly]
  have hv : vals.card = n - 1 := by simp [vals, hc]
  have ha : 0 < vals.toEnumFinset.card := by rw [Multiset.card_toEnumFinset, hv]; omega
  have h := prod_le_mean_pow vals.toEnumFinset Prod.fst ha (by
    intro x hx
    obtain ⟨w, _, he⟩ := Multiset.mem_map.mp (vals.mem_of_mem_toEnumFinset hx)
    rw [← he]
    positivity)
  rw [← vals.prod_eq_prod_toEnumFinset, ← vals.sum_eq_sum_toEnumFinset,
    Multiset.card_toEnumFinset, hv] at h
  have hprod : (‖(rootPoly z).derivative.eval a‖ / (n : ℝ)) =
      (crit.map (dist a)).prod := by
    rw [norm_derivative_eq_critical_product, mul_div_cancel_left₀ _ (by
      exact_mod_cast (show n ≠ 0 by omega))]
  rw [hprod]
  simpa [vals, Multiset.prod_map_inv, Multiset.prod_map_pow] using h

/-- The base lower bound for the reciprocal second moment in normalized
coordinates. AM–GM on the ordinary distances suffices at any trial center. -/
theorem reciprocal_second_moment_floor {n : ℕ} (hn : 3 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (hsum : (∑ j, dist (z j) c) = n)
    (hregular : (rootPoly z).derivative.eval (z i) ≠ 0) :
    1 / (1+dist (z i) c)^2 ≤
      ((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum
        / ((n-1 : ℕ) : ℝ) := by
  classical
  let S := Finset.univ.erase i
  let m : ℝ := S.card
  let a := dist (z i) c
  let D := ‖(rootPoly z).derivative.eval (z i)‖ / n
  let T := ((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum
  have hnc : S.card = n-1 := by simp [S]
  have hcast : ((n-1 : ℕ) : ℝ) = m := by rw [← hnc]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hm : m = (n : ℝ)-1 := by rw [← hcast, Nat.cast_sub (by omega), Nat.cast_one]
  have hmp : 0 < m := by linarith
  have ha : 0 ≤ a := dist_nonneg
  have hD : 0 < D := div_pos (norm_pos_iff.mpr hregular) hnpos
  have hs' := Finset.sum_erase_add Finset.univ (fun j => dist (z j) c) (Finset.mem_univ i)
  rw [hsum] at hs'
  change (∑ j ∈ S, dist (z j) c) + a = n at hs'
  have htri : (∑ j ∈ S, dist (z i) (z j)) ≤ ∑ j ∈ S, (a + dist (z j) c) :=
    Finset.sum_le_sum fun j _ => by simpa [a, dist_comm c (z j)] using dist_triangle (z i) c (z j)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htri
  change _ ≤ m*a + _ at htri
  have hav : (∑ j ∈ S, dist (z i) (z j)) / m ≤ (1+1/m)*(1+a) := by
    apply (div_le_iff₀ hmp).mpr
    rw [mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hmp.ne']
    nlinarith
  have hgain : (1+1/m)^S.card ≤ (n : ℝ) := by
    calc
      _ ≤ (Real.exp (1/m))^S.card := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (1/m)]) _
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        change Real.exp (m*(1/m)) = Real.exp 1
        rw [mul_comm,div_mul_cancel₀ _ hmp.ne']
      _ ≤ _ := Real.exp_one_lt_three.le.trans hn'
  have hprod : D ≤ (1+a)^(n-1) := by
    apply (div_le_iff₀ hnpos).mpr
    rw [derivative_eval_mark, norm_prod, mul_comm _ (n : ℝ)]
    change (∏ j ∈ S, ‖z i - z j‖) ≤ _
    simp_rw [← dist_eq_norm]
    calc
      _ ≤ ((∑ j ∈ S, dist (z i) (z j))/m)^S.card :=
        prod_le_mean_pow S _ (by omega) (fun _ _ => dist_nonneg)
      _ ≤ ((1+1/m)*(1+a))^S.card := pow_le_pow_left₀
        (div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hmp.le) hav _
      _ ≤ _ := by rw [mul_pow, ← hnc]; exact mul_le_mul_of_nonneg_right hgain (by positivity)
  have hsq := pow_le_pow_left₀ hD.le hprod 2
  have hg := reciprocal_second_moment_lower (by omega : 2 ≤ n) z (z i)
  change (D^2)⁻¹ ≤ (T / ((n-1 : ℕ) : ℝ))^(n-1) at hg
  have hi : (1 / (1+a)^2)^(n-1) ≤ (D^2)⁻¹ := by
    rw [one_div, inv_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
    exact inv_anti₀ (sq_pos_of_pos hD) hsq
  change 1/(1+a)^2 ≤ T / ((n-1 : ℕ) : ℝ)
  by_contra! h
  have hT : 0 ≤ T := Multiset.sum_nonneg (by
    intro t ht; obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp ht; positivity)
  exact (not_lt_of_ge (hi.trans hg)) (pow_lt_pow_left₀ h
    (div_nonneg hT (by positivity)) (by omega : n-1 ≠ 0))

/-- An elementary scalar disk around any trial center, obtained by AM–GM,
the triangle inequality and `1+x ≤ exp x`. -/
theorem critical_near_center_log {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (c : ℂ) (hnear : ((n : ℝ) - 2) * dist (z i) c ≤
      (Real.log n - 1) * ((∑ j, dist (z j) c) / n)) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧
      dist (z i) w ≤ (∑ j, dist (z j) c) / n := by
  classical
  let S := (Finset.univ : Finset (Fin n)).erase i
  let r : ℝ := (∑ j, dist (z j) c) / n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  apply critical_in_disk_of_product (by omega) z i hr
  have hc : S.card = n - 1 := by simp [S]
  have hcpos : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hcard : (S.card : ℝ) = (n : ℝ) - 1 := by
    rw [hc, Nat.cast_sub (by omega)]; norm_num
  have htot := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => dist (z j) c)
    (Finset.mem_univ i)
  have hmean : (∑ j, dist (z j) c) = (n : ℝ) * r := by
    dsimp [r]; field_simp
  have htriangle : (∑ j ∈ S, dist (z i) (z j)) ≤
      (∑ j ∈ S, (dist (z i) c + dist (z j) c)) := by
    exact Finset.sum_le_sum fun j _ => by simpa [dist_comm c (z j)] using dist_triangle (z i) c (z j)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htriangle
  change (∑ j ∈ S, dist (z j) c) + dist (z i) c = _ at htot
  rw [hmean] at htot
  change ((n : ℝ) - 2) * dist (z i) c ≤ (Real.log n - 1) * r at hnear
  have hsum : (∑ j ∈ S, dist (z i) (z j)) / S.card ≤ (1 + Real.log n / S.card) * r := by
    apply (div_le_iff₀ hcpos).mpr
    have he : (1 + Real.log n / S.card) * r * S.card =
        ((S.card : ℝ) + Real.log n) * r := by
      rw [mul_right_comm, add_mul, one_mul, div_mul_cancel₀ _ hcpos.ne']
    rw [he, hcard]
    rw [hcard] at htriangle
    nlinarith
  have hscalar : (1 + Real.log n / S.card) ^ S.card ≤ (n : ℝ) := by
    calc
      _ ≤ (Real.exp (Real.log n / S.card)) ^ S.card :=
        pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hlog hcpos.le))
          (by rw [add_comm]; exact Real.add_one_le_exp _) _
      _ = n := by
        rw [← Real.exp_nat_mul, mul_comm, div_mul_cancel₀ _ hcpos.ne', Real.exp_log hnpos]
  calc
    (∏ j ∈ S, dist (z i) (z j)) ≤ ((∑ j ∈ S, dist (z i) (z j)) / S.card) ^ S.card :=
      prod_le_mean_pow S _ (by omega) (fun _ _ => dist_nonneg)
    _ ≤ ((1 + Real.log n / S.card) * r) ^ S.card :=
      pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hcpos.le) hsum _
    _ ≤ (n : ℝ) * r ^ (n - 1) := by
      rw [mul_pow, ← hc]
      exact mul_le_mul_of_nonneg_right hscalar (pow_nonneg hr _)

/-- Explicit rational radius for degrees at least 149. -/
theorem critical_near_center {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (c : ℂ) (hnear : ((n : ℝ) - 2) * dist (z i) c ≤ 4 * ((∑ j, dist (z j) c) / n)) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧
      dist (z i) w ≤ (∑ j, dist (z j) c) / n := by
  have hn' : (149 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp 5 ≤ 149 := by
    have h := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_d9.le 5
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  have hl := (Real.le_log_iff_exp_le (show 0 < (n : ℝ) by linarith)).2 (he.trans hn')
  apply critical_near_center_log (by omega) z i c
  exact hnear.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- A mark satisfying the preceding radius estimate at a geometric median
satisfies the marked endpoint at every trial center. -/
theorem markedBound_of_near_median {n : ℕ} (hn : 149 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ)
    (hmedian : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : ((n : ℝ) - 2) * dist (z i) c ≤ 4 * ((∑ j, dist (z j) c) / n)) :
    MarkedBound 1 z i := by
  obtain ⟨w, hw, hdist⟩ := critical_near_center hn z i c hnear
  intro d
  refine ⟨w, hw, ?_⟩
  simp only [Real.rpow_one]
  exact hdist.trans (div_le_div_of_nonneg_right (hmedian d) (Nat.cast_nonneg n))

/-- Exact arithmetic at the right end of the degree-149 scalar interval.
The squared median-product envelope is strictly below the square of 149. -/
theorem degree149_scalar_envelope {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 237 / 1000) :
    ((149 ^ 2 + (148 ^ 2 - 1) * a ^ 2) / 148 ^ 2) ^ 148 < (149 : ℝ) ^ 2 := by
  have hsq := pow_le_pow_left₀ ha hb 2
  calc
    _ ≤ ((149 ^ 2 + (148 ^ 2 - 1) * (237 / 1000 : ℝ) ^ 2) / 148 ^ 2) ^ 148 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [hsq]) _
    _ < _ := by norm_num

end Borcea
