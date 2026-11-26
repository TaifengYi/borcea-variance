import Borcea.Analytic
import Borcea.Monotonicity
import Borcea.Rouche

/-! The isolated-mark lemma in `modules/baseline_aca7e05183/foursites.tex`.
The argument below works at any trial center. It uses the weak disk comparison
for two polynomials, after clearing the unmarked linear factors. -/

namespace Borcea

open Polynomial

theorem derivative_unmarked (s : Finset (Fin n)) (z : Fin n → ℂ) (w : ℂ)
    (h : ∀ j ∈ s, w-z j ≠ 0) :
    (∏ j ∈ s, (X-C (z j))).derivative.eval w =
      (∏ j ∈ s, (w-z j)) * ∑ j ∈ s, (w-z j)⁻¹ := by
  rw [derivative_prod_finset]
  simp only [derivative_X_sub_C, mul_one, eval_finsetSum, eval_prod, eval_sub, eval_X, eval_C]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.prod_erase_mul _ _ hj, mul_inv_cancel_right₀ (h j hj)]

/-- For any center with mean distance r, a mark more than 2r from every
other occurrence has a critical point within r. -/
theorem critical_in_disk_of_isolated {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (b : ℂ) {r : ℝ} (hr : 0 < r) (hcost : ∑ j, dist (z j) b = n*r)
    (hisol : ∀ j, j ≠ i → 2*r < dist (z i) (z j)) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w = 0 ∧ dist (z i) w ≤ r := by
  classical
  let a := z i
  let s := (Finset.univ : Finset (Fin n)).erase i
  let Q : Polynomial ℂ := ∏ j ∈ s, (X-C (z j))
  have hs : s.card = n-1 := by simp [s]
  have hreal : (s.card:ℝ) = n-1 := by rw [hs, Nat.cast_sub (by omega : 1 ≤ n)]; simp
  have hcomplex : (s.card:ℂ) = n-1 := by exact_mod_cast hreal
  have hsum : dist a b + ∑ j ∈ s, dist (z j) b = n*r := by
    exact (Finset.add_sum_erase Finset.univ (fun j => dist (z j) b) (Finset.mem_univ i)).trans hcost
  have hb : r < dist a b := by
    by_contra! he
    have hlt : ∑ _j ∈ s, (2*r-dist a b) < ∑ j ∈ s, dist (z j) b := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
      intro j hj
      have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
      have ht := dist_triangle a b (z j)
      rw [dist_comm b (z j)] at ht
      linarith [hisol j hj']
    simp only [Finset.sum_const, nsmul_eq_mul, hreal] at hlt
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr he)]
  have hp : rootPoly z = (X-C a)*Q := by
    exact (Finset.mul_prod_erase Finset.univ (fun j => X-C (z j)) (Finset.mem_univ i)).symm
  let f : Polynomial ℂ := (X-C b)*(rootPoly z).derivative
  let g : Polynomial ℂ := C (n:ℂ)*(X-C a)*Q
  have hcircle (w : ℂ) (hw : w ∈ Metric.sphere a r) : ‖f.eval w - g.eval w‖ ≤ ‖g.eval w‖ := by
    have hwr : ‖w-a‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    have hfar (j : Fin n) (hj : j ∈ s) : r < ‖w-z j‖ := by
      have ht := dist_triangle a w (z j)
      rw [dist_comm a w, dist_eq_norm w a, hwr, dist_eq_norm w (z j)] at ht
      have his := hisol j (Finset.mem_erase.mp hj).1
      change 2*r < dist a (z j) at his
      linarith
    have hden (j : Fin n) (hj : j ∈ s) : w-z j ≠ 0 := norm_ne_zero_iff.mp (hr.trans (hfar j hj)).ne'
    have hd : (rootPoly z).derivative.eval w =
        (1+(w-a)*∑ j ∈ s, (w-z j)⁻¹)*Q.eval w := by
      rw [hp, derivative_mul]
      simp only [derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      have hh := derivative_unmarked s z w hden
      change Q.derivative.eval w = _ at hh
      have hv : Q.eval w = ∏ j ∈ s, (w-z j) := by simp [Q, eval_prod]
      rw [← hv] at hh
      rw [hh]; ring
    have hsplit : (w-b)*(∑ j ∈ s, (w-z j)⁻¹) =
        (s.card:ℂ) + ∑ j ∈ s, (z j-b)/(w-z j) := by
      calc
        _ = ∑ j ∈ s, (1 + (z j-b)/(w-z j)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          field_simp [hden j hj]; ring
        _ = _ := by simp [Finset.sum_add_distrib]
    have hdiff : f.eval w-g.eval w =
        ((a-b) + ∑ j ∈ s, (w-a)*((z j-b)/(w-z j))) * Q.eval w := by
      simp only [f, g, eval_mul, eval_C, eval_sub, eval_X, hd]
      rw [← Finset.mul_sum]
      linear_combination (w-a)*Q.eval w*hsplit + (w-a)*Q.eval w*hcomplex
    have hterm (j : Fin n) (hj : j ∈ s) :
        ‖(w-a)*((z j-b)/(w-z j))‖ ≤ dist (z j) b := by
      rw [norm_mul, norm_div, hwr, dist_eq_norm, ← mul_div_assoc,
        div_le_iff₀ (hr.trans (hfar j hj))]
      nlinarith [mul_nonneg (norm_nonneg (z j-b)) (sub_nonneg.mpr (hfar j hj).le)]
    have hbd : ‖(a-b) + ∑ j ∈ s, (w-a)*((z j-b)/(w-z j))‖ ≤ n*r := by
      apply (norm_add_le _ _).trans
      rw [← hsum, dist_eq_norm a b]
      exact add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
    rw [hdiff, norm_mul]
    simpa [g, norm_mul, hwr] using mul_le_mul_of_nonneg_right hbd (norm_nonneg (Q.eval w))
  obtain ⟨w,hw,hwf⟩ := disk_zero_inclusion hr
    (f.differentiable.differentiableOn) (g.differentiable.differentiableOn) hcircle
    (Metric.mem_closedBall_self hr.le) (show g.eval a=0 by simp [g])
  have hw' : dist a w ≤ r := by simpa [Metric.mem_closedBall, dist_comm] using hw
  have hwb : w ≠ b := fun he => hb.not_ge (he ▸ hw')
  exact ⟨w, (mul_eq_zero.mp (by simpa [f] using hwf)).resolve_left (sub_ne_zero.mpr hwb), hw'⟩

/-- The first-variance bound (and every higher exponent) at an isolated mark
whose separation is measured about a geometric median. -/
theorem markedBound_of_isolated {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (b : ℂ) (hm : ∀ d : ℂ, (∑ j, dist (z j) b) ≤ ∑ j, dist (z j) d)
    {r : ℝ} (hr : 0 < r) (hcost : ∑ j, dist (z j) b = n*r)
    (hisol : ∀ j, j ≠ i → 2*r < dist (z i) (z j)) {p : ℝ} (hp : 1 ≤ p) :
    MarkedBound p z i := by
  apply MarkedBound.mono (p := 1) _ zero_lt_one hp
  obtain ⟨w,hw,hd⟩ := critical_in_disk_of_isolated hn z i b hr hcost hisol
  intro d
  refine ⟨w,hw,?_⟩
  simp only [Real.rpow_one]
  apply hd.trans
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))).mpr
  rw [mul_comm, ← hcost]
  exact hm d

/-- A disk in the exterior range for every degree. If the marked radius is
greater than (n+2)/2 times the first variance, the remaining radius budget
forces every other zero more than two variance units away. -/
theorem markedBound_exterior_half_degree {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) (b : ℂ) (hm : ∀ d : ℂ, (∑ j, dist (z j) b) ≤ ∑ j, dist (z j) d)
    {r : ℝ} (hcost : ∑ j, dist (z j) b = n*r)
    (ha : (n+2:ℝ)*r < 2*dist (z i) b) {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  classical
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnon : 0 ≤ (n:ℝ)*r := hcost ▸ Finset.sum_nonneg (fun _ _ => dist_nonneg)
  have hr := nonneg_of_mul_nonneg_right hnon hn'
  have hi : dist (z i) b ≤ (n:ℝ)*r := by
    rw [← hcost]
    exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)
  have hr' : 0 < r := by
    rcases hr.eq_or_lt with e|h
    · rw [← e, mul_zero] at hi ha
      linarith
    · exact h
  apply markedBound_of_isolated hn z i b hm hr' hcost _ hp
  intro j hji
  let s := (Finset.univ : Finset (Fin n)).erase i
  have hsum : dist (z i) b + ∑ k ∈ s, dist (z k) b = (n:ℝ)*r := by
    exact (Finset.add_sum_erase Finset.univ (fun j => dist (z j) b) (Finset.mem_univ i)).trans hcost
  have hj : dist (z j) b ≤ ∑ k ∈ s, dist (z k) b :=
    Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
  nlinarith [dist_triangle (z i) (z j) b]

/-- The ordinary companion used in the exterior pruning tests for the
fixed-exponent register. A strict p-budget at a trial center and weak
critical separation force a second ordinary occurrence at distance < 2. -/
theorem normalized_companion {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (c : ℂ) {p : ℝ} (hp : 1 ≤ p) (hc : (∑ j, dist (z j) c ^ p) < (n:ℝ))
    (hcrit : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ∃ j, j ≠ i ∧ dist (z i) (z j) < 2 := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := (∑ j, dist (z j) c) / n
  have hr : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hn'.le
  have he : (∑ j, dist (z j) c) = n*r := by dsimp [r]; field_simp
  have jensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n => (n:ℝ)⁻¹) (fun j => dist (z j) c)
    (by intros; positivity) (by simp [nsmul_eq_mul, hn'.ne']) (by intros; exact dist_nonneg) hp
  simp only [← Finset.mul_sum] at jensen
  have hrpow : r^p < 1 := by
    apply lt_of_le_of_lt (by simpa [r, div_eq_inv_mul] using jensen)
    simpa only [← div_eq_inv_mul] using (div_lt_one hn').mpr hc
  have hlt : r < 1 := by
    by_contra! h
    have hle := Real.rpow_le_rpow zero_le_one h (zero_le_one.trans hp)
    rw [Real.one_rpow] at hle
    exact hrpow.not_ge hle
  by_contra! hnone
  have hrpos : 0 < r := by
    by_contra! hz
    have zero : r = 0 := le_antisymm hz hr
    have all (j : Fin n) : z j = c := by
      apply dist_eq_zero.mp
      have hle : dist (z j) c ≤ ∑ k, dist (z k) c :=
        Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ j)
      rw [he, zero, mul_zero] at hle
      exact le_antisymm hle dist_nonneg
    have hs : ((Finset.univ : Finset (Fin n)).erase i).Nonempty := by
      apply Finset.card_pos.mp
      simp; omega
    obtain ⟨j,hj⟩ := hs
    have h := hnone j (Finset.mem_erase.mp hj).1
    norm_num [all] at h
  obtain ⟨w,hw,hwr⟩ := critical_in_disk_of_isolated hn z i c hrpos he
    (fun j hj => (by linarith : 2*r < 2).trans_le (hnone j hj))
  exact (hcrit w hw).not_gt (hwr.trans_lt hlt)

end Borcea
