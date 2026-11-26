import Borcea.CriticalMoments
import Borcea.CenteredMoment
import Borcea.SharpMoment
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Borcea

private lemma corrected_power_convex {R : ℝ} (hR : 0 < R) :
    ConvexOn ℝ (Metric.closedBall (0:ℂ) R)
      (fun z => ‖z‖^(8/5:ℝ) - (12/25 * R^(-(2/5):ℝ))*‖z‖^2) := by
  let K := 12/25 * R^(-(2/5):ℝ)
  let g := fun r : ℝ => r^(8/5:ℝ) - K*r^2
  let g' := fun r : ℝ => (8/5) * r^(3/5:ℝ) - (2*K)*r
  let g'' := fun r : ℝ => (24/25)*(r^(-(2/5):ℝ) - R^(-(2/5):ℝ))
  let D := Set.Icc 0 R
  have hcont : ContinuousOn g D := by
    exact ((Real.continuous_rpow_const (by norm_num : 0 ≤ (8/5:ℝ))).sub
      (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have interior_pos (r : ℝ) (hr : r ∈ interior D) : 0 < r ∧ r < R := by
    simpa [D, interior_Icc] using hr
  have first (r : ℝ) (hr : r ∈ interior D) : HasDerivWithinAt g (g' r) (interior D) r := by
    have h1 := Real.hasDerivAt_rpow_const (x := r) (p := 8/5) (Or.inr (by norm_num))
    have h2 := ((hasDerivAt_pow 2 r).const_mul K)
    convert (h1.sub h2).hasDerivWithinAt using 1 <;> first | rfl | (norm_num [g, g']; ring)
  have second (r : ℝ) (hr : r ∈ interior D) : HasDerivWithinAt g' (g'' r) (interior D) r := by
    have h1 := (Real.hasDerivAt_rpow_const (x := r) (p := 3/5)
      (Or.inl (interior_pos r hr).1.ne')).const_mul (8/5)
    have h2 := (hasDerivAt_id r).const_mul (2*K)
    convert (h1.sub h2).hasDerivWithinAt using 1 <;> first | rfl | (norm_num [g', g'', K]; ring)
  have cmp (r : ℝ) (hr : r ∈ interior D) : R^(-(2/5):ℝ) ≤ r^(-(2/5):ℝ) :=
    Real.rpow_le_rpow_of_nonpos (interior_pos r hr).1 (interior_pos r hr).2.le (by norm_num)
  have convex := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0:ℝ) R)
    hcont first second (fun r hr => mul_nonneg (by norm_num) (sub_nonneg.mpr (cmp r hr)))
  have mono : MonotoneOn g D := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) R) hcont first
    intro r hr
    have pos := (interior_pos r hr).1
    have eqp : r^(3/5:ℝ) = r^(-(2/5):ℝ)*r := by
      rw [← Real.rpow_add_one pos.ne']; norm_num
    have hc := mul_le_mul_of_nonneg_right (cmp r hr) pos.le
    dsimp [g', K]
    rw [eqp]
    nlinarith [Real.rpow_nonneg hR.le (-(2/5):ℝ)]
  have cb := convex_closedBall (0:ℂ) R
  refine ⟨cb, ?_⟩
  intro x hx y hy a b ha hb hab
  have mem {z : ℂ} (h : z ∈ Metric.closedBall 0 R) : ‖z‖ ∈ D :=
    ⟨norm_nonneg _, by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩
  have hc := cb hx hy ha hb hab
  have hnorm := (convexOn_norm cb).2 hx hy ha hb hab
  exact (mono (mem hc) (convex.1 (mem hx) (mem hy) ha hb hab) hnorm).trans
    (convex.2 (mem hx) (mem hy) ha hb hab)

theorem rootPoly_roots_eq {n : ℕ} (z : Fin n → ℂ) :
    (rootPoly z).roots = ((List.ofFn z : List ℂ) : Multiset ℂ) := by
  let s : Multiset ℂ := (List.ofFn z : List ℂ)
  have hp : rootPoly z = (s.map (fun w => Polynomial.X - Polynomial.C w)).prod := by
    simp [s, rootPoly, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [hp, Polynomial.roots_multiset_prod_X_sub_C]

/-- The corrected critical 8/5-moment with an explicit Schoenberg deficit.
The radius R may be any positive common bound on the centroid-centered roots. -/
theorem critical_moment_budget_33_20 {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hcost : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n)
    {R : ℝ} (hR : 0 < R) (hbound : ∀ i, ‖z i‖ ≤ R) :
    let U := (∑ i, ‖z i‖^2) / (n : ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(8/5:ℝ))).sum) / (n-1:ℝ)
      ≤ 1029/1000 - (12/25 * R^(-(2/5):ℝ))*U / (n-1:ℝ) := by
  have hnR : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h := critical_convex_average hn z (corrected_power_convex hR)
    (fun i => by simpa using hbound i) (by simpa using hR.le) (by norm_num)
  have roots := rootPoly_roots_eq z
  have gap := critical_quadratic_gap hn z (by simp [roots, List.sum_ofFn, hz])
  simp [roots, List.map_ofFn, List.sum_ofFn, Function.comp_def] at gap
  have ordinary := MomentCertificate.centeredMoment_budget z c hz hcost
  have ho := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).2 ordinary
  let K : ℝ := 12/25 * R^(-(2/5):ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have split (s : Multiset ℂ) :
      (s.map (fun w => ‖w‖^(8/5:ℝ) - K*‖w‖^2)).sum =
      (s.map (fun w => ‖w‖^(8/5:ℝ))).sum - K*(s.map (fun w => ‖w‖^2)).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  rw [split, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, sub_div] at h
  dsimp only
  change _ ≤ _ - K*_/_
  simp only [mul_div_assoc] at h ⊢
  change _ ≤ _ - K * ((∑ i, ‖z i‖^2) / (n:ℝ)) at h
  have hgap := mul_le_mul_of_nonneg_left gap hK
  rw [mul_sub] at hgap
  linarith only [hgap, h, ho]

/-- The critical moment cap used by the 33/20 finite checkers. The ordinary
mean square is retained explicitly, so no quadratic variance theorem is
required to substitute a common outer radius. -/
theorem critical_budget_33_20 {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i = 0) (hc : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n) :
    let U := (∑ i, ‖z i‖^2) / (n : ℝ)
    (((rootPoly z).derivative.roots.map (fun w => ‖w‖^(8/5:ℝ))).sum) / (n-1:ℝ)
      ≤ 1029/1000 - (12/25 * (n:ℝ)^(-(26/95):ℝ))*U / (n-1:ℝ) := by
  have ht := MomentCertificate.sharpCenteredMoment_budget z c hz hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrad (i : Fin n) : ‖z i‖ ≤ (n:ℝ)^(13/19:ℝ) := by
    rw [show (13/19:ℝ)=(19/13:ℝ)⁻¹ by norm_num]
    apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hn'.le (by norm_num)).2
    exact (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (z j)) (19/13:ℝ))
      (Finset.mem_univ i)).trans ht
  have h := critical_moment_budget_33_20 hn z c hz hc
    (Real.rpow_pos_of_pos hn' (13/19:ℝ)) hrad
  rw [← Real.rpow_mul hn'.le] at h
  norm_num at h ⊢
  exact h

end Borcea
