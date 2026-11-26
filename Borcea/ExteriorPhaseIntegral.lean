import Borcea.ExteriorPhase
import Borcea.ExteriorGaussianIntegral
import Borcea.ExteriorMiddle

namespace Borcea

private lemma continuous_radial_product (s : Multiset ℂ) (a : ℝ) :
    Continuous (fun u : ℝ => (s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp [continuous_const]
  | cons w s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact Continuous.mul (by fun_prop) ih

/-- The entire direct-remainder integral with the physical critical
second moment, for normalized real drift at least 1/40. -/
theorem exterior_phase_integral {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (hK : 350 ≤ ((n:ℝ)-1)/a)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (hDrift : (((n:ℝ)-1)/a)/40 ≤ ((rootPoly z).derivative.roots.map
      (fun v => (((a:ℂ)-v)⁻¹).re)).sum) (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots
    let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
    W*‖∫ u : ℝ in 0..a, (u:ℂ)*((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 9831/10000 := by
  let s := (rootPoly z).derivative.roots
  let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
  let J (u : ℝ) := (u:ℂ)*((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod
  let t := Real.sqrt W
  let g (x : ℝ) := Real.exp (-(89/500)*x-(213/500)*x^2)
  have hW : 0≤W := Multiset.sum_nonneg (by intro x hx; obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hx; positivity)
  have ht : 0≤t := Real.sqrt_nonneg _
  have hWub : W ≤ (((n:ℝ)-1)/a)*(4/3) := by
    rw [mul_comm]; exact exterior_reciprocal_mass hn z ha hmean hsep
  have hj : Continuous J := Continuous.mul Complex.continuous_ofReal (continuous_radial_product (s.erase w) a)
  have hi : W*‖∫ u : ℝ in 0..(9/50), J u‖ ≤ 47/50 := by
    have hcont : Continuous (fun u : ℝ => u*g (t*u)) := by dsimp [g]; fun_prop
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f:=J) (g:=fun u : ℝ => u*g (t*u)) (by norm_num : (0:ℝ)≤9/50)
      (Filter.Eventually.of_forall (fun u hu => by
        dsimp only [J]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1.le]
        exact mul_le_mul_of_nonneg_left
          (exterior_initial_gaussian hn z ha hK hu.1.le hu.2 hmean hsep hDrift w hw) hu.1.le))
      (hcont.intervalIntegrable _ _)
    apply (mul_le_mul_of_nonneg_left h hW).trans
    have hres := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=9/50)
      (fun x : ℝ => x*g x) t
    simp only [smul_eq_mul,mul_zero] at hres
    have he : (∫ x : ℝ in 0..(9/50), (t*x)*g (t*x)) = t*(∫ x : ℝ in 0..(9/50), x*g (t*x)) := by
      rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro x _; dsimp; ring
    rw [he,← mul_assoc,← sq,Real.sq_sqrt hW] at hres
    rw [hres]
    exact exterior_gaussian_integral (mul_nonneg ht (by norm_num))
  have hmid := (mul_le_mul_of_nonneg_right hWub (norm_nonneg (∫ u : ℝ in (9/50)..(3/2),J u))).trans
    (exterior_middle_integral hn z ha hK hmean hsep w hw)
  have hb := (mul_le_mul_of_nonneg_right hWub (norm_nonneg (∫ u : ℝ in (3/2)..a,J u))).trans
    (exterior_bulk_integral hn z ha hK hmean hsep w hw)
  have he : (∫ u : ℝ in 0..a,J u) = (∫ u : ℝ in 0..(9/50),J u)+
      (∫ u : ℝ in (9/50)..(3/2),J u)+(∫ u : ℝ in (3/2)..a,J u) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hj.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hj.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  change W*‖∫ u : ℝ in 0..a,J u‖ ≤ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) hW).trans
  linarith only [hi,hmid,hb]

end Borcea
