import Borcea.LargeRadialClosureMoments

namespace Borcea

private theorem exp_line_integral {s b d : ℝ} (hd : 0<d) :
    (∫ u : ℝ in s..b, Real.exp (-d*(u-s))) ≤ 1/d := by
  let F (u : ℝ) := -Real.exp (-d*(u-s))/d
  have hD (u : ℝ) : HasDerivAt F (Real.exp (-d*(u-s))) u := by
    have h := ((((hasDerivAt_id u).sub_const s).const_mul (-d)).exp.neg).div_const d
    convert h using 1 <;> first | rfl | (dsimp [F]; field_simp <;> ring)
  have hc : Continuous (fun u : ℝ => Real.exp (-d*(u-s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hD u) (hc.intervalIntegrable _ _)]
  simp only [F,sub_self,mul_zero,Real.exp_zero,neg_div,sub_neg_eq_add]
  linarith [div_pos (Real.exp_pos (-d*(b-s))) hd]

private theorem exponential_tail_comparison (f : ℝ → ℂ) {s b A d : ℝ} (hs : s ≤ b)
    (hA : 0≤A) (hd : 0<d) (hf : ∀ u ∈ Set.Ioc s b, ‖f u‖ ≤ A*Real.exp (-d*(u-s))) :
    ‖∫ u : ℝ in s..b, f u‖ ≤ A/d := by
  have hc : Continuous (fun u : ℝ => A*Real.exp (-d*(u-s))) := by fun_prop
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume) hs
    (Filter.Eventually.of_forall hf) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left (exp_line_integral hd) hA).trans_eq (by ring))

private theorem tangent {u : ℝ} (hu : 9/50 ≤ u) :
    3/250+(13/100)*(u-9/50) ≤ (6/7)*(u-Real.log (1+u)) := by
  have h := Real.sum_le_exp_of_nonneg (x:=83/500) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hl : Real.log (59/50) ≤ 83/500 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have ht := Real.log_le_sub_one_of_pos (show 0 < (1+u)/(59/50) by positivity [show 0<u by linarith])
  rw [Real.log_div (by linarith : 1+u ≠ 0) (by norm_num)] at ht
  linarith

/-- Total mass of the physical radial product after u=0.18, for the full
low-drift primitive at the manuscript's cutoff K=350. -/
theorem exterior_full_radial_tail {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (hK : 350 ≤ ((n:ℝ)-1)/a) (ht : ∑ j, ‖z j‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots
    (((n:ℝ)-1)/a)*‖∫ u : ℝ in (9/50)..a,
      (s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 3/25 := by
  let K := ((n:ℝ)-1)/a
  let s := (rootPoly z).derivative.roots
  let B (u : ℝ) := (s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod
  have hK0 : 0<K := by change 350 ≤ K at hK; linarith
  have h1001 : 1001 ≤ n := by
    have h := (le_div_iff₀ (by linarith : 0<a)).mp hK
    exact_mod_cast (show (1001:ℝ) ≤ n by linarith)
  have hcont (t : Multiset ℂ) : Continuous (fun u : ℝ => (t.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod) := by
    induction t using Multiset.induction_on with
    | empty => simp [continuous_const]
    | cons w t ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons]
      exact Continuous.mul (by fun_prop) ih
  have hB : Continuous B := hcont s
  have hmid := exponential_tail_comparison B (s:=9/50) (b:=3/2) (A:=Real.exp (-(3/250)*K))
    (d:=(13/100)*K) (by norm_num) (Real.exp_pos _).le (by positivity) (fun u hu => by
      have hp := (exterior_local_radial hn z ha (by linarith [hu.1]) hu.2 ht hsep).1
      change ‖B u‖ ≤ Real.exp (-K*(6/7)*(u-Real.log (1+u))) at hp
      rw [← Real.exp_add]
      apply hp.trans (Real.exp_le_exp.mpr _)
      nlinarith only [mul_le_mul_of_nonneg_left (tangent hu.1.le) hK0.le])
  have htail := exponential_tail_comparison B (s:=3/2) (b:=a)
    (A:=Real.exp (-(13/500)*K*(3/2))) (d:=(13/500)*K) (by linarith) (Real.exp_pos _).le
    (by positivity) (fun u hu => by
      have hp := (exterior_bulk_radial_six h1001 z ha hu.1.le hu.2 ht hsep).1
      change ‖B u‖ ≤ _ at hp
      rw [← Real.exp_add]; apply hp.trans_eq
      congr 1; dsimp [K]; ring)
  change K*‖∫ u : ℝ in (9/50)..a, B u‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=3/2) (hB.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hmid htail)) hK0.le).trans
  have h1 : K ≥ 350 := hK
  have e1 : 65 ≤ Real.exp ((3/250)*K) := by
    have hp := Real.sum_le_exp_of_nonneg (x:=21/5) (by norm_num) 11
    norm_num [Finset.sum_range_succ,Nat.factorial] at hp
    exact (by linarith : (65:ℝ) ≤ Real.exp (21/5)).trans (Real.exp_le_exp.mpr (by linarith))
  have e2 : 40000 ≤ Real.exp ((13/500)*K*(3/2)) := by
    have hp := Real.sum_le_exp_of_nonneg (x:=(12:ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ,Nat.factorial] at hp
    exact (by linarith : (40000:ℝ) ≤ Real.exp 12).trans (Real.exp_le_exp.mpr (by linarith))
  rw [show -(3/250)*K = -((3/250)*K) by ring,show -(13/500)*K*(3/2) = -((13/500)*K*(3/2)) by ring,
    Real.exp_neg,Real.exp_neg]
  have he : K*( (Real.exp (3/250*K))⁻¹/(13/100*K) + (Real.exp (13/500*K*(3/2)))⁻¹/(13/500*K)) =
      (100/13)*(Real.exp (3/250*K))⁻¹ + (500/13)*(Real.exp (13/500*K*(3/2)))⁻¹ := by field_simp
  rw [he]
  linarith only [inv_anti₀ (by norm_num : (0:ℝ)<65) e1,inv_anti₀ (by norm_num : (0:ℝ)<40000) e2]

end Borcea