import Borcea.ExteriorBulk

/-! The absolute numerical cost of the bulk interval in the radius-six
direct identity. -/

namespace Borcea

/-- Upper bound from the antiderivative of u exp(−cu). -/
theorem integral_linear_exp {h a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (∫ u : ℝ in h..a, u * Real.exp (-c*u)) ≤ (h/c+1/c^2)*Real.exp (-c*h) := by
  let F (u : ℝ) := -(u/c+1/c^2)*Real.exp (-c*u)
  have hd (u : ℝ) : HasDerivAt F (u * Real.exp (-c*u)) u := by
    have h1 := (((hasDerivAt_id u).div_const c).add_const (1/c^2)).neg
    have h2 := ((hasDerivAt_id u).const_mul (-c)).exp
    convert h1.mul h2 using 1 <;> first | rfl | (dsimp [F]; field_simp; ring)
  have hcont : Continuous (fun u : ℝ => u*Real.exp (-c*u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hcont.intervalIntegrable _ _)]
  dsimp [F]
  nlinarith only [mul_nonneg (show 0 ≤ a/c+1/c^2 by positivity) (Real.exp_pos (-c*a)).le]

private lemma exp_bulk_lower : (830000:ℝ) ≤ Real.exp (273/20) := by
  have h := Real.sum_le_exp_of_nonneg (x := 39/40) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h' : (53/20:ℝ) ≤ Real.exp (39/40) := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 53/20) h' 14
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

/-- For every singly omitted product, the weighted integral over [3/2,a]
costs at most one ten-thousandth when (n−1)/a ≥ 350. -/
theorem exterior_bulk_integral {n : ℕ} (_hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (hK : 350 ≤ ((n:ℝ)-1)/a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/2)..a,
      (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 1/10000 := by
  let K := ((n:ℝ)-1)/a
  let c := (13/500)*K
  change 350 ≤ K at hK
  have hk : 0 < K := by linarith
  have hc : 91/10 ≤ c := by dsimp [c]; linarith
  have hcp : 0 < c := by linarith
  have hap : 0 < a := by linarith
  have hnR : (1001:ℝ) ≤ (n:ℝ) := by
    have e := (le_div_iff₀ hap).mp (show 350 ≤ ((n:ℝ)-1)/a from hK); linarith
  have hn1001 : 1001 ≤ n := by exact_mod_cast hnR
  dsimp only
  change K*(4/3)*_ ≤ 1/10000
  have hcont : Continuous (fun u : ℝ => u*Real.exp (-c*u)) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun u : ℝ => u*Real.exp (-c*u)) (by linarith : 3/2 ≤ a)
    (Filter.Eventually.of_forall (fun u (hu : u ∈ Set.Ioc (3/2) a) => by
      have hh := (exterior_bulk_radial_six hn1001 z ha hu.1.le hu.2 hmean hsep).2 w hw
      have he : -(13/500)*((n:ℝ)-1)*(u/a) = -c*u := by dsimp [c,K]; ring
      rw [he] at hh
      calc
        ‖(u:ℂ)*(((rootPoly z).derivative.roots.erase w).map
            (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ =
          u*‖(((rootPoly z).derivative.roots.erase w).map
            (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ := by
              rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hu.1])]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by linarith [hu.1])))
    (hcont.intervalIntegrable _ _)
  apply (mul_le_mul_of_nonneg_left (hint.trans (integral_linear_exp hap.le hcp)) (by positivity : 0≤K*(4/3))).trans
  have he : K*(4/3)*((3/2)/c+1/c^2) = (4/3)*(500/13)*(3/2+1/c) := by
    dsimp [c]; field_simp
  have hcinv : 1/c ≤ 10/91 := (div_le_iff₀ hcp).mpr (by linarith)
  have hfac : K*(4/3)*((3/2)/c+1/c^2) ≤ 83 := by rw [he]; linarith
  have hpow : Real.exp (-c*(3/2)) ≤ 1/830000 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (exp_bulk_lower.trans (Real.exp_le_exp.mpr (by linarith)))
  rw [← mul_assoc]
  exact (mul_le_mul hfac hpow (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

end Borcea
