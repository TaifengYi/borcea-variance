import Borcea.ExteriorRadial
import Borcea.ExteriorTailIntegral

namespace Borcea

private lemma radial_middle_tangent {u : ℝ} (hu : 9/50 ≤ u) :
    3/250 + (13/100)*(u-9/50) ≤ (6/7)*(u-Real.log (1+u)) := by
  have h := Real.sum_le_exp_of_nonneg (x:=83/500) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hl : Real.log (59/50) ≤ 83/500 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hpos : 0 < (1+u)/(59/50) := by positivity [show 0<u by linarith]
  have ht := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by linarith : 1+u≠0) (by norm_num)] at ht
  linarith

/-- The weighted omitted integral between 0.18 and 1.5 costs at most
0.043, using only the local radial envelope and its tangent. -/
theorem exterior_middle_integral {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 6 ≤ a) (hK : 350 ≤ ((n:ℝ)-1)/a)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (9/50)..(3/2), (u:ℂ)*
      (s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 43/1000 := by
  let K := ((n:ℝ)-1)/a
  let c := (13/100)*K
  let s := (rootPoly z).derivative.roots.erase w
  let P (u : ℝ) := (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod
  let F := (4/3)*Real.exp (-(3/250)*K+c*(9/50))
  change 350 ≤ K at hK
  have hk : 0<K := by linarith
  have hc : 0<c := mul_pos (by norm_num) hk
  have hfac : 0 ≤ F := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hap : 0<a := by linarith
  have hcont : Continuous (fun t : ℝ => F*(t*Real.exp (-c*t))) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (f:=P) (g:=fun t : ℝ => F*(t*Real.exp (-c*t))) (by norm_num : (9/50:ℝ) ≤ 3/2)
    (Filter.Eventually.of_forall (fun u hu => by
      have hu' : 0 ≤ u := by linarith [hu.1]
      have ht := radial_middle_tangent hu.1.le
      have he := (exterior_local_radial hn z ha hu' hu.2 hmean hsep).2 w hw
      have hl : 0 < 1-u/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith [hu.2]))
      have hq : (1-u/a)⁻¹ ≤ 4/3 := by
        rw [inv_eq_one_div,div_le_iff₀ hl]
        linarith [(div_le_iff₀ hap).mpr (by linarith [hu.2] : u≤ (1/4)*a)]
      have hE : Real.exp (-K*(6/7)*(u-Real.log (1+u))) ≤
          Real.exp (-(3/250)*K+c*(9/50))*Real.exp (-c*u) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [c]
        nlinarith only [mul_le_mul_of_nonneg_left ht hk.le]
      dsimp only [P]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu']
      rw [div_eq_mul_inv] at he
      apply (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul hE hq (inv_nonneg.mpr hl.le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))) hu').trans
      dsimp [F]; exact le_of_eq (by ring))) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  have h := hint.trans (mul_le_mul_of_nonneg_left (integral_linear_exp (by norm_num : 0≤(3/2:ℝ)) hc) hfac)
  change K*(4/3)*‖∫ u : ℝ in (9/50)..(3/2), P u‖ ≤ _
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0≤K*(4/3))).trans
  have hprod : K*(4/3)*(F*(((9/50)/c+1/c^2)*Real.exp (-c*(9/50)))) =
      ((16/9)*(100/13)*(9/50+1/c))*Real.exp (-(3/250)*K) := by
    dsimp [F]
    have he : Real.exp (-(3/250)*K+c*(9/50))*Real.exp (-c*(9/50)) =
        Real.exp (-(3/250)*K) := by rw [← Real.exp_add]; congr 1; ring
    rw [← he]
    dsimp [c]; field_simp; ring
  rw [hprod]
  have hinv : 1/c ≤ 2/91 := (div_le_iff₀ hc).mpr (by dsimp [c]; linarith)
  have hcoef : (16/9)*(100/13)*(9/50+1/c) ≤ 277/100 := by linarith
  have hx := Real.sum_le_exp_of_nonneg (x:=21/5) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at hx
  have hlarge : 65 ≤ Real.exp ((3/250)*K) := (by linarith : (65:ℝ) ≤ Real.exp (21/5)).trans
    (Real.exp_le_exp.mpr (by linarith))
  have htail : Real.exp (-(3/250)*K) ≤ 1/65 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hlarge
  exact (mul_le_mul hcoef htail (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

end Borcea
