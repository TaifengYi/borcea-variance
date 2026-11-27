import Borcea.EndpointExteriorBulkFifty
import Borcea.ExteriorRadial
import Borcea.ExteriorTailIntegral

namespace Borcea

private lemma absolute_middle_tangent {u : ℝ} (hu : 3/10 ≤ u) :
    3/100 + (19/100)*(u-3/10) ≤ (6/7)*(u-Real.log (1+u)) := by
  have h := Real.sum_le_exp_of_nonneg (x:=53/200) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hl : Real.log (13/10) ≤ 53/200 := (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hpos : 0 < (1+u)/(13/10) := by positivity [show 0<u by linarith]
  have ht := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by linarith : 1+u≠0) (by norm_num)] at ht
  linarith

/-- The weighted omitted integral between 0.3 and 1.5 decays with the collision ratio. -/
theorem absolute_middle_integral {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 50 ≤ a) (hK : 50 ≤ ((n:ℝ)-1)/a)
    (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/10)..(3/2), (u:ℂ)*
      (s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 3*Real.exp (-(3/100)*(((n:ℝ)-1)/a)) := by
  let K := ((n:ℝ)-1)/a
  let c := (19/100)*K
  let s := (rootPoly z).derivative.roots.erase w
  let P (u : ℝ) := (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod
  let F := (21/20)*Real.exp (-(3/100)*K+c*(3/10))
  change 50 ≤ K at hK
  have hk : 0<K := by linarith
  have hc : 0<c := mul_pos (by norm_num) hk
  have hfac : 0 ≤ F := mul_nonneg (by norm_num) (Real.exp_pos _).le
  have hap : 0<a := by linarith
  have hcont : Continuous (fun t : ℝ => F*(t*Real.exp (-c*t))) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (f:=P) (g:=fun t : ℝ => F*(t*Real.exp (-c*t))) (by norm_num : (3/10:ℝ) ≤ 3/2)
    (Filter.Eventually.of_forall (fun u hu => by
      have hu' : 0 ≤ u := by linarith [hu.1]
      have ht := absolute_middle_tangent hu.1.le
      have he := (exterior_local_radial hn z (by linarith) hu' hu.2 hmean hsep).2 w hw
      have hl : 0 < 1-u/a := sub_pos.mpr ((div_lt_one hap).mpr (by linarith [hu.2]))
      have hq : (1-u/a)⁻¹ ≤ 21/20 := by
        rw [inv_eq_one_div,div_le_iff₀ hl]
        linarith [(div_le_iff₀ hap).mpr (by linarith [hu.2] : u≤ (1/21)*a)]
      have hE : Real.exp (-K*(6/7)*(u-Real.log (1+u))) ≤
          Real.exp (-(3/100)*K+c*(3/10))*Real.exp (-c*u) := by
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
  change K*(4/3)*‖∫ u : ℝ in (3/10)..(3/2), P u‖ ≤ _
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0≤K*(4/3))).trans
  have hprod : K*(4/3)*(F*(((3/10)/c+1/c^2)*Real.exp (-c*(3/10)))) =
      ((7/5)*(100/19)*(3/10+1/c))*Real.exp (-(3/100)*K) := by
    dsimp [F]
    have he : Real.exp (-(3/100)*K+c*(3/10))*Real.exp (-c*(3/10)) =
        Real.exp (-(3/100)*K) := by rw [← Real.exp_add]; congr 1; ring
    rw [← he]
    dsimp [c]; field_simp; ring
  rw [hprod]
  have hinv : 1/c ≤ 2/19 := (div_le_iff₀ hc).mpr (by dsimp [c]; linarith)
  have hcoef : (7/5)*(100/19)*(3/10+1/c) ≤ 3 := by linarith
  exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
/-- For every singly omitted product, the weighted integral over [3/2,a]
costs at most one fiftieth when both the radius and the collision ratio reach fifty. -/
theorem absolute_bulk_integral {n : ℕ} (_hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 50 ≤ a) (hK : 50 ≤ ((n:ℝ)-1)/a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/2)..a,
      (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 1/50 := by
  let K := ((n:ℝ)-1)/a
  let c := (19/100)*K
  change 50 ≤ K at hK
  have hk : 0 < K := by linarith
  have hc : 19/2 ≤ c := by dsimp [c]; linarith
  have hcp : 0 < c := by linarith
  have hap : 0 < a := by linarith
  have hnR : (1001:ℝ) ≤ (n:ℝ) := by
    have e := (le_div_iff₀ hap).mp (show 50 ≤ ((n:ℝ)-1)/a from hK); linarith
  have hn1001 : 1001 ≤ n := by exact_mod_cast hnR
  dsimp only
  change K*(4/3)*_ ≤ 1/50
  have hcont : Continuous (fun u : ℝ => u*Real.exp (-c*u)) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun u : ℝ => u*Real.exp (-c*u)) (by linarith : 3/2 ≤ a)
    (Filter.Eventually.of_forall (fun u (hu : u ∈ Set.Ioc (3/2) a) => by
      have hh := (exterior_bulk_radial_fifty (by omega : 101≤n) z (by linarith : 27≤a) hu.1.le hu.2 hmean hsep).2 w hw
      have he : -(19/100)*((n:ℝ)-1)*(u/a) = -c*u := by dsimp [c,K]; ring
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
  have he : K*(4/3)*((3/2)/c+1/c^2) = (4/3)*(100/19)*(3/2+1/c) := by
    dsimp [c]; field_simp
  have hcinv : 1/c ≤ 2/19 := (div_le_iff₀ hcp).mpr (by linarith)
  have hfac : K*(4/3)*((3/2)/c+1/c^2) ≤ 12 := by rw [he]; linarith
  have hpow : Real.exp (-c*(3/2)) ≤ 1/1000 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    have hx := Real.sum_le_exp_of_nonneg (x:=(10:ℝ)) (by norm_num) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [hx] : (1000:ℝ)≤Real.exp 10).trans (Real.exp_le_exp.mpr (by linarith)))
  rw [← mul_assoc]
  exact (mul_le_mul hfac hpow (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

/-- For every singly omitted product, the weighted integral over [3/2,a]
costs at most one fiftieth when both the radius and the collision ratio reach fifty. -/
theorem absolute_bulk_integral20_low {n : ℕ} (_hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 27 ≤ a) (hK : 20 ≤ ((n:ℝ)-1)/a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/2)..a,
      (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 1/15 := by
  let K := ((n:ℝ)-1)/a
  let c := (19/100)*K
  change 20 ≤ K at hK
  have hk : 0 < K := by linarith
  have hc : 19/5 ≤ c := by dsimp [c]; linarith
  have hcp : 0 < c := by linarith
  have hap : 0 < a := by linarith
  have hnR : (101:ℝ) ≤ (n:ℝ) := by
    have e := (le_div_iff₀ hap).mp (show 20 ≤ ((n:ℝ)-1)/a from hK); linarith
  have hn1001 : 101 ≤ n := by exact_mod_cast hnR
  dsimp only
  change K*(4/3)*_ ≤ 1/15
  have hcont : Continuous (fun u : ℝ => u*Real.exp (-c*u)) := by fun_prop
  have hint := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (g := fun u : ℝ => u*Real.exp (-c*u)) (by linarith : 3/2 ≤ a)
    (Filter.Eventually.of_forall (fun u (hu : u ∈ Set.Ioc (3/2) a) => by
      have hh := (exterior_bulk_radial_fifty (by omega : 101≤n) z (by linarith : 27≤a) hu.1.le hu.2 hmean hsep).2 w hw
      have he : -(19/100)*((n:ℝ)-1)*(u/a) = -c*u := by dsimp [c,K]; ring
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
  have he : K*(4/3)*((3/2)/c+1/c^2) = (4/3)*(100/19)*(3/2+1/c) := by
    dsimp [c]; field_simp
  have hcinv : 1/c ≤ 5/19 := (div_le_iff₀ hcp).mpr (by linarith)
  have hfac : K*(4/3)*((3/2)/c+1/c^2) ≤ 13 := by rw [he]; linarith
  have hpow : Real.exp (-c*(3/2)) ≤ 1/200 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div]
    have hx := Real.sum_le_exp_of_nonneg (x:=(11/2:ℝ)) (by norm_num) 10
    norm_num [Finset.sum_range_succ,Nat.factorial] at hx
    exact one_div_le_one_div_of_le (by norm_num) ((by linarith only [hx] : (200:ℝ)≤Real.exp (11/2)).trans (Real.exp_le_exp.mpr (by linarith)))
  rw [← mul_assoc]
  exact (mul_le_mul hfac hpow (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem absolute_bulk_integral20 {n : ℕ} (_hn : 2 ≤ n) (z : Fin n → ℂ) {a : ℝ}
    (ha : 32 ≤ a) (hK : 20 ≤ ((n:ℝ)-1)/a) (hmean : ∑ i, ‖z i‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots.erase w
    (((n:ℝ)-1)/a)*(4/3)*‖∫ u : ℝ in (3/2)..a,
      (u:ℂ)*(s.map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ 1/15 :=
  absolute_bulk_integral20_low _hn z (by linarith) hK hmean hsep w hw

end Borcea