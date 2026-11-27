import Borcea.EndpointMiddleDrift300

namespace Borcea
open BorceaVariance MeasureTheory

/-- The ordinary and reciprocal determinants have a small combined product
once the squared marked scale exceeds 300. -/
theorem EndpointViolation.middle_determinants_scaled {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {c : ℝ} (hmC : c/32≤m) (hY : c≤a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) :
    ((∏ j, ‖z j‖)*(Real.sqrt (secondMoment (reciprocalFamily a ζ)))^m)^2≤Real.exp (-(c/32)) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let M := ∏ j, ‖z j‖
  let ω := (∑ j, |‖z j‖-1|)/((m:ℝ)+1)
  have hm0 : 0<m := by omega
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hp := v.radius_pos
  change c≤a^2*((m:ℝ)*s) at hY
  have hw := v.six_deviation_gt_from300 hm hA ζ hζ
  change a*s/4 < ω at hw
  have hw2 := pow_le_pow_left₀ (show 0≤a*s/4 by positivity) hw.le 2
  have hrad := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖)
    (fun j => norm_nonneg _) v.total
  push_cast at hrad
  change M^2 ≤ Real.exp (-((m:ℝ)+1)*ω^2/2) at hrad
  have hpow := pow_le_pow_left₀ hs0 (show s≤Real.exp (s-1) by
    linarith only [Real.add_one_le_exp (s-1)]) m
  rw [←Real.exp_nat_mul] at hpow
  have hdec := mul_le_mul hrad hpow (pow_nonneg hs0 _) (Real.exp_pos _).le
  rw [←Real.exp_add] at hdec
  have hn0 : 0 ≤ (m:ℝ)+1 := by positivity
  have harg : -((m:ℝ)+1)*ω^2/2+(m:ℝ)*(s-1) ≤ -(c/32) := by
    nlinarith only [mul_le_mul_of_nonneg_left hw2 hn0,
      mul_nonneg (show 0≤(m:ℝ)-c/32 by linarith only [hmC]) (sub_nonneg.mpr hs1),
      mul_le_mul_of_nonneg_right hY hs0,sq_nonneg (a*s)]
  change (M*(Real.sqrt s)^m)^2≤_
  rw [mul_pow,←pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt hs0]
  exact hdec.trans (Real.exp_le_exp.mpr harg)

theorem EndpointViolation.middle_determinants_of_mass {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hY : 300≤a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) :
    (∏ j, ‖z j‖)*(Real.sqrt (secondMoment (reciprocalFamily a ζ)))^m≤1/100 := by
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hx := v.middle_determinants_scaled hm hA ζ hζ (c:=300) (by linarith only [hmR]) hY
  have he : (10000:ℝ) ≤ Real.exp (300/32) := by
    have h9 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10 ≤ Real.exp 1) 9
    rw [←Real.exp_nat_mul] at h9
    norm_num at h9
    have h3 := Real.add_one_le_exp (3/8 : ℝ)
    have h := mul_le_mul h9 h3 (by norm_num) (Real.exp_nonneg _)
    rw [←Real.exp_add] at h
    norm_num at h ⊢
    linarith
  rw [Real.exp_neg,←one_div] at hx
  apply (sq_le_sq₀ (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) m)) (by norm_num)).mp
  exact hx.trans ((one_div_le_one_div_of_le (by norm_num) he).trans_eq (by norm_num))

theorem EndpointViolation.middle_determinants_of_mass240 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hY : 240≤a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) :
    (∏ j, ‖z j‖)*(Real.sqrt (secondMoment (reciprocalFamily a ζ)))^m≤1/32 := by
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hx := v.middle_determinants_scaled hm hA ζ hζ (c:=240) (by linarith only [hmR]) hY
  have he : (1024:ℝ)≤Real.exp (240/32) := by
    have h7 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 7
    rw [←Real.exp_nat_mul] at h7; norm_num at h7
    exact (by linarith only [h7] : 1024≤Real.exp 7).trans (Real.exp_le_exp.mpr (by norm_num))
  rw [Real.exp_neg,←one_div] at hx
  apply (sq_le_sq₀ (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg (Real.sqrt_nonneg _) m)) (by norm_num)).mp
  exact hx.trans ((one_div_le_one_div_of_le (by norm_num) he).trans_eq (by norm_num))

theorem EndpointViolation.middle_core_of_mass {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hA : a≤6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hY : 300≤a^2*((m:ℝ)*secondMoment (reciprocalFamily a ζ))) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖≤1/100 := by
  let q := reciprocalFamily a ζ
  have hm0 : 0<m := by omega
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hr := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs
  have hM := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl _)
  apply hM.trans
  apply le_trans _ (v.middle_determinants_of_mass hm hA ζ hζ hY)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hr) (pow_nonneg (Real.sqrt_nonneg _) _)

end Borcea
