import Borcea.EndpointMiddleDrift300

namespace Borcea
open BorceaVariance MeasureTheory

private theorem core_decay {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a r : ℝ} (v : EndpointViolation z i a)
    (hr : 0≤r) (hr1 : r≤1) (hra : r≤a) (hA : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖^2 ≤
      Real.exp (-(300*r^2/32)) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let M := ∏j,‖z j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  let E := ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖
  have hm0 : 0<m := by omega
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hM0 : 0≤M := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hrq := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1
  have hJ := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl M)
  change E ≤ M*‖mean q‖*(Real.sqrt s)^m at hJ
  have hE := pow_le_pow_left₀ (show 0≤E from norm_nonneg _)
    (hJ.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 hrq)
      (pow_nonneg (Real.sqrt_nonneg s) m))) 2
  rw [mul_pow,←pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt hs0] at hE
  have hw := v.six_deviation_gt_from300 hm hA ζ hζ
  change a*s/4<ω at hw
  have hω : r*s/4≤ω := by linarith only [hw,mul_le_mul_of_nonneg_right hra hs0]
  have hω2 := pow_le_pow_left₀ (by positivity : 0≤r*s/4) hω 2
  have hprod := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖)
    (fun j => norm_nonneg _) v.total
  push_cast at hprod
  change M^2 ≤ Real.exp (-((m:ℝ)+1)*ω^2/2) at hprod
  have hs := pow_le_pow_left₀ hs0 (show s≤Real.exp (s-1) by linarith only [Real.add_one_le_exp (s-1)]) m
  rw [←Real.exp_nat_mul] at hs
  have he := mul_le_mul hprod hs (pow_nonneg hs0 _) (Real.exp_pos _).le
  rw [←Real.exp_add] at he
  have h1 : r^2≤1 := by simpa using pow_le_pow_left₀ hr hr1 2
  have hrm : 300*r^2/16≤(m:ℝ) := by linarith
  have hωn := mul_le_mul (show (300:ℝ)≤(m:ℝ)+1 by linarith) hω2 (sq_nonneg _) (by positivity)
  apply (hE.trans he).trans (Real.exp_le_exp.mpr _)
  nlinarith only [hωn,mul_le_mul_of_nonneg_right hrm (sub_nonneg.mpr hs1),
    mul_nonneg (sq_nonneg r) (sq_nonneg (1-s))]

private theorem exp_cap {R k : ℝ} (n : ℕ) (hn : (n:ℝ)≤R)
    (hc : 1≤k^2*((271/100:ℝ)^n*(1+(R-n)+(R-n)^2/2))) : Real.exp (-R)≤k^2 := by
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤271/100)
    (show (271/100:ℝ)≤Real.exp 1 by linarith [Real.exp_one_gt_d9]) n)
    (Real.quadratic_le_exp_of_nonneg (sub_nonneg.mpr hn))
    (by nlinarith only [hn,sq_nonneg (R-n)] : 0≤1+(R-n)+(R-n)^2/2) (by positivity)
  rw [←Real.exp_nat_mul,←Real.exp_add,mul_one,add_sub_cancel] at h
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  exact hc.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

/-- The upper bound for the real reciprocal mean divided by the marked radius
and the reciprocal second moment, across the compact subunit annulus. -/
noncomputable def subunitDriftBound (a : ℝ) : ℝ :=
  if a≤1/4 then 9/10 else if a≤3/8 then 7/8 else if a≤1/2 then 3/4
  else if a≤3/4 then 3/5 else 109/200

theorem EndpointViolation.subunit_drift_lt_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re <
      subunitDriftBound a * a * secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let E := ‖(a:ℂ)*mean q*jointProduct (fun j => z (i.succAbove j)) q‖
  let Y := (m:ℝ)*a^2*s
  have hm0 : 0<m := by omega
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hp := v.radius_pos
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hr0 : 0≤E := norm_nonneg _
  have mass {b T : ℝ} (hb : 0≤b) (hab : b≤a) (hT : 0≤T) (hnum : T*(1+b)^2≤299*b^2) :
      T≤Y := by
    have hf : 1/(1+a)^2≤s := by
      have h := v.floor; rw [←hζ,v.mark_eq] at h
      simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
        Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
    have h1 := (div_le_iff₀ (by positivity)).mp hf
    have h2 := pow_le_pow_left₀ (by positivity : 0≤b*(1+a))
      (show b*(1+a)≤(1+b)*a by linarith only [hab]) 2
    have h3 : b^2≤(1+b)^2*(a^2*s) := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg b),mul_le_mul_of_nonneg_right h2 hs0]
    apply (mul_le_mul_iff_right₀ (by positivity : 0<(1+b)^2)).mp
    dsimp only [Y]
    nlinarith only [mul_le_mul hmR h3 (sq_nonneg _) (Nat.cast_nonneg (α:=ℝ) m),hnum]
  have signed {b A K : ℝ} (hb : 0<b) (hlo : b≤a) (hhi : a≤A)
      (hnum : A+1/(300*b)+1/299≤K) : E≤K := by
    have hden := mul_le_mul (show (300:ℝ)≤(m:ℝ)+1 by linarith) hlo hb.le (by positivity)
    have hc := v.signed_core_radius hm0 ζ hζ
    change E≤_ at hc
    linarith only [hc,hhi,hnum,one_div_le_one_div_of_le (by positivity : 0<300*b) hden,
      one_div_le_one_div_of_le (by norm_num : (0:ℝ)<299) hmR]
  have radial {b K : ℝ} (hb : 0≤b) (hb1 : b≤1) (hlo : b≤a) (hk : 0≤K)
      (hnum : Real.exp (-(300*b^2/32))≤K^2) : E≤K :=
    (sq_le_sq₀ hr0 hk).mp ((core_decay hm v hb hb1 hlo (by linarith) ζ hζ).trans hnum)
  have row {T P K : ℚ} (hT : 0<T) (hP : 1/2<P) (hY : (T:ℝ)≤Y) (hE : E≤(K:ℝ))
      (price : 5/3*EndpointProfile.integralPrice T (P-1/2) P<9/10-K) :
      (mean q).re < (P:ℝ)*a*s := by
    by_contra! high
    have hu := weighted_quadratic_integral_price hm0 q hp.le hT hP hY high
    have hl := v.middle_integral_floor_of_core_from300 hm ζ hζ hE
    have hc := Rat.cast_lt (K:=ℝ) |>.mpr price
    push_cast at hc
    linarith only [hu,hl,hc]
  unfold subunitDriftBound
  split_ifs with ha25 ha38 ha50 ha75
  · have hlog : 11/2≤Real.log ((m:ℝ)+1) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
      rw [←Real.exp_nat_mul]
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
      rw [←Real.exp_nat_mul] at h
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤300)
        (show 300≤(m:ℝ)+1 by linarith) 2
      norm_num at h hh ⊢; linarith only [h,hh]
    have hcut := v.mass_gt_log_cut (by omega)
    rw [←hζ,v.mark_eq] at hcut
    have hrew (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
      dist_eq_norm,Nat.cast_add,Nat.cast_one,hrew,sum_sq_eq_card_mul_secondMoment hm0] at hcut
    have hY : 9≤Y := by dsimp [Y,s]; nlinarith only [hlog,hcut]
    simpa using row (T:=9) (P:=9/10) (K:=29/100) (by norm_num) (by norm_num)
      (by simpa using hY) (by push_cast; exact signed (by norm_num) ha ha25 (by norm_num)) (by decide +kernel)
  · simpa using row (T:=11) (P:=7/8) (K:=2/5) (by norm_num) (by norm_num)
      (by push_cast; exact mass (by norm_num) (le_of_not_ge ha25) (by norm_num) (by norm_num))
      (by push_cast; exact signed (by norm_num) (le_of_not_ge ha25) ha38 (by norm_num)) (by decide +kernel)
  · simpa using row (T:=22) (P:=3/4) (K:=13/25) (by norm_num) (by norm_num)
      (by push_cast; exact mass (by norm_num) (le_of_not_ge ha38) (by norm_num) (by norm_num))
      (by push_cast; exact signed (by norm_num) (le_of_not_ge ha38) ha50 (by norm_num)) (by decide +kernel)
  · simpa using row (T:=33) (P:=3/5) (K:=5/16) (by norm_num) (by norm_num)
      (by push_cast; exact mass (by norm_num) (le_of_not_ge ha50) (by norm_num) (by norm_num))
      (by
        push_cast
        exact radial (by norm_num) (by norm_num) (le_of_not_ge ha50) (by norm_num)
          (exp_cap 2 (by norm_num) (by norm_num))) (by decide +kernel)
  · simpa using row (T:=54) (P:=109/200) (K:=2/25) (by norm_num) (by norm_num)
      (by push_cast; exact mass (by norm_num) (le_of_not_ge ha75) (by norm_num) (by norm_num))
      (by
        push_cast
        exact radial (by norm_num) (by norm_num) (le_of_not_ge ha75) (by norm_num)
          (exp_cap 5 (by norm_num) (by norm_num))) (by decide +kernel)

end Borcea

