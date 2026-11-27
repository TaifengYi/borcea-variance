import Borcea.EndpointLowSignedCertificates
import Borcea.EndpointMediumDerivative

namespace Borcea
open BorceaVariance MeasureTheory

/-- Radial deviation damps the ordinary product when the reciprocal second
moment is near one. Away from one, its own determinant supplies the decay. -/
theorem EndpointViolation.middle_signed_core_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1 ≤ a) (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ 1/100 := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let M := ∏ j, ‖z j‖
  let ω := (∑ j, |‖z j‖-1|)/((m:ℝ)+1)
  let E := ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hs0 : 0 ≤ s := QuadraticTangZhang.secondMoment_nonneg q
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hs1 : s ≤ 1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hM0 : 0 ≤ M := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hr := QuadraticTangZhang.norm_meanComplex_le_one hm0 q hs1
  have hJ := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl M)
  change E ≤ M*‖mean q‖*(Real.sqrt s)^m at hJ
  have hE2 := pow_le_pow_left₀ (show 0≤E from norm_nonneg _)
    (hJ.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 hr)
      (pow_nonneg (Real.sqrt_nonneg s) m))) 2
  rw [mul_pow,←pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt hs0] at hE2
  have hw := v.six_deviation_gt_from300 hm hA ζ hζ
  change a*s/4 < ω at hw
  have hw' : s/4 ≤ ω := by linarith only [hw,mul_le_mul_of_nonneg_right ha hs0]
  have hw2 := pow_le_pow_left₀ (by positivity : 0≤s/4) hw' 2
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
  have harg : -((m:ℝ)+1)*ω^2/2+(m:ℝ)*(s-1) ≤ -(300/32) := by
    nlinarith only [mul_le_mul_of_nonneg_left hw2 hn0,
      mul_nonneg (by linarith only [hmR] : 0≤(m:ℝ)-((m:ℝ)+1)/16) (sub_nonneg.mpr hs1),
      mul_nonneg hn0 (sq_nonneg (1-s)),hmR]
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
  have hx := hE2.trans (hdec.trans (Real.exp_le_exp.mpr harg))
  rw [Real.exp_neg,←one_div] at hx
  change E ≤ 1/100
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    (hx.trans ((one_div_le_one_div_of_le (by norm_num) he).trans_eq (by norm_num)))

/-- The endpoint derivative costs at most a tenth of the direct primitive,
leaving the signed boundary and the integral to supply the rest. -/
theorem EndpointViolation.middle_integral_floor_of_core_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    {K : ℝ} (hCore : let q := reciprocalFamily a ζ
      ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖ ≤ K) :
    9/10-K ≤ a^2 * ∫ t in (0:ℝ)..1, t*directMajorant (reciprocalFamily a ζ) a t := by
  let q := reciprocalFamily a ζ
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  have hm0 : 0<m := by omega
  have hn : (300:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show 300≤m+1 by omega)
  have hD : 1 ≤ D := by
    apply Finset.one_le_prod; intro j _
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hroot : 17 ≤ Real.sqrt ((m:ℝ)+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hn])
  have hB := v.median_derivative_product_cap hm ζ hζ
  change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤ 33/20 at hB
  have hP : ‖originProduct q a 1‖ ≤ 1/10 := by
    nlinarith only [hB,mul_le_mul_of_nonneg_left (mul_le_mul hroot hD zero_le_one
      (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ)
    hCore
  have hK := (norm_nonneg _).trans hCore
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1, originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*
    (∫ t in (0:ℝ)..1, originProduct q a t))
  linarith only [h,h₂,hP,hJ,mul_le_mul_of_nonneg_right hrat hK,originRemainder_norm_le_direct_integral q a]

/-- The direct primitive must spend at least 89/100 in its integral on
the annulus. The two boundary terms are controlled separately at the median. -/
theorem EndpointViolation.middle_integral_floor_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1 ≤ a) (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    89/100 ≤ a^2 * ∫ t in (0:ℝ)..1, t*directMajorant (reciprocalFamily a ζ) a t := by
  linarith only [v.middle_integral_floor_of_core_from300 hm ζ hζ (v.middle_signed_core_from300 hm ha hA ζ hζ)]

/-- Removing any one factor from the quadratic exponential estimate costs at
most exp(1/2). The reciprocal second moment is retained in the prefactor. -/
theorem direct_majorant_weighted_quadratic {m : ℕ} (hm : 0 < m) (q : Fin m → ℂ) (a t : ℝ) :
    directMajorant q a t ≤ (m:ℝ)*secondMoment q*
      (Real.exp (1/2) * Real.exp (((m:ℝ)/2)*(beta a (mean q) (secondMoment q) t-1))) := by
  let f (j : Fin m) := (1:ℂ)-(a:ℂ)*(t:ℂ)*q j
  let cost (j : Fin m) := (‖f j‖^2-1)/2
  have hpt j : ‖f j‖ ≤ Real.exp (cost j) := by
    have h := Real.add_one_le_exp (cost j)
    dsimp only [cost] at h ⊢
    nlinarith only [h,sq_nonneg (‖f j‖-1)]
  apply weighted_deleted_product_bound hm q f
  intro j
  rw [norm_prod]
  have hh := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => norm_nonneg (f k))
    (fun k _ => hpt k)
  rw [←Real.exp_sum] at hh
  apply hh.trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ k, cost k = ((m:ℝ)/2)*(beta a (mean q) (secondMoment q) t-1) := by
    dsimp only [cost]
    rw [←Finset.sum_div,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [show ∑ k, ‖f k‖^2 = _ from sum_beta hm q a t]; ring
  have he := Finset.sum_erase_add Finset.univ cost (Finset.mem_univ j)
  rw [hsum] at he
  have hlo : -(1/2:ℝ) ≤ cost j := by dsimp only [cost]; linarith only [sq_nonneg ‖f j‖]
  linarith only [hlo,he]

/-- A quadratic drift bound prices the full integral in terms of a lower
bound for the scaled mass and the drift-to-mass ratio. -/
theorem weighted_quadratic_integral_price {m : ℕ} (hm0 : 0<m) (q : Fin m → ℂ) {a : ℝ}
    (ha : 0≤a) {T P : ℚ} (hT : 0<T) (hP : 1/2<P)
    (hY : (T:ℝ) ≤ (m:ℝ)*a^2*secondMoment q)
    (hμ : (P:ℝ)*a*secondMoment q ≤ (mean q).re) :
    a^2*(∫ t in (0:ℝ)..1, t*directMajorant q a t) ≤
      (5/3)*(EndpointProfile.integralPrice T (P-1/2) P : ℝ) := by
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  let F (t : ℝ) := Y*t*Real.exp (-(Y*(99/100)*t*max ((P:ℝ)-1/2) ((P:ℝ)-t/2)))
  have hPr := Rat.cast_lt (K:=ℝ) |>.mpr hP
  push_cast at hPr
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  change (P:ℝ)*a*s ≤ (mean q).re at hμ
  have hhalf : Real.exp (1/2:ℝ) ≤ 5/3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
  have point t (ht : t∈Set.Icc (0:ℝ) 1) : a^2*(t*directMajorant q a t) ≤ (5/3)*F t := by
    have he : ((m:ℝ)/2)*(beta a (mean q) s t-1) ≤
        -(Y*(99/100)*t*max ((P:ℝ)-1/2) ((P:ℝ)-t/2)) := by
      rw [max_eq_right (by linarith only [ht.2] : (P:ℝ)-1/2 ≤ (P:ℝ)-t/2)]
      dsimp only [beta,Y]
      have hmt : 0 ≤ (m:ℝ)*a*t := by positivity [ht.1]
      have hpos := mul_nonneg (mul_nonneg (show 0≤Y by dsimp [Y]; positivity) ht.1)
        (show 0≤(P:ℝ)-t/2 by linarith only [ht.2,hPr])
      dsimp only [Y] at hpos
      nlinarith only [mul_le_mul_of_nonneg_left hμ hmt,hpos]
    have hbase := direct_majorant_weighted_quadratic hm0 q a t
    have hcoef := mul_le_mul hhalf (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by norm_num)
    have hh := hbase.trans (mul_le_mul_of_nonneg_left hcoef (show 0≤(m:ℝ)*s by positivity))
    dsimp only [F,Y] at *
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (sq_nonneg a) ht.1)]
  have hI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1)
    ((by unfold directMajorant; fun_prop : Continuous (fun t => a^2*(t*directMajorant q a t))).intervalIntegrable _ _)
    ((by dsimp only [F]; fun_prop : Continuous (fun t => (5/3:ℝ)*F t)).intervalIntegrable _ _) point
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
  have hcost := EndpointProfile.integral_bound T (P-1/2) P hT (sub_pos.mpr hP) Y hY
  push_cast at hcost
  exact hI.trans (mul_le_mul_of_nonneg_left hcost (by norm_num))

private theorem middle_panel_cost : EndpointProfile.integralPrice 74 (1/32) (17/32) ≤ 53/100 :=
  by decide +kernel

/-- A violating configuration anywhere on the degree-300 annulus has real
reciprocal drift strictly below 17/32 of its scaled second moment. -/
theorem EndpointViolation.middle_drift_lt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1 ≤ a) (hA : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (mean (reciprocalFamily a ζ)).re < 17/32 * a * secondMoment (reciprocalFamily a ζ) := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  have hm0 : 0<m := by omega
  have hmR : 299 ≤ (m:ℝ) := by exact_mod_cast hm
  have hap := v.radius_pos
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hf : 1/(1+a)^2 ≤ s := by
    have h := v.floor; rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hfy := (div_le_iff₀ (by positivity : 0 < (1+a)^2)).mp hf
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1+a) (by linarith only [ha] : 1+a ≤ 2*a) 2
  have hAs : 1/4 ≤ a^2*s := by nlinarith only [hfy,mul_le_mul_of_nonneg_right hsq hs]
  have hY : 74 ≤ Y := by
    dsimp only [Y]
    nlinarith only [mul_le_mul hmR hAs (by norm_num) (Nat.cast_nonneg (α:=ℝ) m)]
  by_contra! hμ
  have hI := weighted_quadratic_integral_price hm0 q hap.le (T:=74) (P:=17/32)
    (by norm_num) (by norm_num) (by simpa using hY) (by push_cast; exact hμ)
  have hprice := Rat.cast_le (K:=ℝ) |>.mpr middle_panel_cost
  push_cast at hprice
  norm_num [show (17/32-1/2:ℚ)=1/32 by norm_num] at hI
  have hlow := v.middle_integral_floor_from300 hm ha hA ζ hζ
  change _ ≤ a^2*(∫ t in (0:ℝ)..1, t*directMajorant q a t) at hlow
  linarith only [hI,hprice,hlow]

end Borcea
