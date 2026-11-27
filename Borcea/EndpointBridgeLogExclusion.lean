import Borcea.EndpointBridgeLogInterpolation
import Borcea.EndpointBridgeLowDrift300
import Borcea.EndpointBridgeMassFloor
import Borcea.ExteriorTailIntegral

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem terminal_exp_integral (c a : ℝ) (hc : 0<c) :
    (∫ t in a..1,Real.exp (-c*(1-t)))≤1/c := by
  let F (t : ℝ) := Real.exp (-c*(1-t))/c
  have hd (t : ℝ) : HasDerivAt F (Real.exp (-c*(1-t))) t := by
    have h := ((((hasDerivAt_id t).const_sub 1).const_mul (-c)).exp).div_const c
    convert h using 1 <;> first | rfl | (simp only [id_eq]; field_simp <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-c*(1-t)))).intervalIntegrable _ _)]
  dsimp only [F]; simp only [sub_self,mul_zero,Real.exp_zero]
  linarith only [div_nonneg (Real.exp_pos (-c*(1-a))).le hc.le]

private theorem compact_interpolation_price {Y y C l r d N A₁ A₂ A₃ : ℝ} (hY : y≤Y)
    (hy : 0<y) (hC : 0≤C) (hℓ : 0<l) (hr : 0<r) (hd : 0<d) (hN : 0<N)
    (hearly : l ≤ (7/10)*(1/6-C*(3/10))) (hmid : r ≤ (21/100)*(1/6-C*(13/20)))
    (htail : 9 ≤ y*((13/20)*(1/6-C)-d)) (hA : 1≤A₁*y*l^2) (hA₁ : 0≤A₁)
    (hry : 1≤r*y) (hNexp : N≤Real.exp (r*y)) (hA₂ : (91/400)*y≤A₂*N)
    (hA₃ : 1≤86*A₃*d) :
    (∫ t in (0:ℝ)..1, Y*t*Real.exp (-(9/2)*t^2-Y*t*(1-t)*(1/6-C*t))) ≤ A₁+A₂+A₃ := by
  let F (t : ℝ) := Y*t*Real.exp (-(9/2)*t^2-Y*t*(1-t)*(1/6-C*t))
  have hc : Continuous F := by dsimp only [F]; fun_prop
  have hY0 := hy.trans_le hY
  have hcost0 : (∫ t in (0:ℝ)..(3/10),F t) ≤ A₁ := by
    have hI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤3/10)
      (hc.intervalIntegrable _ _) ((by fun_prop : Continuous (fun t : ℝ => Y*(t*Real.exp (-(Y*l)*t)))).intervalIntegrable _ _) (fun t ht => by
        have hcl : 1/6-C*(3/10) ≤ 1/6-C*t := by linarith only [mul_le_mul_of_nonneg_left ht.2 hC]
        have hp : 0≤1/6-C*(3/10) := by linarith only [hearly,hℓ]
        have hcoef : l≤(1-t)*(1/6-C*t) := hearly.trans
          (mul_le_mul (by linarith only [ht.2]) hcl hp (by linarith only [ht.2]))
        have harg := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hY0.le ht.1)
        dsimp only [F]
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [harg,sq_nonneg t])) (mul_nonneg hY0.le ht.1))
    rw [intervalIntegral.integral_const_mul] at hI
    have hE := integral_linear_exp (h:=0) (by norm_num : (0:ℝ)≤3/10) (mul_pos hY0 hℓ)
    simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hE
    apply hI.trans ((mul_le_mul_of_nonneg_left hE hY0.le).trans _)
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have hagr : 1≤A₁*Y*l^2 := by nlinarith only [hA,mul_le_mul_of_nonneg_right hY (mul_nonneg hA₁ (sq_nonneg l))]
    nlinarith only [mul_le_mul_of_nonneg_left hagr hY0.le]
  have hcost1 : (∫ t in (3/10:ℝ)..(13/20),F t) ≤ A₂ := by
    have hscale : Y≤y*Real.exp (r*(Y-y)) := by
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*(Y-y))) hy.le
      nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hry) (sub_nonneg.mpr hY)]
    have hg : Y*Real.exp (-(r*Y))≤y/N := by
      rw [le_div_iff₀ hN]
      have h1 := mul_le_mul hscale hNexp hN.le (mul_nonneg hy.le (Real.exp_pos _).le)
      rw [mul_assoc,←Real.exp_add,show r*(Y-y)+r*y=r*Y by ring] at h1
      rw [Real.exp_neg,←one_div]
      field_simp
      rw [mul_comm Y r]
      nlinarith only [h1]
    have hI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (3/10:ℝ)≤13/20)
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (b:=(13/20:ℝ)) (c:=(13/20)*(y/N))) (fun t ht => by
        have hcl : 1/6-C*(13/20)≤1/6-C*t := by linarith only [mul_le_mul_of_nonneg_left ht.2 hC]
        have hcp : 0≤1/6-C*(13/20) := by linarith only [hmid,hr]
        have hprod : (21/100:ℝ)≤t*(1-t) := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤7/10-t by linarith only [ht.2])]
        have hcoef := hmid.trans (mul_le_mul hprod hcl hcp (by positivity [ht.1,show 0≤1-t by linarith only [ht.2]]))
        have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -(9/2)*t^2-Y*t*(1-t)*(1/6-C*t) ≤ -(r*Y) by
          nlinarith only [mul_le_mul_of_nonneg_left hcoef hY0.le,sq_nonneg t])) hY0.le
        dsimp only [F]
        nlinarith only [mul_le_mul ht.2 (h.trans hg) (by positivity) (by norm_num)])
    rw [intervalIntegral.integral_const] at hI
    simp only [smul_eq_mul] at hI
    apply hI.trans
    rw [show ((13/20:ℝ)-3/10)*(13/20*(y/N))=(91/400*y)/N by ring,div_le_iff₀ hN]
    exact hA₂
  have hcost2 : (∫ t in (13/20:ℝ)..1,F t) ≤ A₃ := by
    have hstar : 0≤(13/20)*(1/6-C)-d := by
      by_contra! hh; linarith only [htail,mul_neg_of_pos_of_neg hy hh]
    have hYstar := htail.trans (mul_le_mul_of_nonneg_right hY hstar)
    have hbig : 0≤1/6-C := by linarith only [hstar,hd]
    have hE : Real.exp (-(9/2:ℝ))≤1/86 := by
      rw [Real.exp_neg,←one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      apply le_trans _ (exp_lower_quadratic_after_nat 4 (by norm_num : (4:ℝ)≤9/2))
      norm_num
    have hI := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (13/20:ℝ)≤1)
      (hc.intervalIntegrable _ _) ((by fun_prop : Continuous (fun t : ℝ => (Y/86)*Real.exp (-(Y*d)*(1-t)))).intervalIntegrable _ _) (fun t ht => by
        have h0 : 0≤t := by linarith only [ht.1]
        have hh : 1/6-C≤1/6-C*t := by nlinarith only [mul_le_mul_of_nonneg_left ht.2 hC]
        have h11 := mul_le_mul ht.1 hh hbig h0
        have h12 := mul_le_mul_of_nonneg_left h11 hY0.le
        have h13 := mul_le_mul_of_nonneg_right (show 9+Y*d ≤ Y*t*(1/6-C*t) by nlinarith only [hYstar,h12]) (sub_nonneg.mpr ht.2)
        have he := Real.exp_le_exp.mpr (show -(9/2)*t^2-Y*t*(1-t)*(1/6-C*t) ≤ -(9/2)+(-(Y*d)*(1-t)) by
          nlinarith only [h13,sq_nonneg (1-t)])
        rw [Real.exp_add] at he
        have hle := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)) hY0.le
        dsimp only [F]
        nlinarith only [hle,mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hY0.le (Real.exp_pos (-(9/2)*t^2-Y*t*(1-t)*(1/6-C*t))).le)])
    rw [intervalIntegral.integral_const_mul] at hI
    apply hI.trans ((mul_le_mul_of_nonneg_left (terminal_exp_integral _ _ (mul_pos hY0 hd)) (by positivity)).trans _)
    have he : Y/86*(1/(Y*d))=1/(86*d) := by field_simp
    rw [he,div_le_iff₀ (by positivity)]; linarith only [hA₃]
  change (∫ t in (0:ℝ)..1,F t)≤_
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (3/10)) (hc.intervalIntegrable (3/10) 1),
    ←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (3/10) (13/20)) (hc.intervalIntegrable (13/20) 1)]
  linarith only [hcost0,hcost1,hcost2]


/-- The complete positive-drift interval in the compact inner annulus uses
the endpoint derivative itself to control the last part of the integral. -/
theorem EndpointViolation.inner_positive_drift_30000 {m : ℕ} (hm : 30000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hμ : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : (30000:ℝ)≤m := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by positivity
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hD : 1≤∏ j,‖(a:ℂ)-ζ j‖ := Finset.one_le_prod (fun j _ => (hfar j).le)
  have hS : 165≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have hprod : ‖originProduct q a 1‖≤1/100 := by
    have h := v.median_derivative_product_cap (by omega) ζ hζ
    change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*(∏ j,‖(a:ℂ)-ζ j‖))≤33/20 at h
    nlinarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul hS hD zero_le_one (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have hlog : Real.log ‖originProduct q a 1‖≤-(9/2) := by
    have hpos : 0<‖originProduct q a 1‖ := by
      unfold originProduct QuadraticTangZhang.originProduct
      rw [norm_prod]
      apply Finset.prod_pos
      intro j _
      simp only [Complex.ofReal_one,mul_one]
      have h := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
      rw [norm_one,norm_mul,Complex.norm_of_nonneg hp.le] at h
      linarith only [h,hA,mul_le_of_le_one_right hp.le (hq j)]
    rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div]
    apply hprod.trans (one_div_le_one_div_of_le (Real.exp_pos _) _)
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by norm_num)
    rw [←Real.exp_nat_mul,show (2:ℕ)*(9/2:ℝ)=((9:ℕ):ℝ)*(1:ℝ) by norm_num,Real.exp_nat_mul (n:=9)]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤11/4) 9]
  obtain ⟨hsl,hAs⟩ := v.compact_inner_mass_floor (by omega) ha hA ζ hζ
  change 1-a^2≤s at hsl
  change 99/1000≤a*s at hAs
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/20 := by
    let ω := (∑ j, |‖z j‖-1|)/((m:ℝ)+1)
    have hdev := v.six_deviation_gt_from300 (by omega) (by linarith : a≤6) ζ hζ
    change a*s/4<ω at hdev
    have hω : 99/4000≤ω := by linarith only [hdev,hAs]
    have harg : -((m:ℝ)+1)*ω^2/2≤ -7 := by
      have h := mul_le_mul (by linarith only [hmR] : (30000:ℝ)≤(m:ℝ)+1)
        (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/4000) hω 2) (by norm_num) (by positivity)
      nlinarith only [h]
    have hrad := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖) (fun _ => norm_nonneg _) v.total
    push_cast at hrad
    change (∏ j, ‖z j‖)^2 ≤ Real.exp (-((m:ℝ)+1)*ω^2/2) at hrad
    have hh := hrad.trans (Real.exp_le_exp.mpr harg)
    rw [Real.exp_neg,←one_div] at hh
    have hm' := hh.trans (one_div_le_one_div_of_le (by norm_num : 0<(400:ℝ))
      (le_trans (by norm_num) (exp_lower_quadratic_after_nat 7 (by norm_num : (7:ℝ)≤7))))
    have h := (sq_le_sq₀ (Finset.prod_nonneg (s:=Finset.univ) fun j _ => norm_nonneg (z j)) (by norm_num : 0≤(1/20:ℝ))).mp (by linarith only [hm'])
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod,
      Complex.ofReal_zero,zero_sub,norm_neg] using h
  have hnecess := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1≤‖originProduct q a 1‖+1/20+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hnecess
  have cell (C A : ℝ) (hC : 0≤C) (hc : a≤C*(3*(1-a)^2))
      (hprice : (∫ t in (0:ℝ)..1,Y*t*Real.exp (-(9/2)*t^2-Y*t*(1-t)*(1/6-C*t)))≤A)
      (hcst : A≤(9/10)*(1-a)) : False := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      ((by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => a^2*(t*directMajorant q a t))).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun t : ℝ => (1-a)⁻¹*(Y*t*Real.exp (-(9/2)*t^2-Y*t*(1-t)*(1/6-C*t))))).intervalIntegrable _ _)
      (fun t ht => by
        have hb := direct_majorant_log_interpolation hm0 q hq hp.le (by linarith) ht.1 ht.2 hc hC hlog
          (p:=1/6) (by change a*s/6≤_ at hμ; change _*a*s≤_; linarith only [hμ])
        change a^2*directMajorant q a t ≤ Y/(1-a)*Real.exp (-(9/2)*t^2-Y*t*(1-t)*(1/6-C*t)) at hb
        rw [div_eq_mul_inv] at hb
        nlinarith only [mul_le_mul_of_nonneg_left hb ht.1])
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
    have hz := inv_nonneg.mpr (by linarith : 0≤1-a)
    have h1 := h.trans (mul_le_mul_of_nonneg_left hprice hz)
    have h2 : (1-a)⁻¹*A ≤ 9/10 := by
      rw [mul_comm,←div_eq_mul_inv,div_le_iff₀ (by linarith : 0<1-a)]
      exact hcst
    linarith only [hnecess,hprod,h1.trans h2]
  by_cases ha14 : a≤7/50
  · have hY : 297≤Y := by
      have hh : 99/10000 ≤ a^2*s := by nlinarith only [mul_le_mul ha hAs (by norm_num) hp.le]
      dsimp only [Y]; nlinarith only [mul_le_mul hmR hh (by norm_num) hmp.le]
    apply cell (1/15) (74/100) (by norm_num)
      (by nlinarith only [ha14,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤43/50) (by linarith : 43/50≤1-a) 2]) _ (by linarith only [ha14])
    apply le_trans (compact_interpolation_price hY (C:=1/15) (l:=1/10) (r:=1/40) (d:=17/500)
      (N:=1400) (A₁:=34/100) (A₂:=5/100) (A₃:=35/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)) (by norm_num)
    apply le_trans _ (exp_lower_quadratic_after_nat 7 (by norm_num : (7:ℝ)≤1/40*297))
    norm_num
  · have hsl' : 24/25≤s := by nlinarith only [hsl,pow_le_pow_left₀ hp.le hA 2]
    have hY : 560≤Y := by
      have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/50) (le_of_not_ge ha14) 2) hsl' (by norm_num) (sq_nonneg _)
      dsimp only [Y]; nlinarith only [mul_le_mul hmR hh (by norm_num) hmp.le]
    apply cell (5/48) (71/100) (by norm_num)
      (by nlinarith only [hA,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) (by linarith : 4/5≤1-a) 2]) _ (by linarith only [hA])
    apply le_trans (compact_interpolation_price hY (C:=5/48) (l:=47/500) (r:=1/50) (d:=3/125)
      (N:=40000) (A₁:=21/100) (A₂:=1/100) (A₃:=49/100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num)) (by norm_num)
    apply le_trans _ (exp_lower_quadratic_after_nat 11 (by norm_num : (11:ℝ)≤1/50*560))
    norm_num

end Borcea
