import Borcea.EndpointMiddleSignedIntegral
import Borcea.EndpointLowSignedCertificates

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- A signed initial interval and the quadratic tail of the physical primitive
exclude positive drift when the normalized linear trace is sufficiently large. -/
theorem EndpointViolation.middle_signed_contradiction_392 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) {b : ℝ} (hb0 : 0≤b) (hba : b≤a)
    (hscale : 14/5*(∑ j,(reciprocalFamily a ζ j).re)≤b*∑ j,‖reciprocalFamily a ζ j‖^2)
    (hcst : 392≤(∑ j,‖reciprocalFamily a ζ j‖^2)*b^2)
    (hω : 32≤((m:ℝ)+1)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hshort : (∫u in (0:ℝ)..b, u*directMajorant (reciprocalFamily a ζ) u 1)≤23/25) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let W := ∑ j,‖q j‖^2
  let R := ∑ j,(q j).re
  have hm0 : 0<m := by omega
  have hp := v.radius_pos
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at hh
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ hh.le)
  change 14/5*R≤b*W at hscale
  change 392≤W*b^2 at hcst
  change 32≤((m:ℝ)+1)*(a*s/4)^2 at hω
  change (∫u in (0:ℝ)..b, u*directMajorant q u 1)≤23/25 at hshort
  have hdec (u : ℝ) (hu : b≤u) : 2/7*(u^2*W) ≤ u^2*W-2*u*R := by
    have he := hscale.trans (mul_le_mul_of_nonneg_right hu hw)
    nlinarith only [mul_le_mul_of_nonneg_left he (hb0.trans hu)]
  have he := middle_segment_decay q hq hp.le ha6 (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hP : ‖originProduct q a 1‖≤1/380 := by
    change ‖∏j,(1-(a:ℂ)*(1:ℝ)*q j)‖≤_
    simp only [Complex.ofReal_one,mul_one]
    change _≤Real.exp (-(a^2*W-2*a*R)/16) at he
    apply (he.trans (Real.exp_le_exp.mpr _)).trans compact_exp_neg_six
    nlinarith only [hcst,hdec a hba,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba 2) hw]
  have hlate (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1 ≤ u*(W*3*Real.exp (-u^2*W/49)) := by
    have hu0 := hb0.trans hu.1
    have h := compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    change _≤W*3*Real.exp (-(u^2*W-2*u*R)/14) at h
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/49)))).intervalIntegrable _ _) hlate).trans
    (middle_gaussian_tail_integral (by norm_num : (0:ℝ)<49))
  have hexp : Real.exp (-b^2*W/49) ≤ 1/2700 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 8
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    rw [show -b^2*W/49=-(b^2*W/49) by ring,Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by linarith only [h] : 2700≤Real.exp 8).trans (Real.exp_le_exp.mpr (by linarith only [hcst]))
  have hdev := (v.six_deviation_gt_from300 hm ha6 ζ hζ).le
  have hmed := endpoint_median_shift_exp_strong (by omega : 0<m+1) z v.total v.median
    (ε:=0) le_rfl (by norm_num) (show 0≤a*s/4 by positivity)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hdev)
  have hE : Real.exp (-(4:ℝ)) ≤ 1/25 := by
    rw [Real.exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10) (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 4
    rw [←Real.exp_nat_mul] at h; norm_num at h; linarith only [h]
  push_cast at hmed
  have hmed' := hmed.trans ((Real.exp_le_exp.mpr (by nlinarith only [hω] :
    ((m:ℝ)+1)*(2*(0:ℝ)^2-(a*s/4)^2/8)≤ -4)).trans hE)
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/25 := by
    simpa only [sub_self,Complex.ofReal_zero,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hmed'
  have hyp := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1≤‖originProduct q a 1‖+1/25+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hyp
  rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hyp
  linarith only [hshort,htail,hexp,hP,hyp]

theorem EndpointViolation.middle_signed_contradiction {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) {b : ℝ} (hb0 : 0≤b) (hba : b≤a)
    (hscale : 14/5*(∑ j,(reciprocalFamily a ζ j).re)≤b*∑ j,‖reciprocalFamily a ζ j‖^2)
    (hcst : 441≤(∑ j,‖reciprocalFamily a ζ j‖^2)*b^2)
    (hω : 32≤((m:ℝ)+1)*(a*secondMoment (reciprocalFamily a ζ)/4)^2)
    (hshort : (∫u in (0:ℝ)..b, u*directMajorant (reciprocalFamily a ζ) u 1)≤23/25) : False :=
  v.middle_signed_contradiction_392 hm ζ hζ ha6 hb0 hba hscale (by linarith only [hcst]) hω hshort

theorem EndpointViolation.middle_deviation_size_75000 {m : ℕ} (hm : 75000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) :
    32 ≤ ((m:ℝ)+1)*(a*secondMoment (reciprocalFamily a ζ)/4)^2 := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  have hp := v.radius_pos
  have hmR : (75000:ℝ)≤m := by exact_mod_cast hm
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hAs : 10/121≤a*s := by
    have h : 10*(1+a)^2≤121*a := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (show 0≤10-a by linarith only [ha6])]
    nlinarith only [hF,mul_le_mul_of_nonneg_right h hs.le]
  have h := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/242)
    (by linarith only [hAs] : 5/242≤a*s/4) 2) (sq_nonneg _) (by norm_num)
  change 32 ≤ ((m:ℝ)+1)*(a*s/4)^2
  nlinarith only [h,sq_nonneg (a*s/4)]

theorem EndpointViolation.middle_deviation_size_100000 {m : ℕ} (hm : 100000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) :
    32 ≤ ((m:ℝ)+1)*(a*secondMoment (reciprocalFamily a ζ)/4)^2 :=
  v.middle_deviation_size_75000 (by omega) ζ hζ ha ha6

end Borcea
