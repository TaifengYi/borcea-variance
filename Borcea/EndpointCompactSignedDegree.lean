import Borcea.EndpointCompactSignedSplit
import Borcea.EndpointCompactWideMoments

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- A fixed physical split in the narrow positive-drift window. The
signed product supplies the initial bound and the radial budget bounds
the deleted product on the rest of the ray. -/
theorem EndpointViolation.compact_signed_window_150000 {m : ℕ} (hm : 150000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let b := min a (1/4)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (150000:ℝ)≤m := by exact_mod_cast hm
  have hw : 0≤W := Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
  obtain ⟨hj,_,hWfloor⟩ := v.compact_hundredth_moments hm0 ha ha6 ζ hζ (hhi.trans (by norm_num))
  change (∑j,(q j).im^2)≤23/100*W at hj
  change (m:ℝ)≤17/2*W at hWfloor
  have hW : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor
    rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs : 0<s := lt_of_lt_of_le (by positivity) hsf
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 : s≤1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hAs : 1/13≤a*s := by
    have h : (1+a)^2≤13*a := by
      by_cases hh : a≤1
      · nlinarith only [ha,mul_le_mul_of_nonneg_left hh hp.le]
      · nlinarith only [le_of_not_ge hh,mul_le_mul_of_nonneg_left ha6 hp.le]
    nlinarith only [hF,mul_le_mul_of_nonneg_right h hs.le]
  change 1/300≤R/(m:ℝ) at hlo
  change R/(m:ℝ)≤1/100 at hhi
  rw [le_div_iff₀ hmp] at hlo
  rw [div_le_iff₀ hmp] at hhi
  have hR : 0<R := lt_of_lt_of_le (by positivity) hlo
  have hsize : 5/3*W≤R^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤(1/300:ℝ)*(m:ℝ)) hlo 2
    nlinarith only [hh,hW,mul_le_mul_of_nonneg_left hs1 hmp.le,
      mul_le_mul_of_nonneg_right hmR hmp.le]
  have hb : 1/10≤b := le_min ha (by norm_num)
  have hb0 : 0≤b := (by norm_num : (0:ℝ)≤1/10).trans hb
  have hba : b≤a := min_le_left _ _
  have hb1 : b≤1/4 := min_le_right _ _
  have hscale : 14/5*R≤b*W := by
    rcases le_total a (1/4:ℝ) with hl | hl
    · rw [show b=a from min_eq_left hl]
      have hf := pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤5/4) 2
      have hs0 : 1≤2*s := by nlinarith only [hF,mul_le_mul_of_nonneg_right hf hs.le,hs.le]
      nlinarith only [hhi,hW,mul_le_mul_of_nonneg_left hs0 hmp.le,mul_le_mul_of_nonneg_right ha hw]
    · rw [show b=1/4 from min_eq_right hl]; linarith only [hhi,hWfloor]
  have hcst : 343≤W*b^2 := by
    rcases le_total a (1/4:ℝ) with hl | hl
    · have hF' := pow_le_pow_left₀ (show 0≤1+a by linarith) (by linarith only [hl] : 1+a≤5/4) 2
      have hs0 : 1≤2*s := by nlinarith only [hF,mul_le_mul_of_nonneg_right hF' hs.le,hs.le]
      nlinarith only [mul_le_mul_of_nonneg_left hs0 hmp.le,hW,hmR,
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) hb 2) hw]
    · rw [show b=1/4 from min_eq_right hl]
      linarith only [hWfloor,hmR]
  have hshort := compact_signed_short_integral q hq hb0 hb1 (W:=W) rfl (R:=R) rfl
    (by linarith only [hj,hw]) hR
  have hfirst : (4/3)*W/R^2≤4/5 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith only [hsize])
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
    (show (∫u in b..a,u*(W*3*Real.exp (-u^2*W/49))) ≤ (7/6)*(63/380) by
      have e : (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/49))) =
          (fun u : ℝ => (7/6)*(u*((6/7*W)*3*Real.exp (-u^2*(6/7*W)/42)))) := by
        funext u
        ring_nf
      rw [e,intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (compact_late_gaussian (by linarith only [hcst] : 6≤(6/7*W)*b^2/42)) (by norm_num))
  have hω : 48≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have h := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) (by linarith only [hAs] : 1/52≤a*s/4) 2) (sq_nonneg _) (by norm_num)
    nlinarith only [h,sq_nonneg (a*s/4)]
  have hmed := endpoint_median_shift_exp_strong (by omega : 0<m+1) z v.total v.median
    (ε:=0) le_rfl (by norm_num) (show 0≤a*s/4 by positivity)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hdev)
  have hmed' := hmed.trans ((Real.exp_le_exp.mpr (by nlinarith only [hω] :
    ((m+1:ℕ):ℝ)*(2*(0:ℝ)^2-(a*s/4)^2/8)≤ -6)).trans compact_exp_neg_six)
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/380 := by
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hmed'
  have hyp := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1≤‖originProduct q a 1‖+1/380+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hyp
  rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hyp
  linarith only [hshort,hfirst,htail,hP,hyp]

theorem EndpointViolation.compact_signed_window_450000 {m : ℕ} (hm : 450000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/110)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  exact v.compact_signed_window_150000 (by omega) ζ hζ ha ha6 hlo (hhi.trans (by norm_num)) hdev

end Borcea
