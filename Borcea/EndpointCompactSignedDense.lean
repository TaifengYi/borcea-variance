import Borcea.EndpointCompactSignedSplit
import Borcea.EndpointCompactWideMoments

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- A fixed physical split in the narrow positive-drift window. The
signed product supplies the initial bound and the radial budget bounds
the deleted product on the rest of the ray. -/
theorem EndpointViolation.compact_signed_dense_150000 {m : ℕ} (hm : 150000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/70)
    (hden : 1/2≤secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let b : ℝ := 1/10
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (150000:ℝ)≤m := by exact_mod_cast hm
  have hw : 0≤W := Finset.sum_nonneg (fun j _ => sq_nonneg ‖q j‖)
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
  change 1/100≤R/(m:ℝ) at hlo
  change R/(m:ℝ)≤1/70 at hhi
  rw [le_div_iff₀ hmp] at hlo
  rw [div_le_iff₀ hmp] at hhi
  have hR : 0<R := lt_of_lt_of_le (by positivity) hlo
  have hsize : 5*W≤R^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤(1/100:ℝ)*(m:ℝ)) hlo 2
    nlinarith only [hh,hW,mul_le_mul_of_nonneg_left hs1 hmp.le,
      mul_le_mul_of_nonneg_right hmR hmp.le]
  have hb : 1/10≤b := le_rfl
  have hb0 : 0≤b := by norm_num [b]
  have hba : b≤a := ha
  have hb1 : b≤1/4 := by norm_num [b]
  change 1/2≤s at hden
  have hfloor : (m:ℝ)≤2*W := by nlinarith only [hW,mul_le_mul_of_nonneg_left hden hmp.le]
  have hscale : 3*R≤b*W := by dsimp only [b]; linarith only [hhi,hfloor]
  have hcst : 288≤W*b^2 := by dsimp only [b]; linarith only [hfloor,hmR]
  have hJ : (∑j,(q j).im^2)≤(2/5)*W := by
    obtain ⟨_,_,_,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
    change a*(∑j,(q j).im^2) ≤ 2*(1+a)*(∑ j,q j).re at hj
    rw [Complex.re_sum] at hj
    change a*(∑j,(q j).im^2)≤2*(1+a)*R at hj
    apply (mul_le_mul_iff_right₀ hp).mp
    have hj' := hj.trans (mul_le_mul_of_nonneg_left hhi (by positivity))
    by_cases hsmall : a≤1/5
    · have hF' : (m:ℝ)≤(1+a)^2*W := by
        nlinarith only [hF,mul_le_mul_of_nonneg_left hF hmp.le,congrArg (fun x : ℝ => (1+a)^2*x) hW]
      have hpoly : (1+a)^3≤14*a := by
        have ha2 := pow_le_pow_left₀ hp.le hsmall 2
        nlinarith only [mul_le_mul_of_nonneg_left hsmall hp.le,mul_le_mul_of_nonneg_right ha2 hp.le,ha]
      nlinarith only [hj',mul_le_mul_of_nonneg_left hF' (show 0≤1+a by positivity),mul_le_mul_of_nonneg_right hpoly hw]
    · have hh : 2*(1+a)≤12*a := by linarith only [le_of_not_ge hsmall]
      nlinarith only [hj',mul_le_mul_of_nonneg_left hfloor (show 0≤1+a by positivity),
        mul_le_mul_of_nonneg_right hh hw]
  have hshort := compact_signed_short_integral_general q hq hb0 hb1 (W:=W) rfl (R:=R) rfl
    hJ (by norm_num [b]) hR
  have hfirst : (4/3)*W/R^2≤4/15 := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith only [hsize])
  have hdec (u : ℝ) (hu : b≤u) : u^2*W/3 ≤ u^2*W-2*u*R := by
    have he := hscale.trans (mul_le_mul_of_nonneg_right hu hw)
    nlinarith only [mul_le_mul_of_nonneg_left he (hb0.trans hu)]
  have he := middle_segment_decay q hq hp.le ha6 (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hP : ‖originProduct q a 1‖≤1/380 := by
    change ‖∏j,(1-(a:ℂ)*(1:ℝ)*q j)‖≤_
    simp only [Complex.ofReal_one,mul_one]
    change _≤Real.exp (-(a^2*W-2*a*R)/16) at he
    apply (he.trans (Real.exp_le_exp.mpr _)).trans compact_exp_neg_six
    nlinarith only [hcst,hdec a hba,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hba 2) hw]
  have hlate (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1 ≤ u*(W*3*Real.exp (-u^2*W/42)) := by
    have hu0 := hb0.trans hu.1
    have h := compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    change _≤W*3*Real.exp (-(u^2*W-2*u*R)/14) at h
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/42)))).intervalIntegrable _ _) hlate).trans
    (compact_late_gaussian ((le_div_iff₀ (by norm_num : (0:ℝ)<42)).mpr ((by norm_num : (6:ℝ)*42≤288).trans hcst)))
  have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have h := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) (by linarith only [hAs] : 1/52≤a*s/4) 2) (sq_nonneg _) (by norm_num)
    nlinarith only [h,sq_nonneg (a*s/4)]
  have hmed := endpoint_median_shift_half (by omega : 0<m+1) z v.total v.median (ε:=0) le_rfl (by norm_num)
    (show 0≤a*s/4 by positivity) (by simpa only [Nat.cast_add,Nat.cast_one] using hdev) (by simpa using (show 0≤a*s/4 by positivity)) hω
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/2 := by
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hmed
  have hyp := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1≤‖originProduct q a 1‖+1/2+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hyp
  rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hyp
  linarith only [hshort,hfirst,htail,hP,hyp]

end Borcea
