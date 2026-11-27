import Borcea.EndpointMiddleAdjointBounds
import Borcea.EndpointMiddleScaledCore
import Borcea.EndpointCompactWideMoments
import Borcea.EndpointOuterLowDrift
import Borcea.EndpointReciprocalSharpDecay

namespace Borcea
open BorceaVariance MeasureTheory Set

theorem adjoint_deleted_half {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hh : u≤1/2) :
    directMajorant q u 1 ≤ 2*(∑j,‖q j‖^2)*‖∏j,(1-(u:ℂ)*q j)‖ := by
  let f j := ‖1-(u:ℂ)*q j‖
  have hf j : 1/2≤f j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at h
    change 1/2≤‖1-(u:ℂ)*q j‖
    linarith only [h,mul_le_of_le_one_right hu (hq j),hh]
  have hdel j : (∏k∈Finset.univ.erase j,f k)≤2*(∏k,f k) := by
    have low := mul_le_mul_of_nonneg_left (hf j)
      (Finset.prod_nonneg (s:=Finset.univ.erase j) (fun k _=>norm_nonneg (1-(u:ℂ)*q k)))
    have h := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ j)
    nlinarith only [low,h]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one,norm_prod]
  calc
    _ ≤ ∑j,‖q j‖^2*(2*∏k,f k) := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hdel j) (sq_nonneg _)
    _ = _ := by rw [←Finset.sum_mul]; dsimp [f]; ring

theorem adjoint_deleted_three_quarters {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hh : u≤3/4) :
    directMajorant q u 1 ≤ 4*(∑j,‖q j‖^2)*‖∏j,(1-(u:ℂ)*q j)‖ := by
  let f j := ‖1-(u:ℂ)*q j‖
  have hf j : 1/4≤f j := by
    have h := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at h
    change 1/4≤‖1-(u:ℂ)*q j‖
    linarith only [h,mul_le_of_le_one_right hu (hq j),hh]
  have hdel j : (∏k∈Finset.univ.erase j,f k)≤4*(∏k,f k) := by
    have low := mul_le_mul_of_nonneg_left (hf j)
      (Finset.prod_nonneg (s:=Finset.univ.erase j) (fun k _=>norm_nonneg (1-(u:ℂ)*q k)))
    have h := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ j)
    nlinarith only [low,h]
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one,norm_prod]
  calc
    _ ≤ ∑j,‖q j‖^2*(4*∏k,f k) := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hdel j) (sq_nonneg _)
    _ = _ := by rw [←Finset.sum_mul]; dsimp [f]; ring

private theorem absorb_exp {W K B : ℝ} {n : ℕ} (hw : 0<W) (hk : 0<K)
    (h : (n:ℝ)≤3*W/(4*K)) (cost : 4*K≤B*(27/10)^n) (hb : 0≤B) :
    W*Real.exp (-(W/K))≤B := by
  have hE := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
    (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) n
  rw [←Real.exp_nat_mul] at hE
  simp only [mul_one] at hE
  have e2 := hE.trans (Real.exp_le_exp.mpr h)
  have e1 := Real.add_one_le_exp (W/(4*K))
  have H : W/(4*K)≤Real.exp (W/(4*K)) := by linarith only [e1]
  have hh := mul_le_mul H e2 (by positivity) (Real.exp_nonneg _)
  rw [←Real.exp_add,show W/(4*K)+3*W/(4*K)=W/K by ring] at hh
  have hs := mul_le_mul_of_nonneg_left cost (show 0≤W/(4*K) by positivity)
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h4 : W/(4*K)*(4*K)=W := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hs,h4,mul_le_mul_of_nonneg_left hh hb]

theorem adjoint_cubic_integral_exp {R b : ℝ} (hr : 0<R) (hb : 0≤b) :
    (∫u in (0:ℝ)..b,u^2*Real.exp (-R*u)) ≤ 2/R^3 := by
  let F (t : ℝ) := -(R^2*t^2+2*R*t+2)/R^3*Real.exp (-R*t)
  have deriv (t : ℝ) : HasDerivAt F (t^2*Real.exp (-R*t)) t := by
    have H := ((((((hasDerivAt_id t).pow 2).const_mul (R^2)).add
      ((hasDerivAt_id t).const_mul (2*R))).add_const 2).neg.div_const (R^3)).mul
        (((hasDerivAt_id t).const_mul (-R)).exp)
    convert H using 1 <;> first | rfl | (dsimp [F]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>deriv t)
    ((by fun_prop : Continuous (fun t : ℝ=>t^2*Real.exp (-R*t))).intervalIntegrable _ _)]
  have hf : F b≤0 := by
    dsimp only [F]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith only [sq_nonneg (R*b+1)]) (by positivity)) (Real.exp_nonneg _)
  have h0 : F 0= -(2/R^3) := by simp [F,neg_div]
  linarith only [hf,h0]

/-- The cubic error of the Gaussian adjoint on the entire real segment.
Linear drift bounds the initial moment and the median bounds the remaining products. -/
theorem EndpointViolation.cubic_adjoint_integral_25000 {m : ℕ} (hm : 25000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) (hstat : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let R := ∑j,(q j).re
      (m:ℝ)≤17/2*W ∧ W≤m ∧ (m:ℝ)/300≤R ∧ R≤(m:ℝ)/100 ∧
        (∑j,(q j).im^2)≤23/100*W) :
    (∫u in (0:ℝ)..a,u^2*directMajorant (reciprocalFamily a ζ) u 1) ≤ 106/1000 := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  obtain ⟨hmW,hWm,hRl,hRu,hJ⟩ := hstat
  change (m:ℝ)≤17/2*W at hmW
  change W≤m at hWm
  change (m:ℝ)/300≤R at hRl
  change R≤(m:ℝ)/100 at hRu
  have hmR : (25000:ℝ)≤m := by exact_mod_cast hm
  have hw : 2900≤W := by linarith only [hmR,hmW]
  have hw0 : 0<W := by linarith only [hw]
  have hr : 0<R-2 := by linarith only [hmR,hRl]
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hh.le)
  let b := min a (1/4)
  have b0 : 0≤b := le_min v.radius_pos.le (by norm_num)
  have hc : Continuous (fun u : ℝ=>u^2*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have short : (∫u in (0:ℝ)..b,u^2*directMajorant q u 1) ≤ 1/10 := by
    have comp (u : ℝ) (hu : u∈Icc 0 b) := middle_signed_curved_majorant q hq hu.1
      (hu.2.trans (min_le_right _ _)) (W:=W) rfl (R:=R) rfl (C:=23/100) hJ (k:=0) (by linarith only [hu.2.trans (min_le_right _ _)])
    have H := intervalIntegral.integral_mono_on (μ:=volume) b0 (hc.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ=>u^2*(W*Real.exp (-(R-2)*u)))).intervalIntegrable 0 b)
      (fun u hu=>mul_le_mul_of_nonneg_left (by simpa using comp u hu) (sq_nonneg u))
    apply H.trans
    simp_rw [show ∀ u : ℝ, u^2*(W*Real.exp (-(R-2)*u))=W*(u^2*Real.exp (-(R-2)*u)) by intro u; ring]
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (adjoint_cubic_integral_exp hr b0) hw0.le).trans
    rw [←mul_div_assoc,div_le_iff₀ (pow_pos hr 3)]
    have hfr : (m:ℝ)/310≤R-2 := by linarith only [hmR,hRl]
    have e := pow_le_pow_left₀ (by positivity : 0≤(m:ℝ)/310) hfr 3
    have ms := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤25000) hmR 2
    nlinarith only [e,mul_le_mul_of_nonneg_left ms (Nat.cast_nonneg m),hWm]
  have tail : (∫u in b..a,u^2*directMajorant q u 1)≤6/1000 := by
    rcases le_total a (1/4) with h | h
    · norm_num [b,min_eq_left h]
    have ub : b=1/4 := min_eq_right h
    rw [ub]
    have point (u : ℝ) (hu : u∈Icc (1/4:ℝ) a) : u^2*directMajorant q u 1≤1/1000 := by
      have h0 : 0≤u := by linarith only [hu.1]
      have h6 := hu.2.trans ha6
      have hg := v.segment_factor_budget (by omega : 0<m) ζ hζ h0 hu.2
      have hRW : R≤17/200*W := by linarith only [hRu,hmW]
      by_cases um : u≤1/2
      · have hp := reciprocal_segment_decay q hq h0 hg
        have hd := adjoint_deleted_half q hq h0 um
        change ‖_‖≤Real.exp (-(u^2*W-2*u*R)/(2*(1+u))) at hp
        have ed : W/160≤(u^2*W-2*u*R)/(2*(1+u)) := by
          rw [le_div_iff₀ (by positivity)]
          have g := mul_nonneg (sub_nonneg.mpr hu.1) (show 0≤u+1/4-17/100 by linarith only [h0])
          nlinarith only [mul_le_mul_of_nonneg_left g hw0.le,mul_le_mul_of_nonneg_left hRW h0,
            mul_le_mul_of_nonneg_left um hw0.le]
        have ex := hp.trans (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg ed : -(u^2*W-2*u*R)/(2*(1+u)) ≤ -(W/160)))
        have e := absorb_exp (K:=160) (B:=1/500) (n:=13) hw0 (by norm_num) (by linarith only [hw]) (by norm_num) (by norm_num)
        have H := hd.trans (mul_le_mul_of_nonneg_left ex (show 0≤2*W by positivity))
        nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg u),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 um 2) (mul_nonneg hw0.le (Real.exp_nonneg (-(W/160)))),e]
      · have hp := compact_deleted_decay q hq h0 h6 hg
        change directMajorant q u 1≤ W*3*Real.exp (-(u^2*W-2*u*R)/14) at hp
        have ed : W/88≤(u^2*W-2*u*R)/14 := by
          have g := mul_nonneg (sub_nonneg.mpr (le_of_not_ge um)) (show 0≤u+1/2-17/100 by linarith only [h0])
          nlinarith only [mul_le_mul_of_nonneg_left g hw0.le,mul_le_mul_of_nonneg_left hRW h0,hw0]
        have ex := hp.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg ed :
          -(u^2*W-2*u*R)/14≤ -(W/88))) (by positivity))
        have e := absorb_exp (K:=88) (B:=1/1000000) (n:=23) hw0 (by norm_num) (by linarith only [hw]) (by norm_num) (by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_left ex (sq_nonneg u),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h6 2) (mul_nonneg hw0.le (Real.exp_nonneg (-(W/88)))),e]
    have H := intervalIntegral.integral_mono_on (μ:=volume) h (hc.intervalIntegrable _ _) intervalIntegrable_const point
    apply H.trans
    simp only [intervalIntegral.integral_const,smul_eq_mul]
    linarith only [ha6]
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)
  change (∫u in (0:ℝ)..a,u^2*directMajorant q u 1)≤_
  linarith only [h,short,tail]

end Borcea
