import Borcea.EndpointCompactRatioHigh

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem ratio_gaussian_tail {W b a : ℝ} (_hW : 0≤W) (hb : 1120≤W*b^2) :
    (∫ u in b..a,u*(W*3*Real.exp (-u^2*W/112))) ≤ 1/50 := by
  let F (t : ℝ) := -168*Real.exp (-t^2*W/112)
  have dF (t : ℝ) : HasDerivAt F (t*(W*3*Real.exp (-t^2*W/112))) t := by
    have h := (((((hasDerivAt_id t).pow 2).neg.mul_const W).div_const 112).exp).const_mul (-168)
    convert h using 1 <;> first | rfl | (dsimp [F]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
    ((by fun_prop : Continuous (fun t : ℝ => t*(W*3*Real.exp (-t^2*W/112)))).intervalIntegrable _ _)]
  have hE : 10000≤ Real.exp (10:ℝ) := (by norm_num : (10000:ℝ)≤(27/10)^10).trans (compact_exp_nat_floor 10)
  have he := (Real.exp_le_exp.mpr (show -b^2*W/112≤-10 by linarith only [hb])).trans
    (show Real.exp (-(10:ℝ))≤1/10000 by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) hE)
  dsimp only [F]
  linarith only [he,Real.exp_pos (-a^2*W/112)]

theorem EndpointViolation.compact_ratio_middle_320000 {m : ℕ} (hm : 320000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := a*s/6
  let r := a/6
  let b := (4/5)*a
  let W := (m:ℝ)*s
  let Y := a^2*W
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (320000:ℝ)≤m := by exact_mod_cast hm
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
  have hW : ∑j,‖q j‖^2=W := sum_sq_eq_card_mul_secondMoment hm0 q
  have hw : 0≤W := mul_nonneg hmp.le hs.le
  have hr : 0<r := by dsimp [r]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hba : b≤a := by dsimp [b]; linarith
  have hAs : 1/13≤a*s := by
    have h : (1+a)^2≤13*a := by
      by_cases hh : a≤1
      · nlinarith only [ha,mul_le_mul_of_nonneg_left hh hp.le]
      · nlinarith only [le_of_not_ge hh,mul_le_mul_of_nonneg_left ha6 hp.le]
    nlinarith only [hF,mul_le_mul_of_nonneg_right h hs.le]
  have hfirst : 4/((m:ℝ)*d^2)≤2/25 := by
    have hd1 : 1/78≤d := by dsimp only [d]; linarith only [hAs]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : 0≤(1/78:ℝ)) hd1 2) (sq_nonneg _) (by norm_num)]
  have mass (l k : ℝ) (hl : 0≤l) (hlk : l≤a) (hk : 0≤k) (hratio : 1+l≤k*l) (hk1 : 1≤k) :
      1≤k^2*(a^2*s) := by
    have h : 1+a≤k*a := by nlinarith only [hratio,mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hlk)]
    nlinarith only [hF,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0≤1+a) h 2) hs.le]
  have hmass := mass (1/10) 11 (by norm_num) ha (by norm_num) (by norm_num) (by norm_num)
  have hY : 2600≤Y := by
    dsimp only [Y,W]
    nlinarith only [mul_le_mul_of_nonneg_left hmass hmp.le,hmR]
  have hEnd : factorMean q a 1≤1 := by simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
    (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hrs : r*s=d := by dsimp only [r,d]; ring
  have hrd : r*d≤1 := by dsimp only [r,d]; nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg a),pow_le_pow_left₀ hp.le ha6 2]
  have hAs2 : a*s≤2 := by
    have he := v.segment_factor_budget hm0 ζ hζ hp.le le_rfl
    have hj (j : Fin m) : a*‖q j‖^2≤1+‖1-(a:ℂ)*q j‖ := by
      have htri := norm_sub_le (1:ℂ) (1-(a:ℂ)*q j)
      rw [sub_sub_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le] at htri
      exact (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left (hq j) (norm_nonneg (q j))] : ‖q j‖^2≤‖q j‖) hp.le).trans htri
    have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hj j)
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,hW] at ht
    change ∑ j, ‖1-(a:ℂ)*q j‖≤(m:ℝ) at he
    apply (mul_le_mul_iff_right₀ hmp).mp
    dsimp only [W] at ht; nlinarith only [ht,he]
  have hbd : b*d/2≤1 := by dsimp only [b,d]; nlinarith only [mul_le_mul_of_nonneg_left hAs2 hp.le,ha6]
  have hi := compact_sloped_integral (by omega : 2≤m) q hq hp hb hba hd hr hs hrs rfl
    (by dsimp only [r,b]; linarith) (by dsimp only [r]; linarith) hrd hbd hlo hEnd
  let g := a^2*s/360
  have hG : (a-b)*r*d/(2*a)=g := by dsimp only [b,r,d,g]; field_simp; ring
  have hA : 2*a^2*s/d^2=72/s := by dsimp only [d]; field_simp; ring
  dsimp only at hi
  rw [hG,hA,compact_rescale_majorant] at hi
  have hg : 0≤g := by dsimp only [g]; positivity
  have hg1 : g≤1 := by dsimp only [g]; nlinarith only [mul_le_mul_of_nonneg_left hs1 (sq_nonneg a),pow_le_pow_left₀ hp.le ha6 2]
  have hterm : (72/s)*(1-g)^(m-1)≤1/8 := by
    have e (N H : ℝ) (hN : 0<N) (hNH : N≤Real.exp H) (hH : H≤((m-1:ℕ):ℝ)*g) (hsN : 576≤s*N) :
        (72/s)*(1-g)^(m-1)≤1/8 := by
      have h := mul_le_mul_of_nonneg_left (compact_pow_le_reciprocal hg hg1 hN hNH hH) (by positivity : 0≤72/s)
      exact h.trans (by rw [one_div,←div_eq_mul_inv,div_le_iff₀ hN,div_le_iff₀ hs]; linarith)
    have hmm : (319999:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show 319999≤m-1 by omega)
    by_cases hsmall : a≤1/4
    · apply e 1000 7 (by norm_num) ((by norm_num : (1000:ℝ)≤(27/10)^7).trans (compact_exp_nat_floor 7))
      · dsimp only [g]; nlinarith only [mul_le_mul_of_nonneg_right hmm (mul_nonneg (sq_nonneg a) hs.le),hmass]
      · have hf1 := pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤5/4) 2
        nlinarith only [hF,mul_le_mul_of_nonneg_right hf1 hs.le]
    · have hh := mass (1/4) 5 (by norm_num) (le_of_not_ge hsmall) (by norm_num) (by norm_num) (by norm_num)
      apply e 40000 11 (by norm_num) ((by norm_num : (40000:ℝ)≤(27/10)^11).trans (compact_exp_nat_floor 11))
      · dsimp only [g]; nlinarith only [mul_le_mul_of_nonneg_right hmm (mul_nonneg (sq_nonneg a) hs.le),hh]
      · have hf1 := pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤7) 2
        nlinarith only [hF,mul_le_mul_of_nonneg_right hf1 hs.le]
  have hR : (∑j,(q j).re)≤(7/20)*a*W := by
    change (∑j,(q j).re)/(m:ℝ)≤(7/20)*a*s at hhi
    rw [div_le_iff₀ hmp] at hhi
    dsimp only [W]; linarith only [hhi]
  have hdec (u : ℝ) (hbu : b≤u) : u^2*W/8≤u^2*W-2*u*(∑j,(q j).re) := by
    have hu : 0≤u := hb.le.trans hbu
    have hA : (4/5)*a≤u := hbu
    nlinarith only [mul_le_mul_of_nonneg_right hA (mul_nonneg hu hw),mul_le_mul_of_nonneg_left hR hu]
  have he := middle_segment_decay q hq hp.le ha6 (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  rw [hW] at he
  have hP : ‖originProduct q a 1‖≤1/380 := by
    change ‖∏j,(1-(a:ℂ)*(1:ℝ)*q j)‖≤_
    simp only [Complex.ofReal_one,mul_one]
    exact (he.trans (Real.exp_le_exp.mpr (by change 2600≤a^2*W at hY; linarith only [hY,hdec a hba] : -(a^2*W-2*a*(∑j,(q j).re))/16≤-6))).trans compact_exp_neg_six
  have ht (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1≤u*(W*3*Real.exp (-u^2*W/112)) := by
    have hu0 := hb.le.trans hu.1
    have he' := compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    rw [hW] at he'
    exact mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/112)))).intervalIntegrable _ _) ht).trans
    (ratio_gaussian_tail hw (by dsimp only [b,Y] at *; nlinarith only [hY]))
  have hω (ω : ℝ) (hω : ω=a*s/4) : 32≤((m+1:ℕ):ℝ)*ω^2 := by
    push_cast
    have he' := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/52) (by linarith only [hAs,hω] : 1/52≤ω) 2) (sq_nonneg _) (by norm_num)
    nlinarith only [he',sq_nonneg ω]
  have hmed := endpoint_median_shift_half (by omega : 0<m+1) z v.total v.median (ε:=0) le_rfl (by norm_num)
    (show 0≤a*s/4 by positivity) (by simpa only [Nat.cast_add,Nat.cast_one] using hdev) (by simpa using (show 0≤a*s/4 by positivity)) (hω _ rfl)
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/2 := by
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using hmed
  have hyp := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1≤‖originProduct q a 1‖+1/2+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hyp
  rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hyp
  linarith only [hyp,hP,htail,hi,hfirst,hterm]

end Borcea
