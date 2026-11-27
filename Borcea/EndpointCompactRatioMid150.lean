import Borcea.EndpointCompactSharpRatio
import Borcea.EndpointBridgeLogExclusion

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem sharp_ratio_gaussian_tail {W b a D : ℝ} (hD : 0<D) (hDu : D≤112) (hb : 7*D≤W*b^2) :
    (∫ u in b..a,u*(W*3*Real.exp (-u^2*W/D))) ≤ 168/1000 := by
  let F (t : ℝ) := -(3*D/2)*Real.exp (-t^2*W/D)
  have dF (t : ℝ) : HasDerivAt F (t*(W*3*Real.exp (-t^2*W/D))) t := by
    have h := (((((hasDerivAt_id t).pow 2).neg.mul_const W).div_const D).exp).const_mul (-(3*D/2))
    convert h using 1 <;> first | rfl | (dsimp [F]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
    ((by fun_prop : Continuous (fun t : ℝ => t*(W*3*Real.exp (-t^2*W/D)))).intervalIntegrable _ _)]
  have hE : 1000≤Real.exp (7:ℝ) := (by norm_num : (1000:ℝ)≤(27/10)^7).trans (compact_exp_nat_floor 7)
  have he := (Real.exp_le_exp.mpr (show -b^2*W/D≤-7 by rw [div_le_iff₀ hD]; nlinarith only [hb])).trans
    (show Real.exp (-(7:ℝ))≤1/1000 by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) hE)
  dsimp only [F]
  nlinarith only [mul_le_mul hDu he (Real.exp_pos _).le (by norm_num : 0≤(112:ℝ)),mul_nonneg hD.le (Real.exp_pos (-a^2*W/D)).le]

private theorem compact_mid_case {m : ℕ} (hm : 30000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/5≤a) (ha6 : a≤6)
    {k B U D G A₁ A₂ N H : ℝ} (hk : 0<k) (hk1 : k≤1/4) (hb0 : 3/5≤B) (hb1 : B≤1)
    (hcell : (k≤1/5 ∧ B≤4/5) ∨ a≤1/2)
    (_hU : 0≤U) (hD : 0<D) (hDu : D≤112) (hDgap : 2*D*U≤(D-14)*B) (hDlo : 14≤D)
    (hDw : 7*D≤1080*B^2 ∨ (1/2≤a ∧ 7*D≤3300*B^2)) (hG0 : 1/200≤G) (hGC : 2*G*(1-k)=(1-B)*k^2)
    (hA1 : 4≤30000*(k/7)^2*A₁) (hA1p : 0≤A₁) (hA2p : 0<A₂)
    (hN : 0<N) (hNH : N≤Real.exp H) (hH : H≤29999*G*(36/1000))
    (hNs : 2≤A₂*k^2*(4/9)*N) (hNm : 2≤A₂*k^2*(1/49)*40000)
    (hendcost : (1/380)+1/50+A₁+A₂+(168/1000)<1)
    (hlo : k*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤U*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let d := k*a*s
  let r := k*a
  let b := B*a
  let W := (m:ℝ)*s
  let Y := a^2*W
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (30000:ℝ)≤m := by exact_mod_cast hm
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
  have hBp : 0<B := by linarith
  have hb : 0<b := by dsimp [b]; positivity
  have hba : b≤a := mul_le_of_le_one_left hp.le (by linarith)
  obtain ⟨hAs,hmass,_⟩ := v.compact_outer_mass_floor (by omega) ha ha6 ζ hζ
  change 1/7≤a*s at hAs
  change 36/1000≤a^2*s at hmass
  have hfirst : 4/((m:ℝ)*d^2)≤A₁ := by
    have hd1 : k/7≤d := by dsimp only [d]; nlinarith only [mul_le_mul_of_nonneg_left hAs hk.le]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hA1,mul_le_mul_of_nonneg_right (mul_le_mul hmR (pow_le_pow_left₀ (by positivity : 0≤k/7) hd1 2)
      (sq_nonneg _) (by norm_num)) hA1p]
  have mass (l k : ℝ) (hl : 0≤l) (hlk : l≤a) (hk : 0≤k) (hratio : 1+l≤k*l) (hk1 : 1≤k) :
      1≤k^2*(a^2*s) := by
    have h : 1+a≤k*a := by nlinarith only [hratio,mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hlk)]
    nlinarith only [hF,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0≤1+a) h 2) hs.le]
  have hY : 1080≤Y := by
    dsimp only [Y,W]
    nlinarith only [mul_le_mul hmR hmass (by norm_num) hmp.le]
  have hEnd : factorMean q a 1≤1 := by simpa only [factorMean,Complex.ofReal_one,mul_one,div_le_one hmp,q] using
    (show (∑j, ‖1-(a:ℂ)*q j‖)≤m from v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  have hrs : r*s=d := rfl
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
  have hrd : r*d≤1 := by
    have hh : r≤3/2 := (mul_le_mul hk1 ha6 hp.le (by norm_num)).trans_eq (by ring)
    have hh' : d≤1/2 := by dsimp only [d]; nlinarith only [mul_le_mul hk1 hAs2 (mul_nonneg hp.le hs.le) (by norm_num)]
    nlinarith only [mul_le_mul hh hh' hd.le (by norm_num)]
  have hbd : b*d/2≤1 := by
    have hh' : d≤1/2 := by dsimp only [d]; nlinarith only [mul_le_mul hk1 hAs2 (mul_nonneg hp.le hs.le) (by norm_num)]
    rcases hcell with ⟨hk2,hB2⟩ | hlow
    · have hh : b≤24/5 := (mul_le_mul hB2 ha6 hp.le (by norm_num)).trans_eq (by ring)
      have hh' : d≤2/5 := by dsimp only [d]; nlinarith only [mul_le_mul hk2 hAs2 (mul_nonneg hp.le hs.le) (by norm_num)]
      nlinarith only [mul_le_mul hh hh' hd.le (by norm_num)]
    · nlinarith only [mul_le_mul (hba.trans hlow) hh' hd.le (by norm_num)]
  have hrl : r≤a/4 := by dsimp only [r]; linarith only [mul_le_mul_of_nonneg_right hk1 hp.le]
  have hbl : 3/5*a≤b := mul_le_mul_of_nonneg_right hb0 hp.le
  have hi := compact_sloped_integral_general (by omega : 2≤m) q hq hp hb hba hd hr hs hrs rfl
    (by linarith) (by linarith) hrd (A:=a-r) le_rfl (by linarith) hbd hlo hEnd
  let g := G*a^2*s
  have hG : (a-b)*r*d/(2*(a-r))=g := by
    rw [div_eq_iff (by linarith : 2*(a-r)≠0)]
    dsimp only [r,d,b,g]
    linear_combination -(a^3*s)*hGC
  have hA : 2*a*(a-r)*s/d^2≤2/(k^2*s) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hd) (by positivity)]
    dsimp only [d,r]; nlinarith only [mul_nonneg (mul_nonneg (pow_nonneg hk.le 3) (sq_nonneg a)) (sq_nonneg s)]
  dsimp only at hi
  rw [hG,compact_rescale_majorant] at hi
  have hGp : 0≤G := (by norm_num : (0:ℝ)≤1/200).trans hG0
  have hg : 0≤g := by dsimp only [g]; positivity
  have hkpos : 0≤1-g := by
    have h := compact_moment_chord_general hm0 q hd hr hrd hrs.le (sub_nonneg.mpr hba)
      (by rw [sub_sub_cancel]; linarith) (by linarith) (A:=a-r) le_rfl hlo hEnd
    rw [sub_sub_cancel,hG] at h
    exact (factorMean_nonneg q b 1).trans h.2
  have hterm : (2*a*(a-r)*s/d^2)*(1-g)^(m-1)≤A₂ := by
    have e (T L : ℝ) (hT : 0<T) (hTL : T≤Real.exp L) (hH : L≤((m-1:ℕ):ℝ)*g) (hsN : 2≤A₂*(k^2*s)*T) :
        (2*a*(a-r)*s/d^2)*(1-g)^(m-1)≤A₂ := by
      have hp' := compact_pow_le_reciprocal hg (by linarith only [hkpos]) hT hTL hH
      have h := mul_le_mul hA hp' (pow_nonneg hkpos _) (by positivity)
      exact h.trans (by rw [one_div,←div_eq_mul_inv,div_le_iff₀ hT,div_le_iff₀ (by positivity)]; nlinarith only [hsN])
    have hmm : (29999:ℝ)≤((m-1:ℕ):ℝ) := by exact_mod_cast (show 29999≤m-1 by omega)
    by_cases hsmall : a≤1/2
    · refine e N H hN hNH ?_ ?_
      · dsimp only [g]; nlinarith only [hH,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmm (mul_nonneg (sq_nonneg a) hs.le)) hGp,
          mul_le_mul_of_nonneg_right hmass hGp]
      · have hsl : 4/9≤s := by
          have h := pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤3/2) 2
          nlinarith only [hF,mul_le_mul_of_nonneg_right h hs.le]
        nlinarith only [hNs,mul_le_mul_of_nonneg_left hsl (mul_nonneg (mul_nonneg hA2p.le (sq_nonneg k)) hN.le)]
    · have hh := mass (1/2) 3 (by norm_num) (le_of_not_ge hsmall) (by norm_num) (by norm_num) (by norm_num)
      refine e 40000 11 (by norm_num) ((by norm_num : (40000:ℝ)≤(27/10)^11).trans (compact_exp_nat_floor 11)) ?_ ?_
      · dsimp only [g]; nlinarith only [hh,mul_le_mul hG0 (mul_le_mul_of_nonneg_right hmm (mul_nonneg (sq_nonneg a) hs.le)) (by positivity) hGp,
          mul_le_mul_of_nonneg_right hmm (mul_nonneg (sq_nonneg a) hs.le)]
      · have hf1 := pow_le_pow_left₀ (by linarith : 0≤1+a) (by linarith : 1+a≤7) 2
        have hsl : 1/49≤s := by nlinarith only [hF,mul_le_mul_of_nonneg_right hf1 hs.le]
        nlinarith only [hNm,mul_le_mul_of_nonneg_left hsl (mul_nonneg hA2p.le (sq_nonneg k))]
  have hR : (∑j,(q j).re)≤U*a*W := by
    change (∑j,(q j).re)/(m:ℝ)≤U*a*s at hhi
    rw [div_le_iff₀ hmp] at hhi
    dsimp only [W]; linarith only [hhi]
  have hdec (u : ℝ) (hbu : b≤u) : 14*u^2*W≤D*(u^2*W-2*u*(∑j,(q j).re)) := by
    have hu : 0≤u := hb.le.trans hbu
    change B*a≤u at hbu
    have h1 := mul_le_mul_of_nonneg_right hDgap (mul_nonneg (mul_nonneg hp.le hu) hw)
    have h2 := mul_le_mul_of_nonneg_right hbu (mul_nonneg (sub_nonneg.mpr hDlo) (mul_nonneg hu hw))
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hR (mul_nonneg hD.le hu)]
  have he := middle_segment_decay q hq hp.le ha6 (v.segment_factor_budget hm0 ζ hζ hp.le le_rfl)
  rw [hW] at he
  have hP : ‖originProduct q a 1‖≤1/380 := by
    change ‖∏j,(1-(a:ℂ)*(1:ℝ)*q j)‖≤_
    simp only [Complex.ofReal_one,mul_one]
    apply (he.trans (Real.exp_le_exp.mpr _)).trans compact_exp_neg_six
    have h' := hdec a hba
    change 1080≤a^2*W at hY
    by_contra! hh
    have hr' : a^2*W-2*a*(∑j,(q j).re)≤96 := by linarith only [hh]
    nlinarith only [h',hY,mul_le_mul_of_nonneg_left hr' hD.le,hDu]
  have ht (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1≤u*(W*3*Real.exp (-u^2*W/D)) := by
    have hu0 := hb.le.trans hu.1
    have he' := compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    rw [hW] at he'
    exact mul_le_mul_of_nonneg_left (he'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [le_div_iff₀ hD]; nlinarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/D)))).intervalIntegrable _ _) ht).trans
    (sharp_ratio_gaussian_tail hD hDu (by
      rcases hDw with hscale | ⟨ha2,hscale⟩
      · dsimp only [b,Y] at *
        nlinarith only [hscale,mul_le_mul_of_nonneg_left hY (sq_nonneg B)]
      · have hm2 := mass (1/2) 3 (by norm_num) ha2 (by norm_num) (by norm_num) (by norm_num)
        have hY2 : 3300≤Y := by
          dsimp only [Y,W]
          nlinarith only [hmR,mul_le_mul_of_nonneg_left hm2 hmp.le]
        dsimp only [b,Y] at *
        nlinarith only [hscale,mul_le_mul_of_nonneg_left hY2 (sq_nonneg B)]))
  have hω : 32≤((m+1:ℕ):ℝ)*(a*s/4)^2 := by
    push_cast
    have hωpos : 1/28≤a*s/4 := by linarith only [hAs]
    have he' := mul_le_mul hmR (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/28) hωpos 2) (sq_nonneg _) (by norm_num)
    nlinarith only [he',sq_nonneg (a*s/4)]
  have hmed := endpoint_median_shift_exp_strong (by omega : 0<m+1) z v.total v.median (ε:=0) le_rfl (by norm_num)
    (show 0≤a*s/4 by positivity) (by simpa only [Nat.cast_add,Nat.cast_one] using hdev)
  have hexp : Real.exp (-(4:ℝ))≤1/50 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (50:ℝ)≤(27/10)^4).trans (compact_exp_nat_floor 4))
  have hM : ‖(rootPoly z).eval ((a-a:ℝ):ℂ)‖≤1/50 := by
    have h := hmed.trans ((Real.exp_le_exp.mpr (show ((m+1:ℕ):ℝ)*(2*(0:ℝ)^2-(a*s/4)^2/8)≤ -4 by nlinarith only [hω])).trans hexp)
    simpa only [sub_self,rootPoly,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_prod] using h
  have hyp := v.shifted_primitive_exact hm0 ζ hζ hp.le hM
  change 1≤‖originProduct q a 1‖+1/50+a^2*(∫ t in (0:ℝ)..1,t*directMajorant q a t) at hyp
  rw [compact_rescale_majorant,←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hyp
  linarith only [hyp,hP,htail,hi,hfirst,hterm,hendcost]

theorem EndpointViolation.compact_ratio_middle_30000 {m : ℕ} (hm : 30000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  by_cases ha2 : a≤1/5
  · exact v.inner_positive_drift_30000 hm ha ha2 ζ hζ hlo
  have ha' := le_of_not_ge ha2
  by_cases h : (mean (reciprocalFamily a ζ)).re≤1/5*a*secondMoment (reciprocalFamily a ζ)
  · apply compact_mid_case hm v ζ hζ ha' ha6 (k:=1/6) (B:=3/5) (U:=1/5) (D:=42) (G:=1/150)
      (A₁:=24/100) (A₂:=20/100) (N:=1000) (H:=7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨by norm_num,by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1000:ℝ)≤(27/10)^7).trans (compact_exp_nat_floor 7)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hlo]) h hdev
  by_cases hsmall : a≤1/2
  · by_cases h2 : (mean (reciprocalFamily a ζ)).re≤7/25*a*secondMoment (reciprocalFamily a ζ)
    · apply compact_mid_case hm v ζ hζ ha' ha6 (k:=1/5) (B:=18/25) (U:=7/25) (D:=63) (G:=7/1000)
        (A₁:=17/100) (A₂:=15/100) (N:=1000) (H:=7)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨by norm_num,by norm_num⟩)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        ((by norm_num : (1000:ℝ)≤(27/10)^7).trans (compact_exp_nat_floor 7)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge h) h2 hdev
    · apply compact_mid_case hm v ζ hζ ha' ha6 (k:=1/4) (B:=17/20) (U:=7/20) (D:=80) (G:=1/160)
        (A₁:=11/100) (A₂:=14/100) (N:=700) (H:=67/10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr hsmall)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (calc (700:ℝ) ≤ (27/10)^(6:ℕ)*(1+(67/10-(6:ℕ))+(67/10-(6:ℕ))^2/2) := by norm_num
             _ ≤ Real.exp (67/10) := exp_lower_quadratic_after_nat 6 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by nlinarith only [le_of_not_ge h2,mul_nonneg v.radius_pos.le (QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ))]) hhi hdev
  · apply compact_mid_case hm v ζ hζ ha' ha6 (k:=1/5) (B:=4/5) (U:=7/20) (D:=112) (G:=1/200)
      (A₁:=17/100) (A₂:=58/100) (N:=200) (H:=107/20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ⟨by norm_num,by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨le_of_not_ge hsmall,by norm_num⟩)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (calc (200:ℝ) ≤ (27/10)^(5:ℕ)*(1+(107/20-(5:ℕ))+(107/20-(5:ℕ))^2/2) := by norm_num
           _ ≤ Real.exp (107/20) := exp_lower_quadratic_after_nat 5 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge h) hhi hdev

theorem EndpointViolation.compact_ratio_middle_90000 {m : ℕ} (hm : 90000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  exact v.compact_ratio_middle_30000 (by omega) ζ hζ ha ha6 hlo hhi hdev

theorem EndpointViolation.compact_ratio_middle_150000 {m : ℕ} (hm : 150000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤(7/20)*a*secondMoment (reciprocalFamily a ζ))
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4 ≤ (∑ j, |‖z j‖-1|)/((m:ℝ)+1)) : False := by
  exact v.compact_ratio_middle_90000 (by omega) ζ hζ ha ha6 hlo hhi hdev

end Borcea
