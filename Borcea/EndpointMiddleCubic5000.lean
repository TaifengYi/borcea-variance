import Borcea.EndpointMiddleCubic25000

namespace Borcea
open Set MeasureTheory BorceaVariance

private theorem curved_short {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {R W h : ℝ} (hh : 0≤h) (hu : h≤1/4) (hw : 0<W)
    (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=R) (hr : 50/3≤R)
    (hJ : (∑j,(q j).im^2)≤23/100*W) :
    (∫u in (0:ℝ)..h,u^2*directMajorant q u 1) ≤ 88/1000 := by
  let d := R-2
  let w := 4/5*Real.sqrt W
  have dpos : 0<d := by dsimp [d]; linarith
  have wpos : 0<w := by dsimp [w]; positivity
  have w2 : w^2=16/25*W := by dsimp [w]; rw [mul_pow,Real.sq_sqrt hw.le]; ring
  have comp (u : ℝ) (hu' : u∈Icc 0 h) : directMajorant q u 1 ≤
      (11/4*W)*Real.exp (-(d+w)*u) := by
    have ep := middle_signed_curved_majorant q hq hu'.1 (hu'.2.trans hu) hW hR hJ
      (k:=4/25) (by linarith only [hu'.2.trans hu])
    have t : -(R-2)*u-4/25*W*u^2≤1+(-(d+w)*u) := by
      dsimp [d]
      nlinarith only [sq_nonneg (1-w*u/2),congrArg (fun x : ℝ => x*u^2) w2]
    have H := ep.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr t) hw.le)
    rw [Real.exp_add] at H
    nlinarith only [H,mul_le_mul_of_nonneg_right (show Real.exp 1≤11/4 by linarith only [Real.exp_one_lt_d9])
      (mul_nonneg hw.le (Real.exp_nonneg (-(d+w)*u)))]
  have H := intervalIntegral.integral_mono_on (μ:=volume) hh
    ((by unfold directMajorant; fun_prop : Continuous (fun u : ℝ=>u^2*directMajorant q u 1)).intervalIntegrable 0 h)
    ((by fun_prop : Continuous (fun u : ℝ=>u^2*((11/4*W)*Real.exp (-(d+w)*u)))).intervalIntegrable 0 h)
    (fun u hu'=>mul_le_mul_of_nonneg_left (comp u hu') (sq_nonneg u))
  apply H.trans
  simp_rw [show ∀u:ℝ,u^2*((11/4*W)*Real.exp (-(d+w)*u))=(11/4*W)*(u^2*Real.exp (-(d+w)*u)) by intro u; ring]
  rw [intervalIntegral.integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (adjoint_cubic_integral_exp (add_pos dpos wpos) hh) (by positivity)).trans
  rw [←mul_div_assoc,div_le_iff₀ (pow_pos (add_pos dpos wpos) _)]
  have am := mul_nonneg (sq_nonneg (w-2*d)) (show 0≤w+d/4 by positivity)
  have dd : 44/3≤d := by dsimp [d]; linarith only [hr]
  nlinarith only [am,mul_le_mul_of_nonneg_right dd (sq_nonneg w),
    congrArg (fun x : ℝ => d*x) w2,w2,hw]

private theorem mass_exp {W K : ℝ} (h : 588≤W) (hk : 0<K) (hk' : K≤588) :
    W*Real.exp (-(W/K))≤588*Real.exp (-(588/K)) := by
  have hn : 0≤(W-588)/K := div_nonneg (by linarith) hk.le
  have e := Real.add_one_le_exp ((W-588)/K)
  have hscale : W≤588*Real.exp ((W-588)/K) := by
    have t := mul_le_mul_of_nonneg_right hk' hn
    have id : K*((W-588)/K)=W-588 := by field_simp
    linarith only [t,id,mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤588)]
  have hh := mul_le_mul_of_nonneg_right hscale (Real.exp_nonneg (-(W/K)))
  rwa [mul_assoc,←Real.exp_add,show (W-588)/K+ -(W/K)= -(588/K) by ring] at hh

private theorem cubic_outer_point {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {W R u : ℝ} (hw : 588≤W) (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=R)
    (hr : R≤17/200*W) (hu : 1/2≤u) (h6 : u≤6) (hg : ∑j,‖1-(u:ℂ)*q j‖≤m) :
    u^2*directMajorant q u 1 ≤ 2/1000 := by
  have hw0 : 0<W := by linarith
  have h0 : 0≤u := by linarith
  by_cases h : u≤3/4
  · have hp := reciprocal_segment_decay q hq h0 hg
    rw [hW,hR] at hp
    have ed : W/22≤(u^2*W-2*u*R)/(2*(1+u)) := by
      rw [le_div_iff₀ (by positivity)]
      have g := mul_nonneg (sub_nonneg.mpr hu) (show 0≤u+1/2-17/100 by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left g hw0.le,mul_le_mul_of_nonneg_left hr h0,mul_le_mul_of_nonneg_left h hw0.le]
    have e := hp.trans (Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg ed))
    have H := adjoint_deleted_three_quarters q hq h0 h
    rw [hW] at H
    have H' := H.trans (mul_le_mul_of_nonneg_left e (show 0≤4*W by positivity))
    have md := mass_exp (K:=22) hw (by norm_num) (by norm_num)
    have ee : 588*Real.exp (-(588/22:ℝ))≤1/10000 := by
      rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      have z := exp_lower_quadratic_after_nat (x:=588/22) 20 (by norm_num)
      norm_num at z; linarith
    nlinarith only [mul_le_mul_of_nonneg_left H' (sq_nonneg u),md,ee,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (mul_nonneg hw0.le (Real.exp_nonneg (-(W/22))))]
  · have hd := compact_deleted_decay q hq h0 h6 hg
    rw [hW,hR] at hd
    have ed : W/33≤(u^2*W-2*u*R)/14 := by
      have g := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (show 0≤u+3/4-17/100 by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left g hw0.le,mul_le_mul_of_nonneg_left hr h0,hw0]
    have H := hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by simpa only [neg_div] using neg_le_neg ed)) (by positivity))
    have md := mass_exp (K:=33) hw (by norm_num) (by norm_num)
    have ee : 588*Real.exp (-(588/33:ℝ)) ≤ 1/55000 := by
      rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      have z := exp_lower_quadratic_after_nat (x:=588/33) 17 (by norm_num)
      norm_num at z; linarith
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg u),md,ee,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h6 2) (mul_nonneg hw0.le (Real.exp_nonneg (-(W/33))))]

private theorem cubic_middle_point {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {W R u : ℝ} (hw : 0<W) (hW : ∑j,‖q j‖^2=W) (hR : ∑j,(q j).re=R)
    (hQ : 54/100*W≤(∑j,q j^2).re) (hu : 1/4≤u) (hh : u≤1/2)
    (hg : ∑j,‖1-(u:ℂ)*q j‖≤m) :
    u^2*directMajorant q u 1 ≤ (1/3)*(u*(W*3*Real.exp (-u^2*W/6))) := by
  have h0 : 0≤u := by linarith
  have hp : ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-u^2*W/6) := by
    by_cases h : R≤u*W/4
    · have H := reciprocal_segment_decay q hq h0 hg
      rw [hW,hR] at H
      apply H.trans (Real.exp_le_exp.mpr ?_)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_left h h0,
        mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg u) hw.le)]
    · let s : Multiset ℂ := List.ofFn q
      have hs (z : ℂ) (hz : z∈s) : ‖z‖≤1 := by
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show z∈List.ofFn q from hz); exact hq j
      have H := (finite_gaussian_product_bound s hs h0 (by linarith : u<1)).2
      have Hs : s.sum.re=R := by simp [s,List.sum_ofFn,Complex.re_sum,hR]
      have Hq : (s.map (fun q => q^2)).sum=∑j,q j^2 := by simp [s,List.map_ofFn,List.sum_ofFn,Function.comp_def]
      have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simpa [s,List.map_ofFn,List.sum_ofFn,Function.comp_def] using hW
      have Hb : (s.map (fun q=>1-(u:ℂ)*q)).prod=∏j,(1-(u:ℂ)*q j) := by simp [s,List.prod_ofFn,List.map_ofFn,Function.comp_def]
      try dsimp only at H
      rw [Hs,Hq,Hw,Hb] at H
      apply H.trans (Real.exp_le_exp.mpr ?_)
      have hc : u/(3*(1-u))≤1/3 := (div_le_iff₀ (by positivity [show 0<1-u by linarith])).mpr (by linarith)
      have sc : W*u^3/(3*(1-u))=W*u^2*(u/(3*(1-u))) := by ring
      rw [sc]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) h0,
        mul_le_mul_of_nonneg_right hQ (sq_nonneg u),mul_le_mul_of_nonneg_left hc (mul_nonneg hw.le (sq_nonneg u)),
        mul_nonneg (sq_nonneg u) hw.le]
  have hd := adjoint_deleted_half q hq h0 hh
  rw [hW] at hd
  have H := hd.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg u),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh h0) (mul_nonneg hw.le (Real.exp_nonneg (-u^2*W/6)))]

theorem EndpointViolation.cubic_adjoint_integral_5000 {m : ℕ} (hm : 5000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) (hstat : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      let R := ∑j,(q j).re
      (m:ℝ)≤17/2*W ∧ W≤m ∧ (m:ℝ)/300≤R ∧ R≤(m:ℝ)/100 ∧
        (∑j,(q j).im^2)≤23/100*W) :
    (∫u in (0:ℝ)..a,u^2*directMajorant (reciprocalFamily a ζ) u 1) ≤ 11/100 := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  obtain ⟨hmW,_,hRl,hRu,hJ⟩ := hstat
  change (m:ℝ)≤17/2*W at hmW
  change (m:ℝ)/300≤R at hRl
  change R≤(m:ℝ)/100 at hRu
  have hmR : (5000:ℝ)≤m := by exact_mod_cast hm
  have hw : 588≤W := by linarith only [hmR,hmW]
  have hw0 : 0<W := by linarith only [hw]
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have H := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using H.le)
  have hQC := (v.gaussian_reciprocal_moments (by omega) ζ hζ).2.2.2.2.1
  change (∑j,q j^2).re=W-2*(∑j,(q j).im^2) at hQC
  change (∑j,(q j).im^2)≤23/100*W at hJ
  let b := min a (1/4)
  let c := min a (1/2)
  let D (u : ℝ) := u^2*directMajorant q u 1
  have cont : Continuous D := by dsimp [D,directMajorant]; fun_prop
  have b0 : 0≤b := le_min v.radius_pos.le (by norm_num)
  have early : (∫u in (0:ℝ)..b,D u)≤88/1000 := curved_short q hq b0 (min_le_right _ _)
      hw0 rfl rfl (by linarith only [hmR,hRl]) hJ
  have mid : (∫u in b..c,D u)≤8/1000 := by
    rcases le_total a (1/4) with h|h
    · have h' : a≤1/2 := by linarith
      norm_num [b,c,min_eq_left h,min_eq_left h']
    have B : b=1/4 := min_eq_right h
    have bc : b≤c := min_le_min_left _ (by norm_num)
    have hh u (hu : u∈Icc b c) := cubic_middle_point q hq hw0 (W:=W) (R:=R) rfl rfl
      (by linarith only [hJ,hQC]) (B ▸ hu.1) (hu.2.trans (min_le_right _ _))
      (v.segment_factor_budget (by omega) ζ hζ (b0.trans hu.1) (hu.2.trans (min_le_left _ _)))
    have H := intervalIntegral.integral_mono_on (μ:=volume) bc (cont.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ=>(1/3)*(u*(W*3*Real.exp (-u^2*W/6))))).intervalIntegrable _ _) hh
    apply H.trans
    rw [intervalIntegral.integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (middle_gaussian_tail_integral (W:=W) (b:=b) (a:=c) (by norm_num : (0:ℝ)<6)) (by norm_num : (0:ℝ)≤1/3)).trans
    rw [B]
    have x : 375≤Real.exp ((1/4:ℝ)^2*W/6) := by
      have e := exp_lower_quadratic_after_nat (x:=6) 6 (by norm_num)
      exact (by norm_num at e; linarith : (375:ℝ)≤Real.exp 6).trans (Real.exp_le_exp.mpr (by linarith only [hw]))
    rw [show -(1/4:ℝ)^2*W/6= -((1/4:ℝ)^2*W/6) by ring,Real.exp_neg]
    have H' := inv_anti₀ (by norm_num : (0:ℝ)<375) x
    linarith only [H']
  have late : (∫u in c..a,D u)≤12/1000 := by
    rcases le_total a (1/2) with h|h
    · norm_num [c,min_eq_left h]
    have C : c=1/2 := min_eq_right h
    have H := intervalIntegral.integral_mono_on (μ:=volume) (min_le_left a (1/2)) (cont.intervalIntegrable c a)
      intervalIntegrable_const (fun u hu=>cubic_outer_point q hq hw (W:=W) (R:=R) rfl rfl
        (by linarith only [hmW,hRu]) (C ▸ hu.1) (hu.2.trans ha6)
        (v.segment_factor_budget (by omega) ζ hζ (by linarith only [hu.1,C]) hu.2))
    apply H.trans; simp only [intervalIntegral.integral_const,smul_eq_mul]; rw [min_eq_right h]; linarith only [ha6]
  have e := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cont.intervalIntegrable 0 b) (cont.intervalIntegrable b c)
  have l := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cont.intervalIntegrable 0 c) (cont.intervalIntegrable c a)
  change (∫u in (0:ℝ)..a,D u)≤_
  linarith only [early,mid,late,e,l]

end Borcea
