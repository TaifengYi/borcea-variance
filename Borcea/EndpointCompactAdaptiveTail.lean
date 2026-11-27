import Borcea.EndpointCompactWideTail

namespace Borcea
open Set MeasureTheory BorceaVariance
open scoped Interval

theorem reciprocal_product_decay_window (s : Multiset ℂ) (hs : ∀q∈s,‖q‖≤1)
    {F H : ℝ} (hh0 : 0<H) (hh1 : H<1) (hM : 0≤s.sum.re)
    (hdec : (F+H/(3*(1-H)))*(s.map (fun q => ‖q‖^2)).sum ≤
      (s.map (fun q => q^2)).sum.re/2+s.sum.re/H)
    {u : ℝ} (hu : 0≤u) (hh : u≤H) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖≤Real.exp (-F*u^2*(s.map (fun q => ‖q‖^2)).sum) := by
  let W := (s.map (fun q => ‖q‖^2)).sum
  let Q := (s.map (fun q => q^2)).sum
  let A := -(u:ℂ)*s.sum-(u:ℂ)^2/2*Q
  have hW : 0 ≤ W := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  obtain ⟨e,he,he'⟩ := gaussian_product_exponent s hu hh hh1 hs
  rw [he,Complex.norm_exp,Real.exp_le_exp]
  change (A+e).re≤-F*u^2*W
  have hdr : A.re = -u*s.sum.re-u^2/2*Q.re := by
    dsimp only [A]
    rw [← Complex.ofReal_neg,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_div]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Complex.add_re,hdr]
  change ‖e‖ ≤ u^3/(3*(1-H))*W at he'
  change (F+H/(3*(1-H)))*W≤Q.re/2+s.sum.re/H at hdec
  have hden : 0<3*(1-H) := by linarith
  have hA : u^2*(s.sum.re/H)≤u*s.sum.re := by
    rw [←mul_div_assoc,div_le_iff₀ hh0]
    nlinarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hu hM)]
  have hB : u^3/(3*(1-H))*W≤u^2*(H/(3*(1-H)))*W := by
    apply mul_le_mul_of_nonneg_right _ hW
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right hden]
    nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg u)]
  nlinarith only [Complex.re_le_norm e,he',hA,hB,mul_le_mul_of_nonneg_left hdec (sq_nonneg u)]

/-- The quadratic majorant integrated outward from its left endpoint. -/
theorem gaussian_shape_tail {W c h a V : ℝ} (hW : 0<W) (hc : 0<c) (hh : 0<h)
    (ha : h≤a) (hV : V≤W) (B : ℝ→ℂ) (hb : ∀u∈Ioc h a,‖B u‖≤Real.exp (-c*u^2*W)) :
    V*‖∫u in h..a,B u‖≤ Real.exp (-c*h^2*W)/(2*c*h) := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) ha
    (Filter.Eventually.of_forall (fun u hu => hb u hu))
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-c*u^2*W))).intervalIntegrable _ _)
  have hl := endpoint_gaussian_linear_tail (show 0<4*c*W by positivity) hh ha
  simp_rw [show ∀u : ℝ, -u^2*(4*c*W)/4= -c*u^2*W by intro u; ring] at hl
  have h := mul_le_mul hV (hi.trans hl) (norm_nonneg _) hW.le
  apply h.trans
  apply le_of_eq
  field_simp
  <;> ring

private theorem exp_decay_nat {X : ℝ} {k N : ℕ} (h : (k:ℝ)≤X)
    (hc : (N:ℝ)≤(27/10:ℝ)^k) (hn : 0<N) : Real.exp (-X)≤1/(N:ℝ) := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply hc.trans
  calc (27/10:ℝ)^k ≤ (Real.exp 1)^k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
       _ = Real.exp ((k:ℝ)*1) := (Real.exp_nat_mul _ _).symm
       _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [h])

private theorem adaptive_weighted_exp {W X D V : ℝ} (hW : X≤W) (hX : D≤X) (hD : 0<D)
    (hV : 0≤V) {k N : ℕ} (hN : X≤V*N) (hk : (k:ℝ)≤X/D) (hpow : (N:ℝ)≤(27/10:ℝ)^k) :
    W*Real.exp (-W/D)≤V := by
  have hd : 0≤(W-X)/D := div_nonneg (sub_nonneg.mpr hW) hD.le
  have h0 : (N:ℝ)≤Real.exp (X/D) := by
    calc _ ≤ (27/10:ℝ)^k := hpow
         _ ≤ (Real.exp 1)^k := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = Real.exp ((k:ℝ)*1) := (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hk])
  have he := mul_le_mul h0 (Real.add_one_le_exp ((W-X)/D)) (by linarith only [hd] : 0≤(W-X)/D+1) (Real.exp_pos _).le
  rw [←Real.exp_add,show X/D+(W-X)/D=W/D by ring] at he
  have h := mul_le_mul_of_nonneg_left he hV
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hmul : X*((W-X)/D)≥W-X := by
    change W-X≤X*((W-X)/D)
    rw [←mul_div_assoc,le_div_iff₀ hD]
    nlinarith only [mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hW)]
  nlinarith only [h,hN,hmul,mul_le_mul_of_nonneg_right hN hd]


private theorem adaptive_outer_segment {m : ℕ} (q : Fin m→ℂ) {W : ℝ} (hW : 1000≤W)
    (Q M : ℂ) (hq : ∀j,‖q j‖≤1) (hM : 0≤M.re)
    (hWq : W=∑j,‖q j‖^2) (hQq : Q=∑j,q j^2) (hMq : M=∑j,q j)
    (hQ : Q.re=W-2*(∑j,(q j).im^2)) (hJ : (∑j,(q j).im^2)≤23/100*W)
    (hA : (∑j,(q j).im^2)≤7*M.re) {V : ℝ} (hV : V≤54/100*W) :
    V*‖∫u in (9/50:ℝ)..(2/5), ∏j, (1-(u:ℂ)*q j)‖≤
      if 4000≤W then 1/100 else 120/1000 := by
  let s : Multiset ℂ := List.ofFn q
  have hs (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    exact hq j
  have Hs : s.sum=M := by simp [s,hMq,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,hWq,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,hQq,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have h0 : 0≤W := by linarith only [hW]
  have hbound (u : ℝ) (hu : u∈Ι (9/50:ℝ) (2/5:ℝ)) :
       ‖∏j, (1-(u:ℂ)*q j)‖ ≤ Real.exp (-W/140) := by
    rw [uIoc_of_le (by norm_num : (9/50:ℝ)≤2/5)] at hu
    have hu0 : 0≤u := by linarith only [hu.1]
    have decay {H F : ℝ} (hh : 0<H) (hh1 : H<1) (huH : u≤H)
        (hdec : (F+H/(3*(1-H)))*W≤Q.re/2+M.re/H)
        (hsize : 1/140 ≤ F*u^2) : ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-W/140) := by
      have h := reciprocal_product_decay_window s hs hh hh1 (Hs ▸ hM)
        (by rw [Hw,Hq,Hs]; exact hdec) hu0 huH
      have hh' : ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-F*u^2*W) := by
        simpa [s,←hWq,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def] using h
      exact hh'.trans (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hsize h0]))
    by_cases hl : u≤3/10
    · refine decay (H:=3/10) (F:=23/100) (by norm_num) (by norm_num) hl ?_ ?_
      · norm_num; linarith only [hA,hQ,hJ,hM,h0]
      · nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/50) hu.1.le 2]
    · refine decay (H:=2/5) (F:=12/100) (by norm_num) (by norm_num) hu.2 ?_ ?_
      · norm_num; linarith only [hA,hQ,hJ,hM,h0]
      · nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/10) (le_of_not_ge hl) 2]
  have hraw := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2/5-9/50)] at hraw
  have h := mul_le_mul hV hraw (norm_nonneg _) (by positivity)
  split_ifs with hh
  · have he := adaptive_weighted_exp (X:=4000) (D:=140) (V:=1/20) (N:=80000) (k:=12) hh
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith only [h,he]
  · have he := adaptive_weighted_exp (X:=1000) (D:=140) (V:=1) (N:=1000) (k:=7) hW
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith only [h,he]

theorem EndpointViolation.compact_adaptive_physical_tail {m : ℕ} (hm : 8500≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hal : 1/10≤a) (ha : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑j,‖q j‖^2
      1000≤W ∧ (∑j,q j).re≤85/1000*W ∧ (∑j,(q j).im^2)≤23/100*W ∧
      Real.sqrt W+‖∑j,q j‖≤54/100*W) :
    let q := reciprocalFamily a ζ
    let W := ∑j,‖q j‖^2
    (Real.sqrt W+‖∑j,q j‖)*‖∫u in (9/50:ℝ)..a,∏j,(1-(u:ℂ)*q j)‖≤
      if 4000≤W then 2/100 else 26/100 := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let V := Real.sqrt W+‖M‖
  obtain ⟨hw,hd,hJ,hV⟩ := stats
  change 1000≤W at hw
  change M.re≤85/1000*W at hd
  change (∑j,(q j).im^2)≤23/100*W at hJ
  change V≤54/100*W at hV
  have hW : 0≤W := by linarith only [hw]
  have hmR : (8500:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<m := by omega
  obtain ⟨_,hWm,_,hAng,hQr,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change (m:ℝ)≤(1+a)^2*W at hWm
  change a*(∑j,(q j).im^2)≤2*(1+a)*M.re at hAng
  change Q.re=W-2*(∑j,(q j).im^2) at hQr
  have hQ : 54/100*W≤Q.re := by linarith only [hQr,hJ]
  have hqn (j : Fin m) : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hh.le)
  let s : Multiset ℂ := List.ofFn q
  have hs (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    exact hqn j
  have Hs : s.sum=M := by simp [s,M,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,W,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,Q,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  have hM : 0≤M.re := (v.gaussian_reciprocal_moments hm0 ζ hζ).2.2.1
  change V*‖∫u in (9/50:ℝ)..a,B u‖≤ if 4000≤W then 2/100 else 26/100
  by_cases hbig : 2/5≤a
  · have hA : (∑j,(q j).im^2)≤7*M.re := by
      by_contra! hnot
      nlinarith only [mul_lt_mul_of_pos_left hnot v.radius_pos,
        mul_le_mul_of_nonneg_right hbig hM,hAng]
    have hnear := adaptive_outer_segment q hw Q M hqn hM rfl rfl rfl hQr hJ hA hV
    have htail := gaussian_shape_tail (W:=W) (c:=7/200) (h:=2/5) (V:=W) (by linarith only [hw])
      (by norm_num) (by norm_num) hbig le_rfl B (fun u hu => by
        have hu0 : 0≤u := by linarith only [hu.1]
        have hh := middle_segment_decay q hqn hu0 (hu.2.trans ha) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
        apply hh.trans (Real.exp_le_exp.mpr _)
        rw [show ∑ j,(q j).re=M.re by exact (Complex.re_sum _ _).symm]
        change -(u^2*W-2*u*M.re)/16≤-(7/200)*u^2*W
        nlinarith only [mul_le_mul_of_nonneg_left hd hu0,mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu.1.le hu0) hW,mul_nonneg hu0 hW])
    rw [show -(7/200:ℝ)*(2/5)^2*W = -(7/200*(2/5)^2*W) by ring,
      show 2*(7/200:ℝ)*(2/5)=7/250 by norm_num] at htail
    have hcB : Continuous B := by dsimp [B]; fun_prop
    have hid := intervalIntegral.integral_add_adjacent_intervals (hcB.intervalIntegrable (9/50) (2/5) (μ:=volume))
      (hcB.intervalIntegrable (2/5) a)
    have htri := norm_add_le (∫u in (9/50:ℝ)..(2/5),B u) (∫u in (2/5:ℝ)..a,B u)
    rw [hid] at htri
    have hv : 0≤V := by dsimp [V]; positivity
    have hsplit := mul_le_mul_of_nonneg_left htri hv
    change V*‖∫u in (9/50:ℝ)..(2/5),B u‖≤_ at hnear
    have hx := mul_le_mul_of_nonneg_right hV (norm_nonneg (∫u in (2/5:ℝ)..a,B u))
    split_ifs at hnear ⊢ with hh
    · have he := exp_decay_nat (X:=7/200*(2/5)^2*W) (k:=12) (N:=10000) (by linarith only [hh]) (by norm_num) (by norm_num)
      nlinarith only [hsplit,hnear,hx,htail,he]
    · have he := exp_decay_nat (X:=7/200*(2/5)^2*W) (k:=5) (N:=140) (by linarith only [hw]) (by norm_num) (by norm_num)
      nlinarith only [hsplit,hnear,hx,htail,he]
  · have ha4 := le_of_not_ge hbig
    have hW4 : 4300≤W := by
      have h2 := pow_le_pow_left₀ (show 0≤1+a by linarith only [hal]) (show 1+a≤7/5 by linarith only [ha4]) 2
      nlinarith only [hWm,mul_le_mul_of_nonneg_right h2 hW,hmR]
    rw [if_pos (by linarith only [hW4])]
    by_cases hab : a≤9/50
    · have hW6 : 6000≤W := by
        have h2 := pow_le_pow_left₀ (show 0≤1+a by linarith only [hal]) (show 1+a≤59/50 by linarith only [hab]) 2
        nlinarith only [hWm,mul_le_mul_of_nonneg_right h2 hW,hmR]
      have he := adaptive_weighted_exp (X:=6000) (D:=550) (V:=3/10) (N:=20000) (k:=10) hW6
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb (u : ℝ) (hu : u∈Ι (9/50:ℝ) a) : ‖B u‖≤Real.exp (-W/550) := by
        rw [uIoc_of_ge hab] at hu
        have hx := compact_wide_fifth_decay s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ)
          (v.radius_pos.le.trans hu.1.le) (by linarith only [hu.2])
        have hh : ‖B u‖≤Real.exp (-(185/1000)*u^2*W) := by
          simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hx
        apply hh.trans (Real.exp_le_exp.mpr _)
        nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) (hal.trans hu.1.le) 2) hW,hW]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [abs_of_nonpos (by linarith only [hab] : a-9/50≤0)] at hi
      have hlen : -(a-9/50)≤8/100 := by linarith only [hal]
      have h' := mul_le_mul hV (hi.trans (mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le)) (norm_nonneg _) (by positivity)
      nlinarith only [h',he]
    · have ha18 := le_of_not_ge hab
      have he := adaptive_weighted_exp (X:=4300) (D:=260) (V:=1/10) (N:=43000) (k:=11) hW4
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hb (u : ℝ) (hu : u∈Ι (9/50:ℝ) a) : ‖B u‖≤Real.exp (-W/260) := by
        rw [uIoc_of_le ha18] at hu
        have hu0 : 0≤u := by linarith only [hu.1]
        by_cases hl : u≤3/10
        · have hx := compact_wide_third_decay s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ) hu0 hl
          have hh : ‖B u‖≤Real.exp (-(12/100)*u^2*W) := by
            simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hx
          apply hh.trans (Real.exp_le_exp.mpr _)
          nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/50) hu.1.le 2) hW,hW]
        · have hx := reciprocal_product_decay_window s hs (by norm_num : (0:ℝ)<2/5) (by norm_num) (Hs ▸ hM)
            (F:=45/1000) (by rw [Hs,Hw,Hq]; norm_num; linarith only [hM,hQ,hW]) hu0 (hu.2.trans ha4)
          have hh : ‖B u‖≤Real.exp (-(45/1000)*u^2*W) := by
            simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hx
          apply hh.trans (Real.exp_le_exp.mpr _)
          nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/10) (le_of_not_ge hl) 2) hW,hW]
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      rw [abs_of_nonneg (by linarith only [ha18] : 0≤a-9/50)] at hi
      have hlen : a-9/50≤22/100 := by linarith only [ha4]
      have h' := mul_le_mul hV (hi.trans (mul_le_mul_of_nonneg_left hlen (Real.exp_pos _).le)) (norm_nonneg _) (by positivity)
      nlinarith only [h',he]


/-- The Gaussian tail starts beyond eight units of linear-exponential
decay even at reciprocal mass one thousand. -/
theorem compact_gaussian_tail_from_thousand (M Q : ℂ) {W V : ℝ}
    (hw : 1000≤W) (hM : 0≤M.re) (hQ : (54/100)*W≤Q.re) (hV : V≤W) :
    V*‖∫u : ℝ in Ioi (9/50:ℝ),Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤1/100 := by
  let h : ℝ := 9/50
  let d := W/22
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  have hw0 : 0<W := by linarith only [hw]
  have hd : 0<d := by dsimp [d]; positivity
  have he (u : ℝ) (hu : u∈Ioi h) : ‖F u‖≤Real.exp (-d*u) := by
    have hU : 9/50≤u := hu.le
    have h0 : 0≤u := by linarith only [hU]
    dsimp only [F,d]
    rw [Complex.norm_exp,←Complex.ofReal_neg,Real.exp_le_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg h0 hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU h0) hw0.le,mul_nonneg h0 hw0.le]
  have hi := MeasureTheory.norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) h)
    (ae_restrict_of_forall_mem measurableSet_Ioi he)
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hd),neg_div_neg_eq] at hi
  have hdexp : Real.exp (-d*h)≤1/2600 := by
    rw [neg_mul]
    exact exp_decay_nat (N:=2600) (k:=8) (by dsimp [d,h]; linarith only [hw]) (by norm_num) (by norm_num)
  change V*‖∫u in Ioi h,F u‖≤1/100
  apply (mul_le_mul hV hi (norm_nonneg _) hw0.le).trans
  rw [←mul_div_assoc,div_le_iff₀ hd]
  dsimp [d]
  nlinarith only [mul_le_mul_of_nonneg_left hdexp hw0.le,hw]


end Borcea
