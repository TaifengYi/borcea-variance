import Borcea.EndpointCompactMomentFloor
import Borcea.EndpointFiniteGaussianWindow
import Borcea.EndpointCompactAdaptiveTail

namespace Borcea
open Set MeasureTheory BorceaVariance

/-- Bound the exponential at and above a natural number using a quadratic Taylor estimate. -/
theorem exp_lower_quadratic_after_nat {x : ℝ} (k : ℕ) (hx : (k:ℝ) ≤ x) :
    (27/10:ℝ)^k * (1+(x-k)+(x-k)^2/2) ≤ Real.exp x := by
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/10)
    (show (27/10:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) k)
    (Real.quadratic_le_exp_of_nonneg (sub_nonneg.mpr hx))
    (by nlinarith only [hx,sq_nonneg (x-k)] : 0≤1+(x-k)+(x-k)^2/2) (by positivity)
  rw [←Real.exp_nat_mul,←Real.exp_add] at h
  simpa only [mul_one,add_sub_cancel] using h

private theorem gaussian_tail {W : ℝ} (M Q : ℂ) (hW : 262≤W)
    (hM : 0≤M.re) (hQ : 85/100*W≤Q.re) (hV : Real.sqrt W+‖M‖≤3/10*W) :
    (Real.sqrt W+‖M‖)*‖∫u : ℝ in Ioi (9/50:ℝ),
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖≤6/100 := by
  have ht := finite_gaussian_far_bound M Q (h:=9/50) (by norm_num) hM (by linarith)
  have hE : 34≤Real.exp (18/5:ℝ) := by
    have h := exp_lower_quadratic_after_nat (x:=18/5) 3 (by norm_num)
    norm_num at h; linarith
  have he : Real.exp (-(9/50)*M.re-Q.re*(9/50)^2/2) ≤ 1/34 := by
    apply (Real.exp_le_exp.mpr (show -(9/50)*M.re-Q.re*(9/50)^2/2≤-(18/5) by linarith)).trans
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hE
  have hden : 0 < M.re+9/50*Q.re := by linarith
  have hh := mul_le_mul hV ht (norm_nonneg _) (by linarith : 0≤3/10*W)
  apply hh.trans
  rw [←mul_div_assoc,div_le_iff₀ hden]
  nlinarith only [mul_le_mul_of_nonneg_left he (by linarith : 0≤3/10*W),hM,hQ,hW]

/-- In every degree from 300, the compact subunit annulus excludes a
real reciprocal mean through one three-hundredth. -/
theorem EndpointViolation.subunit_low_drift_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/300) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let J := ∑j,(q j).im^2
  let V := Real.sqrt W+‖M‖
  let h : ℝ := 9/50
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  have hm0 : 0<m := by omega
  have hmR : 299≤(m:ℝ) := by exact_mod_cast hm
  have hmp : 0<(m:ℝ) := by linarith
  have hp := v.radius_pos
  obtain ⟨hWu,_,hX,hJ,hQr,hQn,hN⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWu
  change 0≤M.re at hX
  change a*J≤2*(1+a)*M.re at hJ
  change Q.re=W-2*J at hQr
  change ‖Q‖≤W at hQn
  change a*‖M‖^2≤2*(m:ℝ)*M.re at hN
  have hmX := hd
  change (∑j,(q j).re)/(m:ℝ)≤1/300 at hmX
  rw [←Complex.re_sum,div_le_iff₀ hmp] at hmX
  change M.re≤1/300*(m:ℝ) at hmX
  have hmW : (m:ℝ)≤114/100*W := v.compact_slack_floor hm0 ζ hζ (c:=94/100)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (by linarith) (by norm_num) hd
  have hw : 262≤W := by linarith only [hmR,hmW]
  have hWp : 0<W := by linarith
  have hmass : 9≤a^2*W := by
    have hcut := v.mass_gt_log_cut (by omega)
    rw [←hζ,v.mark_eq] at hcut
    have hrew (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
    simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
      dist_eq_norm,Nat.cast_add,Nat.cast_one,hrew] at hcut
    have hlog : 11/2≤Real.log ((m:ℝ)+1) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
      rw [←Real.exp_nat_mul]
      have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
      rw [←Real.exp_nat_mul] at he
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤300) (show 300≤(m:ℝ)+1 by linarith) 2
      norm_num at he hh ⊢; linarith only [he,hh]
    change _ < a^2*W at hcut
    linarith only [hcut,hlog]
  have short_floor (h : a≤3/25) : (m:ℝ)≤1003/1000*W := v.compact_slack_floor hm0 ζ hζ
    (c:=999/1000) (by norm_num) (by norm_num) (by linarith) (by norm_num) (by linarith) (by norm_num) hd
  have ⟨hQ,hdec⟩ : 85/100*W≤Q.re ∧ (37/100+3/41)*W≤Q.re/2+50/9*M.re := by
    by_cases h : 3/25≤a
    · have hJW : J≤(56/3)*M.re := by
        by_contra! bad
        nlinarith only [hJ,mul_lt_mul_of_pos_left bad hp,mul_le_mul_of_nonneg_right h hX]
      constructor <;> linarith only [hQr,hJW,hmX,hmW,hw]
    · have hJW : J≤22*M.re := by
        by_contra! bad
        nlinarith only [hJ,mul_lt_mul_of_pos_left bad hp,mul_le_mul_of_nonneg_right ha hX]
      constructor <;> linarith only [hQr,hJW,hmX,short_floor (le_of_not_ge h),hw]
  have hV : V≤3/10*W := by
    have size {r K : ℝ} (hr : r≤a) (hK0 : 0≤K) (hK : (m:ℝ)≤K*W) :
        r*‖M‖^2≤2/300*K^2*W^2 := by
      nlinarith only [hN,mul_le_mul_of_nonneg_right hr (sq_nonneg ‖M‖),
        mul_le_mul_of_nonneg_left hmX hmp.le,pow_le_pow_left₀ hmp.le hK 2]
    have weight {t b : ℝ} (ht : 0≤t) (hb : 0≤b) (htW : W≤(t*W)^2)
        (hbW : ‖M‖^2≤(b*W)^2) (hc : t+b≤3/10) : V≤3/10*W := by
      have hl := (Real.sqrt_le_left (mul_nonneg ht hWp.le)).mpr htW
      have hu := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb hWp.le)).mp hbW
      dsimp only [V]; nlinarith only [hl,hu,mul_le_mul_of_nonneg_right hc hWp.le]
    by_cases hshort : a≤3/25
    · have hf := short_floor hshort
      have hl : 625≤W := by
        nlinarith only [hmass,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hshort 2) hWp.le]
      apply weight (t:=4/100) (b:=26/100) (by norm_num) (by norm_num)
        (by nlinarith only [mul_le_mul_of_nonneg_right hl hWp.le])
        (by nlinarith only [size ha (by norm_num) hf,sq_nonneg W]) (by norm_num)
    by_cases hlo : a≤1/5
    · have hf : (m:ℝ)≤101/100*W := v.compact_slack_floor hm0 ζ hζ (c:=996/1000)
        (by norm_num) (by norm_num) (by linarith) (by norm_num) (by linarith) (by norm_num) hd
      have hl : 296≤W := by linarith only [hmR,hf]
      apply weight (t:=59/1000) (b:=24/100) (by norm_num) (by norm_num)
        (by nlinarith only [mul_le_mul_of_nonneg_right hl hWp.le,hl])
        (by nlinarith only [size (le_of_not_ge hshort) (by norm_num) hf,sq_nonneg W]) (by norm_num)
    · apply weight (t:=63/1000) (b:=22/100) (by norm_num) (by norm_num)
        (by nlinarith only [mul_le_mul_of_nonneg_right hw hWp.le,hw])
        (by nlinarith only [size (le_of_not_ge hlo) (by norm_num) hmW,sq_nonneg W]) (by norm_num)
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hf := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hf.le)
  have finish {P T : ℝ} (hP : a*Real.exp (1-a)≤P)
      (ht : V*‖∫u in h..a,B u‖≤T)
      (cost : 3/10*(P+25/(123*(37/100)^2))+T+6/100<89/100) : False :=
    v.middle_gaussian_contradiction_radius endpoint_gaussian_sector hm0 ζ hζ
      (C:=3/10) (D:=37/100) (G:=6/100) (by norm_num) hdec hP (by norm_num) cost
      ⟨by change 216≤W; linarith,hWu,hX,by change 81/100*W≤Q.re; linarith,hQn,hV⟩
      (gaussian_tail M Q hw hX hQ hV) ht
  by_cases hbig : h≤a
  · let φ := (W*h^2-2*M.re*h)/(2*(1+h))
    let d := (W*h^2+2*W*h-2*M.re)/(2*(1+h)^2)
    have hd' : 137/1000*W≤d := by
      dsimp only [d,h]; rw [le_div_iff₀ (by norm_num)]; linarith only [hmX,hmW,hw]
    have hdpos : 0<d := by linarith
    have hφ : 17/5≤φ := by
      dsimp only [φ,h]; rw [le_div_iff₀ (by norm_num)]; linarith only [hw,hmX,hmW]
    have hEE := exp_lower_quadratic_after_nat (x:=17/5) 3 (by norm_num)
    have he : Real.exp (-φ)≤1/28 := by
      rw [Real.exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      exact (show 28≤Real.exp (17/5:ℝ) by norm_num at hEE; linarith).trans (Real.exp_le_exp.mpr hφ)
    have hbound := reciprocal_segment_tail q hq (h:=h) (a:=a) (W:=W) (X:=M.re)
      (by norm_num [h]) hbig rfl (Complex.re_sum _ _) hX
      (fun u hu hu' => v.segment_factor_budget hm0 ζ hζ (by dsimp only [h] at hu; linarith) hu') hdpos
    change ‖∫u in h..a,B u‖≤Real.exp (-φ)/d at hbound
    apply finish (P:=1) (T:=8/100) _ _ (by norm_num)
    · rw [show 1-a=-(a-1) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp (a-1)]
    · apply (mul_le_mul hV hbound (norm_nonneg _) (by positivity : 0≤3/10*W)).trans
      rw [←mul_div_assoc,div_le_iff₀ hdpos]
      nlinarith only [hd',mul_le_mul_of_nonneg_left he (by positivity : 0≤3/10*W),hw]
  · have hah := le_of_not_ge hbig
    let s : Multiset ℂ := List.ofFn q
    have hs (x : ℂ) (hx : x∈s) : ‖x‖≤1 := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
      exact hq j
    have Hs : s.sum=M := by simp [s,M,List.sum_ofFn]
    have Hw : (s.map (fun q => ‖q‖^2)).sum=W := by simp [s,W,List.sum_ofFn,Function.comp_def]
    have Hq : (s.map (fun q => q^2)).sum=Q := by simp [s,Q,List.sum_ofFn,Function.comp_def]
    have hb (u : ℝ) (hu : u∈Ioc a h) : ‖B u‖≤Real.exp (-(37/100)*u^2*W) := by
      have hlocal := reciprocal_product_decay_window s hs (H:=h) (F:=37/100)
        (by norm_num [h]) (by norm_num [h]) (Hs ▸ hX)
        (by rw [Hw,Hq,Hs]; dsimp only [h]; linarith only [hdec]) (hp.le.trans hu.1.le) hu.2
      simpa [B,s,W,List.map_ofFn,List.prod_ofFn,List.sum_ofFn,Function.comp_def] using hlocal
    have ht := gaussian_shape_tail hWp (by norm_num : (0:ℝ)<37/100) hp hah (le_refl W) B hb
    have hE := exp_lower_quadratic_after_nat (x:=33/10) 3 (by norm_num)
    have he : Real.exp (-(37/100)*a^2*W)≤1/25 := by
      rw [show -(37/100)*a^2*W=-(37/100*(a^2*W)) by ring,Real.exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      exact (show 25≤Real.exp (33/10:ℝ) by norm_num at hE; linarith).trans
        (Real.exp_le_exp.mpr (by linarith only [hmass]))
    apply finish (P:=1/2) (T:=22/100) _ _ (by norm_num)
    · have he' := (Real.exp_le_exp.mpr (show 1-a≤1 by linarith)).trans Real.exp_one_lt_d9.le
      dsimp only [h] at hah
      nlinarith only [mul_le_mul hah he' (Real.exp_pos _).le (by norm_num),hp.le]
    · rw [intervalIntegral.integral_symm,norm_neg]
      have hden : 0<2*(37/100)*a := by positivity
      have hl := ((le_div_iff₀ hden).mp ht).trans he
      apply (mul_le_mul_of_nonneg_right hV (norm_nonneg _)).trans
      apply (mul_le_mul_iff_left₀ hden).mp
      nlinarith only [hl,ha]

end Borcea

