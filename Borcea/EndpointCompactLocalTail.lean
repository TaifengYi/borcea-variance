import Borcea.EndpointGaussianTailSharp
import Borcea.EndpointGaussianComplete
import Borcea.EndpointMiddleGaussian
import Borcea.EndpointMiddleInnerTail

namespace Borcea
open BorceaVariance Set MeasureTheory
open scoped Interval

private theorem exp_cost_three_thousand {W : ℝ} (hw : 3000≤W) :
    W*Real.exp (-W/200)≤1/50 := by
  have hw0 : 0≤W := by linarith
  have hbig : (50000:ℝ) ≤ Real.exp 11 := by
    calc _ ≤ (27/10:ℝ)^11 := by norm_num
         _ ≤ (Real.exp 1)^11 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have he := mul_le_mul hbig (Real.add_one_le_exp (W/750))
    (by positivity : 0≤W/750+1) (Real.exp_pos _).le
  rw [←Real.exp_add] at he
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [he.trans (Real.exp_le_exp.mpr (show 11+W/750≤W/200 by linarith)),hw]

private theorem compact_short_tail {a W n V : ℝ} (ha : 0<a) (hh : a≤9/50)
    (hw : 0<W) (hn : 0<n) (hWn : W≤n) (hlog : 11 ≤ Real.log n)
    (hcut : 2*(Real.log n-1) ≤ a^2*W) (hV : V≤279/1000*W) (B : ℝ → ℂ)
    (hb : ∀ u, a≤u → u≤9/50 → ‖B u‖ ≤ Real.exp (-(32/100)*u^2*W)) :
    V*‖∫ u in (9/50:ℝ)..a, B u‖ ≤ 7/100 := by
  have hdec (u : ℝ) (hu : a≤u) (hh' : u≤9/50) :
      ‖(4:ℂ)*B u‖ ≤ Real.exp (-u^2*W/4) := by
    have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hu 2) hw.le
    have he : (4:ℝ) ≤ Real.exp (7/100*u^2*W) := by
      calc
        _ = Real.exp (Real.log 2+Real.log 2) := by rw [Real.exp_add,Real.exp_log (by norm_num)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [Real.log_two_lt_d9,hs,hlog,hcut])
    rw [norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul he (hb u hu hh') (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have hb' := small_mark_local_tail_tenth_log ha hh hw hn hWn (by linarith) hcut
    (le_rfl : W/5≤W/5) (fun u => (4:ℂ)*B u) hdec
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_ofNat] at hb'
  nlinarith only [hb',mul_le_mul_of_nonneg_right hV (norm_nonneg (∫ u in (9/50:ℝ)..a,B u))]

/-- The compact Gaussian contradiction in terms of the three measured moments.
Only 3000 units of reciprocal second moment are required. -/
theorem EndpointViolation.compact_gaussian_slope_moments {m : ℕ} (hm : 150000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (26/100)*W ∧ (∑ j,q j).re ≤ (4/100)*W) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j,‖q j‖^2
  let M := ∑ j,q j
  let Q := ∑ j,q j^2
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏ j,(1-(u:ℂ)*q j)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : (150000:ℝ)≤m := by exact_mod_cast hm
  have W0 : 0≤W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨hWu,hWl,hM,hJ,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWu
  change (m:ℝ) ≤ (1+a)^2*W at hWl
  change 0 ≤ M.re at hM
  change Q.re=W-2*(∑ j,(q j).im^2) at hQr
  change ‖Q‖≤W at hQn
  obtain ⟨hj,hN,hd⟩ := stats
  change ∑ j,(q j).im^2 ≤ (9/100)*W at hj
  change ‖M‖ ≤ (26/100)*W at hN
  change M.re ≤ (4/100)*W at hd
  have hw : 3000≤W := by
    have h := hWl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (show 0≤1+a by linarith) (show 1+a≤7 by linarith) 2) W0)
    linarith
  have hw0 : 0<W := by linarith
  have hQ : 81/100*W ≤ Q.re := by linarith
  have hV : V ≤ 279/1000*W := by
    have hroot : Real.sqrt W ≤ (19/1000)*W := (Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith only [mul_nonneg W0 (sub_nonneg.mpr hw),hw])
    dsimp only [V]; linarith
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
  apply v.middle_gaussian_contradiction_sharp endpoint_gaussian_sector hm0 ζ hζ
    (C:=279/1000) (T:=7/100) (G:=1/50) (by norm_num) (by norm_num)
    ⟨by change 216≤W; linarith,hWu,hM,hQ,hQn,hV⟩
  · exact gaussian_tail_thousand M Q (by linarith) hM hQ
      (hV.trans (mul_le_mul_of_nonneg_right (by norm_num) W0))
  · change V*‖∫ u in (9/50:ℝ)..a,B u‖ ≤ 7/100
    by_cases hbig : 9/50 ≤ a
    · have hbound (u : ℝ) (hu : u∈Ι (9/50:ℝ) a) : ‖B u‖≤Real.exp (-W/200) := by
        rw [uIoc_of_le hbig] at hu
        have hu0 : 0≤u := by linarith [hu.1]
        by_cases hloc : u≤2/5
        · have hh := middle_side_decay_two_fifths s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ) hu0 hloc
          have hh' : ‖B u‖≤Real.exp (-(18/100)*u^2*W) := by
            simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hh
          apply hh'.trans (Real.exp_le_exp.mpr _)
          nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/50) hu.1.le 2) W0,W0]
        · have he := middle_segment_decay q hqn hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
          apply he.trans (Real.exp_le_exp.mpr _)
          rw [show ∑ j,(q j).re=M.re by exact (Complex.re_sum _ _).symm]
          change -(u^2*W-2*u*M.re)/16 ≤ -W/200
          have hsc : 16/200 ≤ u^2-8/100*u := by
            nlinarith only [le_of_not_ge hloc,mul_nonneg (sub_nonneg.mpr (le_of_not_ge hloc)) hu0]
          nlinarith only [mul_le_mul_of_nonneg_left hd hu0,mul_le_mul_of_nonneg_right hsc W0]
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      rw [abs_of_nonneg (sub_nonneg.mpr hbig)] at hh
      have h6 := hh.trans (mul_le_mul_of_nonneg_left (by linarith : a-9/50≤6) (Real.exp_pos _).le)
      nlinarith only [mul_le_mul hV h6 (norm_nonneg _) (by positivity),exp_cost_three_thousand hw]
    · have hlog : 11 ≤ Real.log ((m:ℝ)+1) := by
        apply (Real.le_log_iff_exp_le (by positivity)).mpr
        have h : Real.exp 11 ≤ (28/10:ℝ)^11 := by
          rw [show (11:ℝ)=(11:ℕ)*1 by norm_num,Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
        linarith only [h,hmR]
      have hcut := v.mass_gt_log_cut (by omega)
      rw [← hζ,v.mark_eq] at hcut
      have hrew (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
      simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
        dist_eq_norm,Nat.cast_add,Nat.cast_one,hrew] at hcut
      apply compact_short_tail hp (le_of_not_ge hbig) hw0 (by positivity : 0<(m:ℝ)+1)
        (by linarith : W≤(m:ℝ)+1) hlog hcut.le hV B
      intro u hua huh
      have hh := middle_small_side_decay_sharp s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ)
        (hp.le.trans hua) huh
      simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hh

theorem EndpointViolation.compact_gaussian_wide_moments {m : ℕ} (hm : 150000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (26/100)*W ∧ (∑ j,q j).re ≤ (2/100)*W) : False := by
  obtain ⟨hJ,hN,hd⟩ := stats
  have hW := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => sq_nonneg ‖reciprocalFamily a ζ j‖)
  exact v.compact_gaussian_slope_moments hm ha6 ζ hζ ⟨hJ,hN,hd.trans (mul_le_mul_of_nonneg_right (by norm_num) hW)⟩

theorem EndpointViolation.compact_gaussian_of_moments {m : ℕ} (hm : 150000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      (∑ j,(q j).im^2) ≤ (9/100)*W ∧ ‖∑ j,q j‖ ≤ (207/1000)*W ∧ (∑ j,q j).re ≤ (1/100)*W) : False := by
  apply v.compact_gaussian_wide_moments hm ha6 ζ hζ
  obtain ⟨hJ,hM,hX⟩ := stats
  have hw := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => sq_nonneg ‖reciprocalFamily a ζ j‖)
  exact ⟨hJ,hM.trans (mul_le_mul_of_nonneg_right (by norm_num) hw),
    hX.trans (mul_le_mul_of_nonneg_right (by norm_num) hw)⟩

end Borcea