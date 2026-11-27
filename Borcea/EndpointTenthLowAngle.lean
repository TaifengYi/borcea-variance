import Borcea.EndpointCompactLocalTail

namespace Borcea
open Set MeasureTheory BorceaVariance
open scoped Interval

/-- A violation with small angular second moment cannot have its marked
radius between one hundredth and one tenth at large degree. -/
theorem EndpointViolation.tenth_low_angle_large_degree {m : ℕ} (hm : 1000000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha0 : 1/100 ≤ a) (ha : a ≤ 1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : (∑ j, (reciprocalFamily a ζ j).im^2) ≤ 75/1000*(m:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j,‖q j‖^2
  let M := ∑ j,q j
  let Q := ∑ j,q j^2
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏ j,(1-(u:ℂ)*q j)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : (1000000:ℝ)≤m := by exact_mod_cast hm
  have W0 : 0≤W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨hWu,hWl,hM,_,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWu
  change (m:ℝ) ≤ (1+a)^2*W at hWl
  change 0 ≤ M.re at hM
  change Q.re=W-2*(∑ j,(q j).im^2) at hQr
  change ‖Q‖≤W at hQn
  change (∑ j,(q j).im^2) ≤ 75/1000*(m:ℝ) at hI
  have hratio : (m:ℝ) ≤ 121/100*W := hWl.trans (by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤1+a by linarith)
      (show 1+a≤11/10 by linarith) 2) W0
    linarith only [h])
  have hw : 800000 ≤ W := by linarith
  have hQ : 81/100*W ≤ Q.re := by linarith only [hQr,hI,hratio,W0]
  have hroot : Real.sqrt W ≤ W/500 := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith only [mul_nonneg W0 (sub_nonneg.mpr hw),hw])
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
  have hN : ‖M‖ ≤ (m:ℝ) := (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hqn j))
  have hV : V ≤ 13/10*W := by dsimp only [V]; linarith
  have hfar := (gaussian_tail_scaled M Q (by linarith : 1000≤W) hM hQ (by norm_num) hV).trans (by norm_num : (13/10:ℝ)*40/1000 ≤ 6/100)
  have hP : a*Real.exp (1-a)≤3/10 := by
    have he : Real.exp (1-a)≤3 := (Real.exp_le_exp.mpr (by linarith : 1-a≤1)).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith only [mul_le_mul_of_nonneg_left he hp.le,ha]
  have htail : V*‖∫ u in (9/50:ℝ)..a,B u‖ ≤ 1/100 := by
    have hb (u : ℝ) (hu : u ∈ Ι (9/50:ℝ) a) : ‖B u‖≤Real.exp (-W/33000) := by
      rw [uIoc_of_ge (by linarith : a≤9/50)] at hu
      have hh := middle_small_side_decay_sharp s hs (Hs ▸ hM) (by rw [Hw,Hq]; exact hQ)
        (hp.le.trans hu.1.le) hu.2
      have hx : ‖B u‖≤Real.exp (-(32/100)*u^2*W) := by
        simpa [s,Hw,B,List.prod_ofFn,List.map_ofFn,List.sum_ofFn,Function.comp_def,W] using hh
      apply hx.trans (Real.exp_le_exp.mpr _)
      have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/100) (ha0.trans hu.1.le) 2) W0
      nlinarith only [hsq,W0]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonpos (by linarith : a-9/50≤0)] at hi
    have hi' := hi.trans (mul_le_of_le_one_right (Real.exp_pos _).le (by linarith : -(a-9/50)≤1))
    have hten : (100000000:ℝ)≤Real.exp 20 := by
      calc _ ≤ (27/10:ℝ)^20 := by norm_num
           _ ≤ (Real.exp 1)^20 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
           _ = _ := by rw [←Real.exp_nat_mul]; norm_num
    have he := mul_le_mul hten (Real.add_one_le_exp (W/250000)) (by positivity : 0≤W/250000+1) (Real.exp_pos _).le
    rw [←Real.exp_add] at he
    have he' := he.trans (Real.exp_le_exp.mpr (by linarith : 20+W/250000≤W/33000))
    have he'' : (13/10)*W*Real.exp (-W/33000)≤1/100 := by
      rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [he',hw]
    exact (mul_le_mul hV hi' (norm_nonneg _) (by positivity)).trans he''
  have closeCase {C D : ℝ} (hD : 0<D) (hC : 0≤C) (hv : V≤C*W)
      (hd : (D+3/41)*W≤Q.re/2+50/9*M.re)
      (hc : C*(3/10+25/(123*D^2))+1/100+6/100<89/100) : False :=
    v.middle_gaussian_contradiction_radius endpoint_gaussian_sector hm0 ζ hζ
      hD hd hP hC hc ⟨by change 216≤W; linarith,hWu,hM,hQ,hQn,hv⟩ hfar htail
  by_cases hr : W/10≤M.re
  · exact closeCase (D:=85/100) (by norm_num) (by norm_num) hV (by linarith only [hr,hQ,W0]) (by norm_num)
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ)) (fun j => (q j).im)
    have him : M.im^2 ≤ m*(∑j,(q j).im^2) := by simpa [M,Complex.im_sum] using hcs
    have hr2 := pow_le_pow_left₀ hM (le_of_not_ge hr) 2
    have hI' : (∑j,(q j).im^2)≤ (75/1000)*(121/100*W) := by linarith only [hI,hratio]
    have hi2 := him.trans (mul_le_mul hratio hI' (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    have hNs : ‖M‖^2=M.re*M.re+M.im*M.im := by rw [Complex.sq_norm,Complex.normSq_apply]
    have hn : ‖M‖≤35/100*W := by nlinarith only [hr2,hi2,hNs,norm_nonneg M,W0,sq_nonneg W]
    exact closeCase (D:=33/100) (C:=36/100) (by norm_num) (by norm_num)
      (by change Real.sqrt W+‖M‖≤_; linarith) (by linarith only [hM,hQ,W0]) (by norm_num)

end Borcea
