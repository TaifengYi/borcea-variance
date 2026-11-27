import Borcea.EndpointSmallGaussianUniformError
import Borcea.EndpointSmallWeightedTail
import Borcea.EndpointTenthLowFrom300
import Borcea.EndpointCompactWideClosure

namespace Borcea
open Set MeasureTheory BorceaVariance

/-- In every degree from 300 the widened half-Gaussian excludes all small marks
with normalized imaginary second moment at most nine fortieths. -/
theorem EndpointViolation.tenth_wide_low_angle_from300
    (sector : ∀ L c : ℂ, 0≤L.re → (54/100:ℝ)≤c.re → ‖c‖≤1 →
      (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a ≤ 1/10) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hI : (∑ j, (reciprocalFamily a ζ j).im^2) ≤ 225/1000*(m:ℝ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j,‖q j‖^2
  let M := ∑ j,q j
  let Q := ∑ j,q j^2
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏ j,(1-(u:ℂ)*q j)
  have hp := v.radius_pos
  have hm0 : 0<m := by omega
  have hmR : (299:ℝ)≤m := by exact_mod_cast hm
  have W0 : 0≤W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨hWu,hWl,hM,hAng,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWu
  change (m:ℝ) ≤ (1+a)^2*W at hWl
  change 0 ≤ M.re at hM
  change Q.re=W-2*(∑ j,(q j).im^2) at hQr
  change ‖Q‖≤W at hQn
  change (∑ j,(q j).im^2) ≤ 225/1000*(m:ℝ) at hI
  have hmpos : 0 < (m:ℝ) := by positivity
  have hmass := v.mass_gt_log_cut (by omega)
  rw [←hζ,v.mark_eq] at hmass
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    dist_eq_norm,Nat.cast_add,Nat.cast_one] at hmass
  have hid (j : Fin m) : (‖(a:ℂ)-ζ j‖^2)⁻¹ = ‖q j‖^2 := by simp [q,reciprocalFamily]
  simp only [hid] at hmass
  change 2*(Real.log ((m:ℝ)+1)-1)<a^2*W at hmass
  have h5 : 5≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (5:ℝ)=(5:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 5,hmR]
  have haW := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2) W0
  have hw8 : 800≤W := by nlinarith only [hmass,h5,haW]
  have h6 : 6≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (6:ℝ)=(6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6,hw8,hWu]
  have hw : 1000≤W := by nlinarith only [hmass,h6,haW]
  have hsW : W=(m:ℝ)*secondMoment q := sum_sq_eq_card_mul_secondMoment hm0 q
  have hinner := v.inner_reciprocal_moment (by omega) (by linarith) ζ hζ
  change 2*(Real.log ((m:ℝ)+1)-1) ≤ (m:ℝ)*(secondMoment q-1+Real.log (1+a^2)) at hinner
  have hl := Real.log_le_sub_one_of_pos (show 0<1+a^2 by positivity)
  have hratio : (m:ℝ)≤100/99*W := by
    nlinarith only [hinner,h5,hsW,mul_le_mul_of_nonneg_left hl hmpos.le,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hmpos.le]
  have hQ : 54/100*W≤Q.re := by linarith only [hratio,hQr,hI,W0]
  have hroot : Real.sqrt W≤32/1000*W := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith only [mul_nonneg W0 (sub_nonneg.mpr hw),hw,sq_nonneg W])
  have hdrift := v.normalized_drift_lt_half hm (by linarith) ζ hζ
  change (mean q).re<a*secondMoment q at hdrift
  have hMr : M.re=(m:ℝ)*(mean q).re := by
    dsimp only [M]
    rw [sum_eq_card_mul_mean hm0]; simp
  have hMr' : M.re≤1/10*W := by
    calc M.re ≤ a*W := by
           rw [hsW,hMr]
           nlinarith only [mul_le_mul_of_nonneg_left hdrift.le hmpos.le]
         _ ≤ _ := mul_le_mul_of_nonneg_right ha W0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ)) (fun j => (q j).im)
  have him : M.im^2≤m*(∑j,(q j).im^2) := by simpa [M,Complex.im_sum] using hcs
  have hI' : (∑j,(q j).im^2) ≤ (225/1000)*(100/99*W) := by linarith only [hI,hratio]
  have hi2 := him.trans (mul_le_mul hratio hI' (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hNs : ‖M‖^2=M.re*M.re+M.im*M.im := by rw [Complex.sq_norm,Complex.normSq_apply]
  have hN : ‖M‖≤49/100*W := by
    nlinarith only [pow_le_pow_left₀ hM hMr' 2,hi2,hNs,norm_nonneg M,W0,sq_nonneg W]
  have hV : V≤53/100*W := by dsimp only [V]; linarith only [hroot,hN,W0]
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
  have hP : a*Real.exp (1-a)≤3/10 := by
    have he : Real.exp (1-a)≤3 := (Real.exp_le_exp.mpr (by linarith : 1-a≤1)).trans (by linarith [Real.exp_one_lt_d9])
    nlinarith only [mul_le_mul_of_nonneg_left he hp.le,ha]
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  have hpW : 0<W := by linarith only [hw]
  have hY : 10≤a^2*W := by linarith only [hmass,h6]
  have hfull := wide_sector_rescale M Q hpW hM hQ hQn (fun L c _ _ => sector L c)
  change 85/100≤V*‖∫u in Ioi 0,F u‖ at hfull
  have hfar := small_mark_weighted_gaussian_tail M Q hp hpW hY hM hQ hQn
  change V*‖∫u in Ioi a,F u‖≤1/4 at hfar
  change a*(∑j,(q j).im^2)≤2*(1+a)*M.re at hAng
  have hJ : (∑j,(q j).im^2)≤11/5*(M.re/a) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [show a*(11/5*(M.re/a))=11/5*M.re by field_simp]
    nlinarith only [hAng,mul_le_mul_of_nonneg_right ha hM]
  have hD : (33/100+1/27)*W≤Q.re/2+M.re/a := by
    linarith only [hI',hQr,hJ,div_nonneg hM hp.le,hpW]
  have hloc := radial_small_gaussian_error s hs hp ha (Hs ▸ hM) (Hw ▸ hpW)
    (by rw [Hs,Hw,Hq]; exact hD) gaussian_parts_majorant_33
  have HP (u : ℝ) : (s.map (fun q => 1-(u:ℂ)*q)).prod=B u := by
    simp [s,B,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  dsimp only at hloc
  rw [Hw,Hs,Hq] at hloc
  simp_rw [HP] at hloc
  change V*‖∫u in 0..a,B u-F u‖≤13/Real.sqrt W at hloc
  have hphys := (v.middle_full_primitive_radius hm0 ζ hζ).trans hP
  change ((m:ℝ)+1)*‖∫u in 0..a,B u‖≤3/10 at hphys
  have hcheap : V*‖∫u in 0..a,B u‖≤16/100 := by
    have hvm : V≤53/100*((m:ℝ)+1) := by linarith only [hV,hWu]
    nlinarith only [mul_le_mul_of_nonneg_right hvm (norm_nonneg (∫u in 0..a,B u)),hphys]
  have hcB : Continuous B := by dsimp [B]; fun_prop
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hIF : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (by positivity : 0<(1/4)*W)).integrableOn.mono' hcF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (le_of_lt hu) hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_nonneg (sq_nonneg u) hpW.le]
  have htri := wide_gaussian_triangle B F hcB hcF hIF (a:=a) hp.le
  simp only [intervalIntegral.integral_same,norm_zero,add_zero] at htri
  have hV0 : 0≤V := by dsimp [V]; positivity
  have hroot31 : 31≤Real.sqrt W := (Real.le_sqrt (by norm_num) hpW.le).mpr (by linarith only [hw])
  have hdiff : 13/Real.sqrt W ≤42/100 := (div_le_iff₀ (Real.sqrt_pos.mpr hpW)).mpr (by linarith only [hroot31])
  linarith only [hfull,mul_le_mul_of_nonneg_left htri hV0,hfar,hloc.trans hdiff,hcheap]

end Borcea
