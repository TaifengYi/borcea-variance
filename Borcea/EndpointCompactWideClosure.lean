import Borcea.EndpointCompactWideTail

namespace Borcea
open Set MeasureTheory BorceaVariance
open scoped Interval

theorem wide_sector_rescale (M Q : ℂ) {W : ℝ} (hW : 0<W) (hM : 0 ≤ M.re)
    (hQ : (54/100)*W ≤ Q.re) (hN : ‖Q‖ ≤ W)
    (sector : ∀ L c : ℂ, L = M/(Real.sqrt W:ℂ) → c = Q/(W:ℂ) →
      0 ≤ L.re → (54/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖) :
    (85/100:ℝ) ≤ (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi 0,
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ := by
  let v := Real.sqrt W
  let L := M/(v:ℂ)
  let C := Q/(W:ℂ)
  let G (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)
  have hv : 0 < v := Real.sqrt_pos.mpr hW
  have hv2 : v^2 = W := Real.sq_sqrt hW.le
  have hc : (v:ℂ)^2=(W:ℂ) := by exact_mod_cast hv2
  have hl : 0≤L.re := by dsimp only [L]; rw [Complex.div_ofReal_re]; exact div_nonneg hM hv.le
  have hcr : (54/100:ℝ) ≤ C.re := by
    dsimp only [C]; rw [Complex.div_ofReal_re,le_div_iff₀ hW]; exact hQ
  have hcn : ‖C‖≤1 := by
    dsimp only [C]; rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hW.le,div_le_one hW]; exact hN
  have hh := sector L C rfl rfl hl hcr hcn
  have hscale := integral_comp_mul_left_Ioi' G 0 hv
  simp only [mul_zero,Complex.real_smul] at hscale
  have hp (u : ℝ) : G (v*u) = Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q) := by
    dsimp [G,L,C]; congr 1; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hv.ne',Complex.ofReal_ne_zero.mpr hW.ne']
    rw [← hc]; ring
  simp_rw [hp] at hscale
  change _ ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,G t‖ at hh
  rw [← hscale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le] at hh
  dsimp only [L] at hh
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hv.le,← mul_assoc,
    add_mul,one_mul,div_mul_cancel₀ _ hv.ne'] at hh
  exact hh

theorem wide_gaussian_triangle (B F : ℝ → ℂ) (hB : Continuous B) (hF : Continuous F)
    (hFi : IntegrableOn F (Ioi 0)) {a h : ℝ} (h0 : 0≤h) :
    ‖∫ u : ℝ in Ioi 0,F u‖ ≤ ‖∫ u : ℝ in 0..a,B u‖+‖∫ u : ℝ in h..a,B u‖+
      ‖∫ u : ℝ in 0..h,B u-F u‖+‖∫ u : ℝ in Ioi h,F u‖ := by
  have hdecomp : (∫ u : ℝ in Ioi 0,F u) = (∫ u : ℝ in 0..a,B u) - (∫ u : ℝ in h..a,B u)
      - (∫ u : ℝ in 0..h,B u-F u) + ∫ u : ℝ in Ioi h,F u := by
    have hf := intervalIntegral.integral_Ioi_sub_Ioi hFi h0
    have hb := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hB.intervalIntegrable (0:ℝ) h)
      (hB.intervalIntegrable h a)
    rw [intervalIntegral.integral_sub (hB.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    linear_combination hf + hb
  rw [hdecomp]
  apply (norm_add_le _ _).trans; apply add_le_add_left
  apply (norm_sub_le _ _).trans; apply add_le_add_left
  exact norm_sub_le _ _

/-- For degrees from 85001, the widened half-Gaussian sector excludes the
entire compact annulus whenever the normalized reciprocal drift is at most
one hundredth. -/
theorem EndpointViolation.compact_hundredth_of_wide_sector
    (sector : ∀ L c : ℂ, 0≤L.re → (54/100:ℝ)≤c.re → ‖c‖≤1 →
      (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 85000≤m) {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (hal : 1/10≤a) (ha : a≤6) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (mean (reciprocalFamily a ζ)).re≤1/100) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let M := ∑j,q j
  let Q := ∑j,q j^2
  let V := Real.sqrt W+‖M‖
  let B (u : ℝ) := ∏j,(1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let h : ℝ := 9/50
  have hm0 : 0<m := by omega
  have hmR : (85000:ℝ)≤m := by exact_mod_cast hm
  obtain ⟨hWu,_,hM,_,hQr,hQn,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change W≤(m:ℝ) at hWu
  change 0≤M.re at hM
  change Q.re=W-2*(∑j,(q j).im^2) at hQr
  change ‖Q‖≤W at hQn
  obtain ⟨hJ,hN,hscale⟩ := v.compact_hundredth_moments hm0 hal ha ζ hζ hd
  change (∑j,(q j).im^2)≤23/100*W at hJ
  change ‖M‖≤1/2*W at hN
  change (m:ℝ)≤17/2*W at hscale
  have hw : 10000≤W := by linarith only [hmR,hscale]
  have hWp : 0<W := by linarith only [hw]
  have hV0 : 0≤V := by dsimp [V]; positivity
  have hQ : 54/100*W≤Q.re := by linarith only [hQr,hJ]
  have hRe : M.re≤85/1000*W := by
    change (∑j,(q j).re)/(m:ℝ)≤1/100 at hd
    rw [←Complex.re_sum,div_le_iff₀ (by positivity)] at hd
    change M.re≤_ at hd
    linarith only [hd,hscale]
  have hroot : Real.sqrt W≤W/100 := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith only [mul_nonneg hWp.le (sub_nonneg.mpr hw)])
  have hV : V≤51/100*W := by dsimp only [V]; linarith only [hroot,hN]
  have hfull := wide_sector_rescale M Q hWp hM hQ hQn (fun L c _ _ => sector L c)
  change 85/100 ≤ V*‖∫u in Ioi 0,F u‖ at hfull
  have hgt := compact_wide_gaussian_tail M Q (by linarith only [hw] : 2000≤W) hM hQ (by norm_num) hV
  change V*‖∫u in Ioi h,F u‖≤51/100*40/1000 at hgt
  have htail := v.compact_hundredth_physical_tail hm0 hal ha ζ hζ
    ⟨hw,hRe,hQ,hV.trans (by linarith only [hWp])⟩
  change V*‖∫u in h..a,B u‖≤12/1000 at htail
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
  have HP (u : ℝ) : (s.map (fun q => 1-(u:ℂ)*q)).prod=B u := by
    simp [s,B,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have hloc := radial_uniform_gaussian_error s hs (Hs ▸ hM) (Hw ▸ hWp)
    (by rw [Hs,Hw,Hq]; linarith only [hM,hQ,hWp]) gaussian_parts_majorant_19
  dsimp only at hloc
  rw [Hw,Hs,Hq] at hloc
  simp_rw [HP] at hloc
  change V*‖∫u in 0..h,B u-F u‖≤36/Real.sqrt W at hloc
  have hp := v.middle_full_primitive hm0 ζ hζ
  change ((m:ℝ)+1)*‖∫u in 0..a,B u‖ ≤ 1 at hp
  have hcB : Continuous B := by dsimp [B]; fun_prop
  have hcF : Continuous F := by dsimp [F]; fun_prop
  have hIF : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (by positivity : 0<(1/4)*W)).integrableOn.mono' hcF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (le_of_lt hu) hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_nonneg (sq_nonneg u) hWp.le]
  have htri := wide_gaussian_triangle B F hcB hcF hIF (a:=a) (by norm_num [h] : 0≤h)
  have hrootpos := Real.sqrt_pos.mpr hWp
  have hcost {C D : ℝ} (hpc : V≤C*((m:ℝ)+1)) (hC : 0≤C) (hD : 36/Real.sqrt W≤D)
      (hc : C+D+51/100*40/1000+12/1000<85/100) : False := by
    have h1 := (mul_le_mul_of_nonneg_right hpc (norm_nonneg (∫u in 0..a,B u))).trans
      (by simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left hp hC)
    linarith only [hfull,mul_le_mul_of_nonneg_left htri hV0,hgt,htail,hloc.trans hD,h1,hc]
  by_cases hbig : 16000≤W
  · have h126 : 126≤Real.sqrt W := (Real.le_sqrt (by norm_num) hWp.le).mpr (by linarith only [hbig])
    exact hcost (C:=51/100) (D:=29/100) (by linarith only [hWu,hV]) (by norm_num)
      ((div_le_iff₀ hrootpos).mpr (by linarith only [h126])) (by norm_num)
  · have h100 : 100≤Real.sqrt W := (Real.le_sqrt (by norm_num) hWp.le).mpr (by linarith only [hw])
    exact hcost (C:=1/10) (D:=36/100) (by linarith only [le_of_not_ge hbig,hmR,hV]) (by norm_num)
      ((div_le_iff₀ hrootpos).mpr (by linarith only [h100])) (by norm_num)

end Borcea
