import Borcea.EndpointMiddleDecay
import Borcea.LargeRadialClosurePacket

namespace Borcea
open BorceaVariance MeasureTheory Set
open scoped Interval

/-- The primitive from the median to the mark has modulus at most 1/n
at the normalized scale. -/
theorem EndpointViolation.middle_full_primitive_radius {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ((m:ℝ)+1)*‖∫ u : ℝ in 0..a, ∏ j, (1-(u:ℂ)*reciprocalFamily a ζ j)‖ ≤ a*Real.exp (1-a) := by
  let B (u : ℝ) := ∏ j, (1-(u:ℂ)*reciprocalFamily a ζ j)
  have hp := v.radius_pos
  have h := exterior_primitive_bound (by omega : 2 ≤ m+1) z i 0
    (by rw [v.mark_eq]; exact_mod_cast hp.ne') (by simpa only [dist_zero_right] using v.total)
    (fun w hw => (v.outside w hw).le)
  rw [v.mark_eq,← hζ] at h
  simp only [Nat.cast_add,Nat.cast_one,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn,
    Function.comp_def,zero_sub,neg_mul,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hp.le] at h
  have id (t : ℝ) (j : Fin m) : 1 + ((a:ℂ)-ζ j)⁻¹ * -((a:ℂ)*(t:ℂ)) =
      1-((a*t:ℝ):ℂ)*reciprocalFamily a ζ j := by simp only [reciprocalFamily,Complex.ofReal_mul]; ring
  simp_rw [id] at h
  change ((m:ℝ)+1)*‖∫ t : ℝ in 0..1,B (a*t)‖ ≤ _ at h
  have hs := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) B a
  simp only [mul_one,mul_zero,Complex.real_smul] at hs
  change _*‖∫ t : ℝ in 0..a,B t‖ ≤ _
  rw [← hs,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

theorem EndpointViolation.middle_full_primitive {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    ((m:ℝ)+1)*‖∫ u : ℝ in 0..a, ∏ j, (1-(u:ℂ)*reciprocalFamily a ζ j)‖ ≤ 1 := by
  apply (v.middle_full_primitive_radius hm ζ hζ).trans
  rw [show 1-a=-(a-1) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (a-1)]

theorem EndpointViolation.gaussian_reciprocal_moments {m : ℕ} (hm : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    let M := ∑ j,q j
    let W := ∑ j,‖q j‖^2
    let J := ∑ j,(q j).im^2
    let Q := ∑ j,q j^2
    W ≤ (m:ℝ) ∧ (m:ℝ) ≤ (1+a)^2*W ∧ 0≤M.re ∧ a*J ≤ 2*(1+a)*M.re ∧
      Q.re = W-2*J ∧ ‖Q‖ ≤ W ∧ a*‖M‖^2 ≤ 2*(m:ℝ)*M.re := by
  let q := reciprocalFamily a ζ
  let M := ∑ j,q j
  let W := ∑ j,‖q j‖^2
  let J := ∑ j,(q j).im^2
  have hp := v.radius_pos
  have hqp j : ‖q j‖ ≤ 1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    have h := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at h
    simpa only [q,reciprocalFamily,norm_inv] using inv_le_one_of_one_le₀ h.le
  have hpsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hqp j) 2)
  have hwupper : W ≤ (m:ℝ) := by simpa [W] using hpsum
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ0 : 0 ≤ J := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hproj := angular_trace_floor (by omega : 2 ≤ m+1) z hp v.total (fun ξ hξ =>
    by simpa only [← v.mark_eq] using (v.outside ξ hξ).le)
  rw [← hζ] at hproj
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hproj
  have hmrw : M.re = ∑ j,(q j).re := Complex.re_sum _ _
  change (m:ℝ) ≤ (1+a)^2*W ∧ a*J ≤ 2*(1+a)*∑ j,(q j).re at hproj
  rw [← hmrw] at hproj
  have hX : 0 ≤ M.re := nonneg_of_mul_nonneg_right ((mul_nonneg hp.le hJ0).trans hproj.2) (by positivity)
  have hqid (j : Fin m) : (q j^2).re = ‖q j‖^2-2*(q j).im^2 := by
    rw [pow_two,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply]; ring
  have hQre : (∑ j,q j^2).re = W-2*J := by
    rw [Complex.re_sum]; simp only [hqid,Finset.sum_sub_distrib,← Finset.mul_sum,W,J]
  have hQnorm : ‖∑ j,q j^2‖ ≤ W := by
    apply (norm_sum_le _ _).trans_eq
    exact Finset.sum_congr rfl (fun j _ => norm_pow _ _)
  have ht := (norm_sum_le Finset.univ (fun j => 1-(a:ℂ)*q j)).trans
    (v.segment_factor_budget (by omega) ζ hζ hp.le le_rfl)
  have ht' : ‖(m:ℂ)-(a:ℂ)*M‖ ≤ (m:ℝ) := by
    simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,M] using ht
  have hsq : ‖(m:ℂ)-(a:ℂ)*M‖^2 = (m:ℝ)^2-2*(m:ℝ)*a*M.re+a^2*‖M‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.natCast_re,
      Complex.natCast_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hmsq := pow_le_pow_left₀ (norm_nonneg _) ht' 2
  rw [hsq] at hmsq
  have hM2 : a*‖M‖^2 ≤ 2*(m:ℝ)*M.re := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hmsq]
  exact ⟨hwupper,hproj.1,hX,hproj.2,hQre,hQnorm,hM2⟩

private theorem compact_stats {m : ℕ} (hm : 100000000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 9/50 ≤ a) (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (∑ j,(reciprocalFamily a ζ j).re) ≤ (m:ℝ)/100000000) :
    let q := reciprocalFamily a ζ
    let M := ∑ j, q j
    let Q := ∑ j, q j^2
    let W := ∑ j, ‖q j‖^2
    1000000 ≤ W ∧ W ≤ (m:ℝ) ∧ 0 ≤ M.re ∧
      (81/100)*W ≤ Q.re ∧ ‖Q‖ ≤ W ∧
      Real.sqrt W+‖M‖ ≤ W/25 ∧ (∑ j,(q j).re) ≤ (9/200)*W := by
  let q := reciprocalFamily a ζ
  let M := ∑ j,q j
  let W := ∑ j,‖q j‖^2
  let J := ∑ j,(q j).im^2
  have hp := v.radius_pos
  have hmr : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hwupper,hWlower,hX,hangular,hQre,hQnorm,hM2⟩ := v.gaussian_reciprocal_moments (by omega) ζ hζ
  change W ≤ (m:ℝ) at hwupper
  change (m:ℝ) ≤ (1+a)^2*W at hWlower
  change 0≤M.re at hX
  change a*J ≤ 2*(1+a)*M.re at hangular
  change (∑j, q j^2).re = W-2*J at hQre
  change a*‖M‖^2 ≤ 2*(m:ℝ)*M.re at hM2
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ0 : 0 ≤ J := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hmrw : M.re = ∑ j,(q j).re := Complex.re_sum _ _
  rw [← hmrw] at hd
  have hW : (m:ℝ) ≤ 49*W := hWlower.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha6) (show 0≤8+a by linarith)] : (1+a)^2≤49) hW0)
  have hwlo : 1000000 ≤ W := by linarith
  have hJ : J ≤ W/100 := by
    nlinarith only [hangular,mul_le_mul_of_nonneg_right ha hJ0,
      mul_le_mul_of_nonneg_right (by linarith only [ha6] : 2*(1+a)≤14) hX,hd,hW,hW0]
  have hMb : ‖M‖ ≤ (m:ℝ)/2000 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    nlinarith only [hM2,mul_le_mul_of_nonneg_right ha (sq_nonneg ‖M‖),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m),sq_nonneg (m:ℝ)]
  have hroot : Real.sqrt W ≤ W/1000 := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_nonneg hW0 (sub_nonneg.mpr hwlo)]
  dsimp only
  rw [← hmrw]
  exact ⟨hwlo,hwupper,hX,by linarith only [hQre,hJ,hW0],hQnorm,
    by linarith only [hroot,hMb,hW,hW0],by linarith only [hd,hW,hW0]⟩

private theorem gaussian_triangle (B F : ℝ → ℂ) (hB : Continuous B) (hF : Continuous F)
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

theorem EndpointViolation.middle_gaussian_contradiction_radius
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
        {C T G P D : ℝ} (hD : 0<D)
    (hdec : let q := reciprocalFamily a ζ
      (D+3/41)*(∑ j,‖q j‖^2) ≤ (∑ j,q j^2).re/2+(50/9)*(∑ j,q j).re) (hP : a*Real.exp (1-a)≤P) (hC : 0 ≤ C)
    (hcost : C*(P+25/(123*D^2))+T+G < 89/100)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      216 ≤ W ∧ W ≤ (m:ℝ) ∧ 0 ≤ M.re ∧ (81/100)*W ≤ Q.re ∧ ‖Q‖ ≤ W ∧
        Real.sqrt W+‖M‖ ≤ C*W)
    (far : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ),
        Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤ G)
    (tail : let q := reciprocalFamily a ζ
      (Real.sqrt (∑ j,‖q j‖^2)+‖∑j,q j‖)*‖∫ u : ℝ in (9/50:ℝ)..a, ∏ j, (1-(u:ℂ)*q j)‖ ≤ T) : False := by
  let q := reciprocalFamily a ζ
  let M := ∑ j,q j
  let Q := ∑ j,q j^2
  let W := ∑ j,‖q j‖^2
  let V := Real.sqrt W+‖M‖
  let h : ℝ := 9/50
  let B (u : ℝ) := ∏ j, (1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  obtain ⟨hw,hmw,hM,hQ,hQN,hV⟩ := stats
  change 216≤W at hw
  change W≤(m:ℝ) at hmw
  change 0≤M.re at hM
  change (81/100)*W ≤ Q.re at hQ
  change ‖Q‖ ≤ W at hQN
  change V≤C*W at hV
  change V*‖∫ u : ℝ in h..a,B u‖ ≤ T at tail
  have hWp : 0<W := by linarith
  have hV0 : 0≤V := by dsimp [V]; positivity
  have hfull := sector_rescale M Q hWp hM hQ hQN (fun L c _ _ => sector L c)
  change _ ≤ V*‖∫ u : ℝ in Ioi 0,F u‖ at hfull
  have hgt : V*‖∫ u : ℝ in Ioi h,F u‖ ≤ G := far
  have hqn (j : Fin m) : ‖q j‖ ≤ 1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [← hζ]; simp
    have hf := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    change ‖((a:ℂ)-ζ j)⁻¹‖ ≤ 1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using hf.le)
  let s : Multiset ℂ := List.ofFn q
  have hs (x : ℂ) (hx : x ∈ s) : ‖x‖ ≤ 1 := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show x∈List.ofFn q from hx)
    exact hqn j
  have Hs : s.sum = M := by simp [s,M,List.sum_ofFn]
  have Hw : (s.map (fun q => ‖q‖^2)).sum = W := by simp [s,W,List.sum_ofFn,List.map_ofFn,Function.comp_def]
  have Hq : (s.map (fun q => q^2)).sum = Q := by simp [s,Q,List.sum_ofFn,List.map_ofFn,Function.comp_def]
  have Hp (u : ℝ) : (s.map (fun q => 1-(u:ℂ)*q)).prod = B u := by
    simp [s,B,List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have hloc := radial_local_gaussian_error s hs (Hs ▸ hM) (Hw ▸ hWp) (F:=D) hD
    (by rw [Hs,Hw,Hq]; exact hdec)
  dsimp only at hloc
  rw [Hw,Hs,Hq] at hloc
  simp_rw [Hp] at hloc
  have hfcast (u : ℝ) : Complex.exp (-(u:ℂ)*M-(u:ℂ)^2/2*Q) = F u := by dsimp [F]; push_cast; rfl
  simp_rw [hfcast] at hloc
  change W*‖∫ u : ℝ in 0..h,B u-F u‖ ≤ _ at hloc
  have hphys := (v.middle_full_primitive_radius (by omega) ζ hζ).trans hP
  change ((m:ℝ)+1)*‖∫ u : ℝ in 0..a,B u‖ ≤ P at hphys
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFi : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (by positivity : 0 < (2/5)*W)).integrableOn.mono' hF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (le_of_lt hu) hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
      mul_nonneg (sq_nonneg u) hWp.le]
  have htri := gaussian_triangle B F hB hF hFi (a:=a) (by norm_num [h] : 0≤h)
  have hlocal := (mul_le_mul_of_nonneg_right hV (norm_nonneg (∫ u : ℝ in 0..h,B u-F u))).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hloc hC)
  have hfirst := (mul_le_mul_of_nonneg_right (hV.trans (mul_le_mul_of_nonneg_left (by linarith : W ≤ (m:ℝ)+1) hC))
    (norm_nonneg (∫ u : ℝ in 0..a,B u))).trans
    (by simpa only [mul_assoc,mul_one] using mul_le_mul_of_nonneg_left hphys hC)
  nlinarith only [hfull,mul_le_mul_of_nonneg_left htri hV0,hgt,tail,hlocal,hfirst,hcost]

theorem EndpointViolation.middle_gaussian_contradiction_sharp
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {C T G : ℝ} (hC : 0 ≤ C)
    (hcost : C*(1+25/(123*(33/100)^2))+T+G < 89/100)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      216 ≤ W ∧ W ≤ (m:ℝ) ∧ 0 ≤ M.re ∧ (81/100)*W ≤ Q.re ∧ ‖Q‖ ≤ W ∧
        Real.sqrt W+‖M‖ ≤ C*W)
    (far : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ),
        Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤ G)
    (tail : let q := reciprocalFamily a ζ
      (Real.sqrt (∑ j,‖q j‖^2)+‖∑j,q j‖)*‖∫ u : ℝ in (9/50:ℝ)..a, ∏ j, (1-(u:ℂ)*q j)‖ ≤ T) : False := by
  apply v.middle_gaussian_contradiction_radius sector hm ζ hζ (P:=1) (D:=33/100) (by norm_num) _ _ hC hcost stats far tail
  · obtain ⟨hw,_,hM,hQ,_,_⟩ := stats
    dsimp only at hw hM hQ ⊢
    linarith only [hw,hM,hQ]
  rw [show 1-a=-(a-1) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (a-1)]

theorem EndpointViolation.middle_gaussian_contradiction_of_tails
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {C T G : ℝ} (hC : 0 ≤ C)
    (hcost : C*(1+25/(123*(3/10)^2))+T+G < 89/100)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      216 ≤ W ∧ W ≤ (m:ℝ) ∧ 0 ≤ M.re ∧ (81/100)*W ≤ Q.re ∧ ‖Q‖ ≤ W ∧
        Real.sqrt W+‖M‖ ≤ C*W)
    (far : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ),
        Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤ G)
    (tail : let q := reciprocalFamily a ζ
      (Real.sqrt (∑ j,‖q j‖^2)+‖∑j,q j‖)*‖∫ u : ℝ in (9/50:ℝ)..a, ∏ j, (1-(u:ℂ)*q j)‖ ≤ T) : False := by
  apply v.middle_gaussian_contradiction_sharp sector hm ζ hζ hC _ stats far tail
  nlinarith only [hcost,hC]

theorem EndpointViolation.middle_gaussian_contradiction_of_mass
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {C T : ℝ} (hC : 0 ≤ C) (hCmax : C ≤ 435/1000)
    (hcost : C*(1+25/(123*(3/10)^2))+T+9/50 < 89/100)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      216 ≤ W ∧ W ≤ (m:ℝ) ∧ 0 ≤ M.re ∧ (81/100)*W ≤ Q.re ∧ ‖Q‖ ≤ W ∧
        Real.sqrt W+‖M‖ ≤ C*W)
    (tail : let q := reciprocalFamily a ζ
      (Real.sqrt (∑ j,‖q j‖^2)+‖∑j,q j‖)*‖∫ u : ℝ in (9/50:ℝ)..a, ∏ j, (1-(u:ℂ)*q j)‖ ≤ T) : False := by
  apply v.middle_gaussian_contradiction_of_tails sector hm ζ hζ hC hcost stats _ tail
  obtain ⟨hw,_,hM,hQ,_,hV⟩ := stats
  exact exterior_gaussian_tail _ _ hw hM hQ (hV.trans (mul_le_mul_of_nonneg_right hCmax
    (le_trans (by norm_num : (0:ℝ)≤216) hw)))

theorem EndpointViolation.middle_gaussian_contradiction
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 0 < m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {C T : ℝ} (hC : 0 ≤ C) (hCmax : C ≤ 435/1000)
    (hcost : C*(1+25/(123*(3/10)^2))+T+9/50 < 89/100)
    (stats : let q := reciprocalFamily a ζ
      let W := ∑ j, ‖q j‖^2
      let M := ∑ j, q j
      let Q := ∑ j, q j^2
      1000000 ≤ W ∧ W ≤ (m:ℝ) ∧ 0 ≤ M.re ∧ (81/100)*W ≤ Q.re ∧ ‖Q‖ ≤ W ∧
        Real.sqrt W+‖M‖ ≤ C*W)
    (tail : let q := reciprocalFamily a ζ
      (Real.sqrt (∑ j,‖q j‖^2)+‖∑j,q j‖)*‖∫ u : ℝ in (9/50:ℝ)..a, ∏ j, (1-(u:ℂ)*q j)‖ ≤ T) : False := by
  obtain ⟨hw,hmw,hM,hQ,hQN,hV⟩ := stats
  apply v.middle_gaussian_contradiction_of_mass sector hm ζ hζ hC hCmax hcost _ tail
  exact ⟨(by norm_num : (216:ℝ)≤1000000).trans hw,hmw,hM,hQ,hQN,hV⟩

/-- The compact low-drift branch in the effective large-degree argument.
The only analytic input is the dimension-free scalar Gaussian sector theorem. -/
theorem EndpointViolation.middle_low_drift_false_of_sector
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {m : ℕ} (hm : 100000000 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 9/50 ≤ a) (ha6 : a ≤ 6) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hd : (∑ j,(reciprocalFamily a ζ j).re) ≤ (m:ℝ)/100000000) : False := by
  let q := reciprocalFamily a ζ
  let M := ∑ j,q j
  let Q := ∑ j,q j^2
  let W := ∑ j,‖q j‖^2
  let V := Real.sqrt W+‖M‖
  let h : ℝ := 9/50
  let B (u : ℝ) := ∏ j, (1-(u:ℂ)*q j)
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  obtain ⟨hw,hmw,hM,hQ,hQN,hV,hX⟩ := compact_stats hm v ha ha6 ζ hζ hd
  change 1000000≤W at hw
  change W≤(m:ℝ) at hmw
  change V≤W/25 at hV
  have hWp : 0<W := by linarith
  have htl : V*‖∫ u : ℝ in h..a,B u‖ ≤ 12/25 := by
    have hb (u : ℝ) (hu : u ∈ Ι h a) : ‖B u‖ ≤ Real.exp (-W/1000) := by
      rw [uIoc_of_le ha] at hu
      exact v.middle_low_drift_tail (by omega) ha6 ζ hζ hX hu.1.le hu.2
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at ht
    have hbt : ‖∫ u : ℝ in h..a,B u‖ ≤ Real.exp (-W/1000)*6 := ht.trans
      (mul_le_mul_of_nonneg_left (by change a-9/50 ≤ 6; linarith) (Real.exp_pos _).le)
    have hbig : W/2 ≤ Real.exp (W/1000) := by
      have hE := Real.quadratic_le_exp_of_nonneg (show 0 ≤ W/1000 by positivity)
      nlinarith only [hE,mul_nonneg hWp.le (sub_nonneg.mpr hw),hWp]
    have he : Real.exp (-W/1000)*W ≤ 2 := by
      rw [neg_div,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
      linarith
    nlinarith only [mul_le_mul hV hbt (norm_nonneg _) (by positivity : 0 ≤ W/25),he]
  exact v.middle_gaussian_contradiction sector (by omega) ζ hζ (C:=1/25) (T:=12/25) (by norm_num) (by norm_num)
    (by norm_num) ⟨hw,hmw,hM,hQ,hQN,by change V≤_; linarith only [hV]⟩ htl

end Borcea
