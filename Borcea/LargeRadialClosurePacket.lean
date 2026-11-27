import Borcea.LargeRadialClosureTail
import Borcea.LargeRadialClosureGaussian
import Borcea.LargeRadialClosureGaussianTail
import Borcea.ExteriorSmall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Borcea
open Set MeasureTheory

private theorem multiset_square_projection (s : Multiset ℂ) :
    (s.map (fun w => w^2)).sum.re =
      (s.map (fun w => ‖w‖^2)).sum - 2*(s.map (fun w => w.im^2)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Complex.add_re,ih,Complex.sq_norm,
      Complex.normSq_apply, pow_two x,Complex.mul_re]
    ring

private theorem multiset_projection (s : Multiset ℂ) : s.sum.re = (s.map Complex.re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp only [Multiset.sum_cons,Complex.add_re,Multiset.map_cons,ih]

private theorem continuous_family (s : Multiset ℂ) :
    Continuous (fun u : ℝ => (s.map (fun q => 1-(u:ℂ)*q)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp [continuous_const]
  | cons x s ih => simp only [Multiset.map_cons,Multiset.prod_cons]; exact Continuous.mul (by fun_prop) ih

private theorem exterior_full_primitive_small {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (i : Fin n) {a : ℝ} (ha : 6 ≤ a) (hmark : z i = (a:ℂ)) (ht : ∑ j, ‖z j‖ = n)
    (hsep : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (a:ℂ) w) :
    let s := (rootPoly z).derivative.roots.map (fun w => ((a:ℂ)-w)⁻¹)
    (((n:ℝ)-1)/a)*‖∫ u : ℝ in 0..a, (s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤ 1/140 := by
  let t := (rootPoly z).derivative.roots
  let s := t.map (fun w => ((a:ℂ)-w)⁻¹)
  let B (u : ℝ) := (s.map (fun q => 1-(u:ℂ)*q)).prod
  have hap : 0<a := by linarith
  have he := exterior_primitive_bound hn z i 0 (by rw [hmark]; exact_mod_cast hap.ne')
    (by simpa only [dist_zero_right] using ht) (fun w hw => hmark ▸ hsep w hw)
  rw [hmark,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hap.le] at he
  have he' : (n:ℝ)*‖∫ u : ℝ in 0..1, B (a*u)‖ ≤ Real.exp (1-a) := by
    convert he using 3
    apply intervalIntegral.integral_congr; intro u _
    dsimp only [B,s]
    rw [Multiset.map_map]
    apply congrArg Multiset.prod; apply Multiset.map_congr rfl
    intro w _; simp only [Function.comp_apply,Complex.ofReal_mul]
    ring
  have hr := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) B a
  simp only [mul_one,mul_zero,Complex.real_smul] at hr
  change (((n:ℝ)-1)/a)*‖∫ u : ℝ in 0..a,B u‖ ≤ _
  rw [← hr,norm_mul,Complex.norm_real,Real.norm_of_nonneg hap.le,← mul_assoc,div_mul_cancel₀ _ hap.ne']
  have hh := Real.sum_le_exp_of_nonneg (x:=(5:ℝ)) (by norm_num) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hbig : (140:ℝ) ≤ Real.exp (a-1) := (by linarith : (140:ℝ) ≤ Real.exp 5).trans
    (Real.exp_le_exp.mpr (by linarith))
  have hsmall : Real.exp (1-a) ≤ 1/140 := by
    rw [show 1-a=-(a-1) by ring,Real.exp_neg,←inv_eq_one_div]
    exact inv_anti₀ (by norm_num) hbig
  linarith only [he',hsmall,norm_nonneg (∫ u : ℝ in 0..1,B (a*u))]

/-- Multiplying the physical Gaussian integral by sqrt(W) recovers the
standardized half-Gaussian in L=M/sqrt(W) and c=Q/W. -/
theorem sector_rescale (M Q : ℂ) {W : ℝ} (hW : 0<W) (hM : 0 ≤ M.re)
    (hQ : (81/100)*W ≤ Q.re) (hN : ‖Q‖ ≤ W)
    (sector : ∀ L c : ℂ, L = M/(Real.sqrt W:ℂ) → c = Q/(W:ℂ) →
      0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖) :
    (89/100:ℝ) ≤ (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi 0,
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ := by
  let v := Real.sqrt W
  let L := M/(v:ℂ)
  let C := Q/(W:ℂ)
  let G (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*C)
  have hv : 0 < v := Real.sqrt_pos.mpr hW
  have hv2 : v^2 = W := Real.sq_sqrt hW.le
  have hc : (v:ℂ)^2=(W:ℂ) := by exact_mod_cast hv2
  have hl : 0≤L.re := by dsimp only [L]; rw [Complex.div_ofReal_re]; exact div_nonneg hM hv.le
  have hcr : (81/100:ℝ) ≤ C.re := by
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

/-- The drift and quadratic coefficient in the standardized Gaussian at the mark. -/
noncomputable def exteriorGaussianParameters {n : ℕ} (z : Fin n → ℂ) (a : ℝ) : ℂ × ℂ :=
  let s := (rootPoly z).derivative.roots.map (fun w => ((a:ℂ)-w)⁻¹)
  let W := (s.map (fun q => ‖q‖^2)).sum
  (s.sum / (Real.sqrt W:ℂ), (s.map (fun q => q^2)).sum / (W:ℂ))

/-- The exterior argument needs a Gaussian estimate only at the parameter
pair determined by these roots. -/
theorem exterior_radial_six_of_local_sector
    {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 6 ≤ a)
    (hmark : z i = (a:ℂ)) (hK : 350 ≤ ((n:ℝ)-1)/a) (ht : ∑ j, ‖z j‖ = n)
    (sector : ∀ L c : ℂ, (L,c) = exteriorGaussianParameters z a →
      0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w=0 ∧ dist (z i) w ≤ 1 := by
  classical
  by_contra! hnone
  let K := ((n:ℝ)-1)/a
  let t := (rootPoly z).derivative.roots
  let s := t.map (fun w => ((a:ℂ)-w)⁻¹)
  let M := s.sum
  let Q := (s.map (fun q => q^2)).sum
  let W := (s.map (fun q => ‖q‖^2)).sum
  let J := (s.map (fun q => q.im^2)).sum
  have hsep (w : ℂ) (hw : (rootPoly z).derivative.eval w=0) : 1 ≤ dist (a:ℂ) w :=
    by simpa only [← hmark] using (hnone w hw).le
  have hm : (t.map (fun w => (((a:ℂ)-w)⁻¹).re)).sum = M.re := by
    simpa only [M,s,Multiset.map_map,Function.comp_def] using (multiset_projection s).symm
  have hws : W = (t.map (fun w => ‖((a:ℂ)-w)⁻¹‖^2)).sum := by
    simp only [W,s,Multiset.map_map,Function.comp_def]
  have hjs : J = (t.map (fun w => (((a:ℂ)-w)⁻¹).im^2)).sum := by
    simp only [J,s,Multiset.map_map,Function.comp_def]
  have hs (q : ℂ) (hq : q ∈ s) : ‖q‖≤1 := by
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hq
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw))
  have hk : 0 < K := by change 350≤K at hK; linarith
  by_cases hhi : K/40 ≤ M.re
  · obtain ⟨w,hw,hd⟩ := exterior_positive_drift hn z i ha hmark hK ht (hm ▸ hhi)
    exact (hnone w hw).not_ge hd
  have hd : M.re ≤ K/40 := le_of_not_ge hhi
  have hmass := (exterior_small_moments hn z ha ht hsep).1
  change ‖M‖^2 ≤ 2*K*M.re at hmass
  have hp : 0 ≤ M.re := by
    by_contra! hneg
    nlinarith only [hmass,sq_nonneg ‖M‖,mul_neg_of_pos_of_neg hk hneg]
  have hsector := exterior_low_drift_sector hn z ha ht hsep (hm ▸ hd)
  change (1543/2500)*K < _ ∧ _ < (19/200)*_ at hsector
  rw [← hws,← hjs] at hsector
  have hmax : W ≤ (4/3)*K := hws ▸ exterior_reciprocal_mass hn z ha ht hsep
  have hw0 : 216 ≤ W := by change 350≤K at hK; linarith only [hsector.1,hK]
  have hWp : 0<W := by linarith
  have hQ : (81/100)*W ≤ Q.re := by
    have h := multiset_square_projection s
    change Q.re = W-2*J at h; linarith only [h,hsector.2]
  have hQN : ‖Q‖ ≤ W := by
    have h := norm_multiset_sum_le (s.map (fun q => q^2))
    simpa only [Q,W,Multiset.map_map,Function.comp_def,norm_pow] using h
  have hsmall : ‖M‖ ≤ (224/1000)*K := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    nlinarith only [hmass,mul_le_mul_of_nonneg_left hd hk.le,sq_nonneg K]
  let V := Real.sqrt W + ‖M‖
  have hV0 : 0≤V := by dsimp [V]; positivity
  have hVK : V ≤ (286/1000)*K := by
    have hroot : Real.sqrt W ≤ (62/1000)*K := by
      apply (Real.sqrt_le_left (by positivity)).2
      change 350 ≤ K at hK
      nlinarith only [hmax,mul_nonneg hk.le (sub_nonneg.mpr hK)]
    dsimp [V]; linarith
  have hVW : V ≤ (435/1000)*W := by
    have hroot : Real.sqrt W ≤ (69/1000)*W := by
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith only [mul_nonneg hWp.le (sub_nonneg.mpr hw0)]
    dsimp [V]; linarith only [hroot,hsmall,hsector.1,hWp]
  let B (u : ℝ) := (s.map (fun q => 1-(u:ℂ)*q)).prod
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let h : ℝ := 9/50
  have hloc := radial_weighted_gaussian_error s hs hK hp hd hmass hsector.1 hmax hQ
  have hfcast (u : ℝ) : Complex.exp (-(u:ℂ)*M-(u:ℂ)^2/2*Q) = F u := by dsimp [F]; push_cast; rfl
  change V*‖∫ u : ℝ in 0..h,B u-Complex.exp (-(u:ℂ)*M-(u:ℂ)^2/2*Q)‖ ≤ _ at hloc
  simp_rw [hfcast] at hloc
  have hphys := exterior_full_primitive_small hn z i ha hmark ht hsep
  change K*‖∫ u : ℝ in 0..a,B u‖ ≤ _ at hphys
  have hbt := exterior_full_radial_tail hn z ha hK ht hsep
  have heq (u : ℝ) : B u = (t.map (fun w => 1-(u:ℂ)/((a:ℂ)-w))).prod := by
    simp only [B,s,Multiset.map_map,Function.comp_def,div_eq_mul_inv]
  change K*‖∫ u : ℝ in h..a,(t.map (fun w => 1-(u:ℂ)/((a:ℂ)-w))).prod‖ ≤ _ at hbt
  simp_rw [← heq] at hbt
  have hg := exterior_gaussian_tail M Q hw0 hp hQ hVW
  change V*‖∫ u : ℝ in Ioi h,F u‖ ≤ _ at hg
  have hfull := sector_rescale M Q hWp hp hQ hQN
    (fun L C hl hc => sector L C (by rw [hl,hc]; rfl))
  change _ ≤ V*‖∫ u : ℝ in Ioi 0,F u‖ at hfull
  have hB : Continuous B := continuous_family s
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFi : IntegrableOn F (Ioi 0) := by
    apply (integrable_exp_neg_mul_sq (by positivity : 0 < (2/5)*W)).integrableOn.mono' hF.aestronglyMeasurable
    apply ae_restrict_of_forall_mem measurableSet_Ioi; intro u hu
    dsimp [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (le_of_lt hu) hp,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),mul_nonneg (sq_nonneg u) hWp.le]
  have hdecomp : (∫ u : ℝ in Ioi 0,F u) = (∫ u : ℝ in 0..a,B u) - (∫ u : ℝ in h..a,B u)
      - (∫ u : ℝ in 0..h,B u-F u) + ∫ u : ℝ in Ioi h,F u := by
    have hf := intervalIntegral.integral_Ioi_sub_Ioi hFi (by norm_num [h] : 0≤h)
    have hb := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hB.intervalIntegrable (0:ℝ) h)
      (hB.intervalIntegrable h a)
    rw [intervalIntegral.integral_sub (hB.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    linear_combination hf + hb
  have htri : ‖∫ u : ℝ in Ioi 0,F u‖ ≤ ‖∫ u : ℝ in 0..a,B u‖+‖∫ u : ℝ in h..a,B u‖+
      ‖∫ u : ℝ in 0..h,B u-F u‖+‖∫ u : ℝ in Ioi h,F u‖ := by
    rw [hdecomp]
    apply (norm_add_le _ _).trans; apply add_le_add_left
    apply (norm_sub_le _ _).trans; apply add_le_add_left
    exact norm_sub_le _ _
  nlinarith only [hfull,mul_le_mul_of_nonneg_left htri hV0,hg,hloc,hphys,hbt,
    mul_le_mul_of_nonneg_right hVK (norm_nonneg (∫ u : ℝ in 0..a,B u)),
    mul_le_mul_of_nonneg_right hVK (norm_nonneg (∫ u : ℝ in h..a,B u))]

/-- The whole radius-six high-ratio packet, including its positive- and
low-drift branches, using the scalar half-Gaussian sector estimate. -/
theorem exterior_radial_six_of_sector
    (sector : ∀ L c : ℂ, 0 ≤ L.re → (81/100:ℝ) ≤ c.re → ‖c‖ ≤ 1 →
      (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
        Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖)
    {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n) {a : ℝ} (ha : 6 ≤ a)
    (hmark : z i = (a:ℂ)) (hK : 350 ≤ ((n:ℝ)-1)/a) (ht : ∑ j, ‖z j‖ = n) :
    ∃ w : ℂ, (rootPoly z).derivative.eval w=0 ∧ dist (z i) w ≤ 1 :=
  exterior_radial_six_of_local_sector hn z i ha hmark hK ht (fun L c _ => sector L c)

end Borcea
