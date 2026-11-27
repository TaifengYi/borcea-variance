import Borcea.ExteriorPhase

namespace Borcea

theorem exterior_log_pade {u : ℝ} (hu : 0≤u) :
    u^2/(2+(4/3)*u) ≤ u-Real.log (1+u) := by
  let F (t : ℝ) := t-Real.log (1+t)-t^2/(2+(4/3)*t)
  have hd (x : ℝ) (hx : 0≤x) : HasDerivAt F
      ((4/9)*x^3/((1+x)*(2+(4/3)*x)^2)) x := by
    have h1 := (hasDerivAt_id x).const_add 1
    have h2 := ((hasDerivAt_id x).const_mul (4/3)).const_add 2
    have h3 := (hasDerivAt_pow 2 x).div h2 (by dsimp; positivity)
    convert ((hasDerivAt_id x).sub (h1.log (by dsimp; positivity))).sub h3 using 1 <;>
      first | rfl | (dsimp [F]; field_simp; ring)
  have hmon : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx0 : 0≤x := interior_subset hx
    rw [(hd x hx0).deriv]
    positivity
  have h := hmon (show (0:ℝ)∈Set.Ici 0 by simp) (show u∈Set.Ici 0 from hu) hu
  simp [F] at h
  linarith

private theorem elementary_drift_factor (v : ℂ) :
    ‖1-v‖ ≤ Real.exp (-v.re+‖v‖^2/2) := by
  have he : ‖1-v‖^2 = 1-2*v.re+‖v‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  have h := Real.add_one_le_exp (-2*v.re+‖v‖^2)
  have hE : (Real.exp (-v.re+‖v‖^2/2))^2 = Real.exp (-2*v.re+‖v‖^2) := by
    rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (Real.exp_pos _).le
  rw [he,hE]; linarith only [h]

private theorem elementary_drift_product (s : Multiset ℂ) {u : ℝ} (hu : 0≤u) :
    ‖(s.map (fun q => 1-(u:ℂ)*q)).prod‖ ≤
      Real.exp (-u*(s.map Complex.re).sum +u^2/2*(s.map (fun q => ‖q‖^2)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons q s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,norm_mul]
    have h := mul_le_mul (elementary_drift_factor ((u:ℂ)*q)) ih (norm_nonneg _) (Real.exp_pos _).le
    rw [←Real.exp_add] at h
    apply h.trans_eq
    congr 1
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hu]
    ring

theorem exterior_linear_omitted {n : ℕ} (z : Fin n → ℂ) {a u : ℝ} (hu : 0≤u)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1 ≤ dist (a:ℂ) w)
    (w : ℂ) (hw : w ∈ (rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots
    let W := (s.map (fun v => ‖((a:ℂ)-v)⁻¹‖^2)).sum
    let M := (s.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum
    ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ Real.exp (-u*(M-1)+u^2/2*W) := by
  let s := (rootPoly z).derivative.roots
  let q (v : ℂ) := ((a:ℂ)-v)⁻¹
  have hm : (q w).re≤1 := (Complex.re_le_norm _).trans (by
    dsimp [q]; rw [norm_inv]; apply inv_le_one_of_one_le₀
    simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw))
  have hsplit (f : ℂ → ℝ) : (s.map f).sum=f w+((s.erase w).map f).sum := by
    have hw' : w∈s := hw
    conv_lhs => rw [←Multiset.cons_erase hw']
    simp only [Multiset.map_cons,Multiset.sum_cons]
  have h := elementary_drift_product ((s.erase w).map q) hu
  simp only [Multiset.map_map,Function.comp_def] at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤ _
  simp only [div_eq_mul_inv (u:ℂ)]
  apply h.trans (Real.exp_le_exp.mpr _)
  change -u*(_ : ℝ)+u^2/2*_ ≤ -u*((s.map (fun v => (q v).re)).sum-1)+u^2/2*(s.map (fun v => ‖q v‖^2)).sum
  rw [hsplit (fun v => (q v).re),hsplit (fun v => ‖q v‖^2)]
  nlinarith only [mul_le_mul_of_nonneg_left hm hu,mul_nonneg (sq_nonneg u) (sq_nonneg ‖q w‖)]

/-- The exact one-factor omission cost for the universal linear bound, including
the transition at u=1. -/
theorem exterior_linear_omitted_sharp {n : ℕ} (z : Fin n → ℂ) {a u : ℝ} (hu : 0≤u)
    (hsep : ∀ w, (rootPoly z).derivative.eval w=0 → 1≤dist (a:ℂ) w)
    (w : ℂ) (hw : w∈(rootPoly z).derivative.roots) :
    let s := (rootPoly z).derivative.roots
    let q := fun v : ℂ => ((a:ℂ)-v)⁻¹
    let W := (s.map (fun v => ‖q v‖^2)).sum
    let M := (s.map (fun v => (q v).re)).sum
    ‖((s.erase w).map (fun v => 1-(u:ℂ)/((a:ℂ)-v))).prod‖ ≤
      Real.exp (-u*M+u^2/2*W+(1-(max 0 (1-u))^2)/2) := by
  intro s q W M
  have hq : ‖q w‖≤1 := by
    dsimp [q]; rw [norm_inv]; apply inv_le_one_of_one_le₀
    simpa only [dist_eq_norm] using hsep w (Polynomial.isRoot_of_mem_roots hw)
  have hsplit (f : ℂ → ℝ) : (s.map f).sum=f w+((s.erase w).map f).sum := by
    have hw' : w∈s := hw
    conv_lhs => rw [←Multiset.cons_erase hw']
    simp only [Multiset.map_cons,Multiset.sum_cons]
  have h := elementary_drift_product ((s.erase w).map q) hu
  simp only [Multiset.map_map,Function.comp_def] at h
  change ‖((s.erase w).map (fun v => 1-(u:ℂ)*q v)).prod‖≤_
  apply h.trans (Real.exp_le_exp.mpr _)
  dsimp only [M,W]; rw [hsplit (fun v => (q v).re),hsplit (fun v => ‖q v‖^2)]
  have hsq : ‖1-(u:ℂ)*q w‖^2=1-2*u*(q w).re+u^2*‖q w‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
    ring
  have ht := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q w)
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu] at ht
  have hq1 : max 0 (1-u)≤‖1-(u:ℂ)*q w‖ := max_le (norm_nonneg _)
    (by linarith only [ht,mul_le_of_le_one_right hu hq])
  nlinarith only [hsq,pow_le_pow_left₀ (le_max_left 0 _) hq1 2]

end Borcea
