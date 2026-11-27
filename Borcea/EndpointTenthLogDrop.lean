import Borcea.EndpointTenthFock

namespace Borcea
open BorceaVariance Polynomial

private theorem log_drop_two {w : ℂ} {R : ℝ} (hw : ‖w‖≤R) (hR : R<1) :
    -Real.log ‖1-w‖ ≤ (w+w^2/2).re+R^3/(3*(1-R)) := by
  have hh := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 2 (hw.trans_lt hR)
  have he := (Complex.re_le_norm _).trans hh
  have ht : Complex.logTaylor (2+1) (-w)= -(w+w^2/2) := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]; ring
  rw [ht,Complex.add_re,Complex.log_re,norm_inv,Real.log_inv,Complex.neg_re] at he
  have hp := pow_le_pow_left₀ (norm_nonneg _) hw 3
  have hi : (1-‖w‖)⁻¹ ≤ (1-R)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h := mul_le_mul hp hi (inv_nonneg.mpr (by linarith)) (pow_nonneg ((norm_nonneg _).trans hw) _)
  rw [div_mul_eq_div_div,div_eq_mul_inv (R^3/3)]
  linarith

/-- From a complex displacement and the first two signed Taylor terms,
the magnitude of the normalized derivative drop is controlled at every
degree. The imaginary-direction probe eliminates the mixed quadratic
moment. -/
theorem EndpointViolation.log_drop_two {m : ℕ}
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (u : ℂ) (hu : ‖u‖<1) :
    let D := (rootPoly z).derivative
    let q := reciprocalFamily a ζ
    (m:ℝ)+1 ≤ ‖D.eval ((a:ℂ)-u)‖*Real.exp ((u*(∑j,q j)+u^2*(∑j,q j^2)/2).re+
      (m:ℝ)*‖u‖^3/(3*(1-‖u‖))) := by
  let D := (rootPoly z).derivative
  let q := reciprocalFamily a ζ
  have hDa : D.eval (a:ℂ)≠0 := v.mark_eq ▸ v.simple
  have hsep (w : ℂ) (hw : w∈D.roots) : 1≤dist (a:ℂ) w := by
    simpa only [v.mark_eq] using (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈D.roots := by rw [←hζ]; simp
    rw [show q j=((a:ℂ)-ζ j)⁻¹ by rfl,norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [dist_eq_norm] using hsep _ hj)
  have hDv : D.eval ((a:ℂ)-u)≠0 := by
    intro hz
    have hh := v.outside _ hz
    rw [v.mark_eq,dist_eq_norm,sub_sub_cancel] at hh
    linarith
  have hid := log_probe_identity D (a:ℂ) u hDa hsep hu
  rw [←hζ] at hid
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    ←Finset.sum_neg_distrib] at hid
  have hats j := Borcea.log_drop_two (w:=u*q j) (R:=‖u‖)
    (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hq j)) hu
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hats j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Complex.re_sum,mul_pow,←Finset.sum_div,←Finset.mul_sum] at hsum
  have hd : (m:ℝ)+1≤‖D.eval (a:ℂ)‖ := by
    rw [←v.mark_eq,norm_derivative_eq_critical_product]
    have hp : 1≤((rootPoly z).derivative.roots.map (dist (z i))).prod := by
      apply Multiset.one_le_prod
      intro x hx
      obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hx
      exact (v.outside _ (Polynomial.isRoot_of_mem_roots hw)).le
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0≤(m:ℝ)+1 by positivity)]
  have hlog : Real.log ‖D.eval (a:ℂ)‖-Real.log ‖D.eval ((a:ℂ)-u)‖ ≤
      (u*(∑j,q j)+u^2*(∑j,q j^2)/2).re+(m:ℝ)*‖u‖^3/(3*(1-‖u‖)) := by
    rw [hid]
    simpa only [q,reciprocalFamily,div_eq_mul_inv,mul_assoc] using hsum
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub,Real.exp_log (norm_pos_iff.mpr hDa),Real.exp_log (norm_pos_iff.mpr hDv),
    div_le_iff₀ (norm_pos_iff.mpr hDv)] at he
  exact hd.trans (he.trans_eq (mul_comm _ _))

end Borcea


