import Borcea.EndpointMiddleDecay

namespace Borcea
open Set BorceaVariance

/-- The logarithmic cost of a factor whose modulus does not exceed R. -/
theorem reciprocal_factor_penalty {R x : ℝ} (hR : 1≤R) (hx : 0≤x) (hxR : x≤R) :
    x≤Real.exp (x-1-(x-1)^2/(2*R)) := by
  rcases eq_or_lt_of_le hx with e | hp
  · rw [← e]; exact (Real.exp_pos _).le
  let f (t : ℝ) := t-1-(t-1)^2/(2*R)-Real.log t
  have hr : 0<R := by linarith only [hR]
  have hd {t : ℝ} (ht : 0<t) :
      HasDerivAt f ((t-1)*(R-t)/(R*t)) t := by
    have h := (hasDerivAt_id t).sub_const 1
    apply ((h.sub ((h.fun_pow 2).div_const (2*R))).sub (Real.hasDerivAt_log ht.ne')).congr_deriv
    dsimp; field_simp; ring
  have hbase : f 1=0 := by simp [f]
  have cont {S : Set ℝ} (hS : ∀t∈S,0<t) : ContinuousOn f S :=
    fun t ht => (hd (hS t ht)).continuousAt.continuousWithinAt
  have diff {S : Set ℝ} (hS : ∀t∈S,0<t) : DifferentiableOn ℝ f (interior S) :=
    fun t ht => (hd (hS t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hf : 0≤f x := by
    rw [←hbase]
    by_cases h1 : 1≤x
    · have hS (t : ℝ) (ht : t∈Icc 1 R) : 0<t := by linarith only [ht.1]
      have hm : MonotoneOn f (Icc 1 R) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cont hS) (diff hS)
        intro t ht
        have hmem := interior_subset ht
        rw [(hd (hS t hmem)).deriv]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hmem.1) (sub_nonneg.mpr hmem.2)) (mul_nonneg hr.le (hS t hmem).le)
      exact hm ⟨le_rfl,hR⟩ ⟨h1,hxR⟩ h1
    · have h1' := le_of_not_ge h1
      have hS (t : ℝ) (ht : t∈Icc x 1) : 0<t := hp.trans_le ht.1
      have hm : AntitoneOn f (Icc x 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cont hS) (diff hS)
        intro t ht
        have hmem := interior_subset ht
        rw [(hd (hS t hmem)).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmem.2)
          (sub_nonneg.mpr (hmem.2.trans hR))) (mul_nonneg hr.le (hS t hmem).le)
      exact hm ⟨le_rfl,h1'⟩ ⟨h1',le_rfl⟩ h1'
  apply (Real.log_le_iff_le_exp hp).mp
  exact sub_nonneg.mp hf

/-- Sharp second-order log penalty from the median-segment first-moment
budget, preserving the integration radius in the denominator. -/
theorem reciprocal_segment_decay {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hmean : ∑j,‖1-(u:ℂ)*q j‖≤m) :
    ‖∏j,(1-(u:ℂ)*q j)‖≤Real.exp (-(u^2*(∑j,‖q j‖^2)-2*u*∑j,(q j).re)/(2*(1+u))) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  have hmax j : f j≤1+u := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    exact add_le_add_right (mul_le_of_le_one_right hu (hq j)) _
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  let R := 2*(1+u)
  have hr : 0<R := by dsimp [R]; positivity
  have diff j : f j-1-(f j-1)^2/R = (1+2/R)*(f j-1)-(u^2*‖q j‖^2-2*u*(q j).re)/R := by
    apply (mul_right_cancel₀ hr.ne')
    field_simp
    linarith only [sq j]
  have hp := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => norm_nonneg (1-(u:ℂ)*q j))
    (fun j _ => reciprocal_factor_penalty (show 1≤1+u by linarith) (norm_nonneg _) (hmax j))
  rw [norm_prod]
  apply hp.trans
  rw [←Real.exp_sum]
  apply Real.exp_le_exp.mpr
  change (∑j,(f j-1-(f j-1)^2/R))≤ -(u^2*(∑j,‖q j‖^2)-2*u*∑j,(q j).re)/R
  simp only [diff,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change ∑j,f j≤(m:ℝ) at hmean
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0≤1+2/R by positivity) (sub_nonpos.mpr hmean)
  rw [neg_div]
  linarith only [hh]

end Borcea
