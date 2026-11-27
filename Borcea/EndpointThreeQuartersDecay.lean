import Borcea.EndpointBridgeHalfDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace Borcea
open BorceaVariance MeasureTheory

private theorem compact_factor_four {x : ℝ} (hx : 0≤x) (hu : x≤7/4) :
    x≤Real.exp (x-1-(x-1)^2/4) := by
  by_cases zero : x=0
  · rw [zero];positivity
  have hp : 0<x := lt_of_le_of_ne hx (Ne.symm zero)
  rw [←Real.log_le_iff_le_exp hp]
  by_cases large : 1≤x
  · have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg large)
    rw [Real.sinh_log hp] at h
    have eq : (x-x⁻¹)/2=x-1-(x-1)^2/(2*x) := by field_simp;ring
    rw [eq] at h
    linarith only [h,div_le_div_of_nonneg_left (sq_nonneg (x-1)) (by positivity : 0<2*x) (by linarith only [hu] : 2*x≤4)]
  · let t := 1-x
    have ht : 0≤t := by dsimp [t];linarith
    have ht1 : t<1 := by dsimp [t];linarith
    have p : 0<1-t := by linarith
    have H := Real.le_log_one_add_of_nonneg (div_nonneg ht p.le : 0≤t/(1-t))
    rw [show 1+t/(1-t)=(1-t)⁻¹ by field_simp;ring,Real.log_inv] at H
    have eq : 2*(t/(1-t))/(t/(1-t)+2)=2*t/(2-t) := by
      field_simp [show 2-t≠0 by linarith];ring
    rw [eq] at H
    have h : t+t^2/2≤2*t/(2-t) := by
      rw [le_div_iff₀ (by linarith only [ht1])]
      nlinarith only [pow_nonneg ht 3]
    rw [show 1-t=x by dsimp [t];ring] at H
    dsimp only [t] at h H
    nlinarith only [H,h,sq_nonneg (1-x)]

/-- On the disk of radius three quarters the quadratic penalty has denominator four. -/
theorem compact_three_quarters_deleted_decay {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu6 : u≤3/4) (hmean : ∑ j, ‖1-(u:ℂ)*q j‖ ≤ m) :
    directMajorant q u 1 ≤ (∑ j,‖q j‖^2)*3*
      Real.exp (-(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/4) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  let F (j : Fin m) := f j-1-(f j-1)^2/4
  let E := -(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/4
  have hmax j : f j ≤ 7/4 := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    linarith [mul_le_of_le_one_right hu (hq j)]
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have diff (j : Fin m) : F j =
      (3/2)*(f j-1) - (u^2*‖q j‖^2-2*u*(q j).re)/4 := by dsimp only [F]; linarith only [sq j]
  have hsum : ∑ j,F j ≤ E := by
    simp only [diff,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ∑ j,f j ≤ (m:ℝ) at hmean
    dsimp only [E]; linarith only [hmean]
  have hexp : Real.exp (1:ℝ) ≤ 3 := (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)≤1)).trans Real.exp_one_lt_three.le
  have hdel (j : Fin m) : (∏ k ∈ Finset.univ.erase j, f k) ≤ 3*Real.exp E := by
    have hlo : -(1:ℝ) ≤ F j := by
      have h0 : 0≤f j := norm_nonneg _
      have hh := norm_sub_norm_le (1:ℂ) ((u:ℂ)*q j)
      rw [norm_one,norm_mul,Complex.norm_of_nonneg hu] at hh
      have hl : 1/4≤f j := by dsimp only [f]; linarith only [hh,hu6,mul_le_of_le_one_right hu (hq j)]
      dsimp only [F]; nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (hmax j)),hl]
    have hs := Finset.sum_erase_add Finset.univ F (Finset.mem_univ j)
    have h := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤f k))
      (fun k _ => (compact_factor_four (norm_nonneg _) (hmax k) : f k≤Real.exp (F k)))
    rw [←Real.exp_sum] at h
    apply h.trans
    calc
      _ ≤ Real.exp (1+E) := Real.exp_le_exp.mpr (by linarith only [hs,hsum,hlo])
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  rw [mul_assoc,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdel j) (sq_nonneg _))

end Borcea
