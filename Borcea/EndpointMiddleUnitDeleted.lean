import Borcea.EndpointMiddlePositiveTail20

namespace Borcea
open BorceaVariance MeasureTheory

private theorem middle_factor_six {x : ℝ} (hx : 0≤x) (h2u : x≤2) :
    x≤Real.exp (x-1-(x-1)^2/6) := by
  let y := Real.sqrt x
  have h0 : 0≤y := Real.sqrt_nonneg _
  have hu : y≤10/7 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h2 : y^2=x := Real.sq_sqrt hx
  have hy : y≤Real.exp (y-1) := by linarith [Real.add_one_le_exp (y-1)]
  have h := pow_le_pow_left₀ h0 hy 2
  rw [←Real.exp_nat_mul,h2] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  have hb : (y+1)^2≤6 := by nlinarith only [pow_le_pow_left₀ (by positivity : 0≤y+1) (by linarith : y+1≤17/7) 2]
  rw [←h2]
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (y-1))]

/-- Quadratic decay for a deleted product up to unit radius. -/
theorem middle_deleted_decay_unit {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu1 : u≤1) (hmean : ∑ j, ‖1-(u:ℂ)*q j‖ ≤ m) :
    directMajorant q u 1 ≤ (∑ j,‖q j‖^2)*4*
      Real.exp (-(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/6) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  let F (j : Fin m) := f j-1-(f j-1)^2/6
  let E := -(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/6
  have hmax j : f j ≤ 2 := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    linarith [mul_le_of_le_one_right hu (hq j)]
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have diff (j : Fin m) : F j =
      (4/3)*(f j-1) - (u^2*‖q j‖^2-2*u*(q j).re)/6 := by dsimp only [F]; linarith only [sq j]
  have hsum : ∑ j,F j ≤ E := by
    simp only [diff,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ∑ j,f j ≤ (m:ℝ) at hmean
    dsimp only [E]; linarith only [hmean]
  have hexp : Real.exp (7/6:ℝ) ≤ 4 :=
    by
      have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/6) (by norm_num)
      have hh := mul_le_mul Real.exp_one_lt_three.le h (Real.exp_nonneg _) (by norm_num)
      rw [←Real.exp_add] at hh
      norm_num at hh ⊢
      linarith only [hh]
  have hdel (j : Fin m) : (∏ k ∈ Finset.univ.erase j, f k) ≤ 4*Real.exp E := by
    have hlo : -(7/6:ℝ) ≤ F j := by
      have h0 : 0≤f j := norm_nonneg _
      dsimp only [F]; nlinarith only [mul_nonneg h0 (sub_nonneg.mpr (hmax j)),h0]
    have hs := Finset.sum_erase_add Finset.univ F (Finset.mem_univ j)
    have h := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤f k))
      (fun k _ => (middle_factor_six (norm_nonneg _) (hmax k) : f k≤Real.exp (F k)))
    rw [←Real.exp_sum] at h
    apply h.trans
    calc
      _ ≤ Real.exp (7/6+E) := Real.exp_le_exp.mpr (by linarith only [hs,hsum,hlo])
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  rw [mul_assoc,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdel j) (sq_nonneg _))

end Borcea
