import Borcea.EndpointMiddleDecay
import Borcea.EndpointInnerHighIntegral

namespace Borcea
open BorceaVariance MeasureTheory

private theorem compact_factor_fourteen {x : ℝ} (hx : 0≤x) (h7 : x≤7) :
    x≤Real.exp (x-1-(x-1)^2/14) := by
  let y := Real.sqrt x
  have h0 : 0≤y := Real.sqrt_nonneg _
  have hu : y≤8/3 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h2 : y^2=x := Real.sq_sqrt hx
  have hy : y≤Real.exp (y-1) := by linarith [Real.add_one_le_exp (y-1)]
  have h := pow_le_pow_left₀ h0 hy 2
  rw [←Real.exp_nat_mul,h2] at h
  apply h.trans (Real.exp_le_exp.mpr _)
  have hb : (y+1)^2≤14 := by nlinarith only [pow_le_pow_left₀ (by positivity : 0≤y+1) (by linarith : y+1≤11/3) 2]
  rw [←h2]
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (y-1))]

/-- Dropping one factor costs at most exp(15/14) in the quadratic
penalty on the compact interval. -/
theorem compact_deleted_decay {m : ℕ} (q : Fin m → ℂ) (hq : ∀ j, ‖q j‖≤1)
    {u : ℝ} (hu : 0≤u) (hu6 : u≤6) (hmean : ∑ j, ‖1-(u:ℂ)*q j‖ ≤ m) :
    directMajorant q u 1 ≤ (∑ j,‖q j‖^2)*3*
      Real.exp (-(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/14) := by
  let f (j : Fin m) := ‖1-(u:ℂ)*q j‖
  let F (j : Fin m) := f j-1-(f j-1)^2/14
  let E := -(u^2*(∑ j,‖q j‖^2)-2*u*∑j,(q j).re)/14
  have hmax j : f j ≤ 7 := by
    apply (norm_sub_le (1:ℂ) ((u:ℂ)*q j)).trans
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg hu]
    linarith [mul_le_of_le_one_right hu (hq j)]
  have sq j : (f j)^2=1-2*u*(q j).re+u^2*‖q j‖^2 := by
    dsimp only [f]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    ring
  have diff (j : Fin m) : F j =
      (8/7)*(f j-1) - (u^2*‖q j‖^2-2*u*(q j).re)/14 := by dsimp only [F]; linarith only [sq j]
  have hsum : ∑ j,F j ≤ E := by
    simp only [diff,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    change ∑ j,f j ≤ (m:ℝ) at hmean
    dsimp only [E]; linarith only [hmean]
  have hexp : Real.exp (15/14:ℝ) ≤ 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [Real.log_three_gt_d9])
  have hdel (j : Fin m) : (∏ k ∈ Finset.univ.erase j, f k) ≤ 3*Real.exp E := by
    have hlo : -(15/14:ℝ) ≤ F j := by
      have h0 : 0≤f j := norm_nonneg _
      dsimp only [F]; nlinarith only [mul_nonneg h0 (sub_nonneg.mpr (hmax j)),h0]
    have hs := Finset.sum_erase_add Finset.univ F (Finset.mem_univ j)
    have h := Finset.prod_le_prod (s:=Finset.univ.erase j) (fun k _ => (norm_nonneg _ : 0≤f k))
      (fun k _ => (compact_factor_fourteen (norm_nonneg _) (hmax k) : f k≤Real.exp (F k)))
    rw [←Real.exp_sum] at h
    apply h.trans
    calc
      _ ≤ Real.exp (15/14+E) := Real.exp_le_exp.mpr (by linarith only [hs,hsum,hlo])
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  unfold directMajorant
  simp only [Complex.ofReal_one,mul_one]
  rw [mul_assoc,Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hdel j) (sq_nonneg _))

theorem compact_rescale_majorant {m : ℕ} (q : Fin m → ℂ) (h : ℝ) :
    h^2*(∫ t in (0:ℝ)..1, t*directMajorant q h t) =
      ∫ u in (0:ℝ)..h, u*directMajorant q u 1 := by
  have hsc := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1)
    (fun u : ℝ => u*directMajorant q u 1) h
  simp only [mul_zero,mul_one,smul_eq_mul] at hsc
  have hid (t : ℝ) : h*t*directMajorant q (h*t) 1 = h*(t*directMajorant q h t) := by
    simp [directMajorant,Complex.ofReal_mul,mul_assoc]
  simp_rw [hid] at hsc
  rw [intervalIntegral.integral_const_mul] at hsc
  rw [←hsc]; ring

theorem compact_exp_neg_six : Real.exp (-(6:ℝ)) ≤ 1/380 := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (380:ℝ) ≤ (27/10:ℝ)^6 := by norm_num
    _ ≤ (Real.exp 1)^6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

theorem compact_late_gaussian {A u v : ℝ} (hu : 6≤A*u^2/42) :
    (∫ t in u..v, t*(A*3*Real.exp (-t^2*A/42))) ≤ 63/380 := by
  let F (t : ℝ) := -63*Real.exp (-t^2*A/42)
  have dF (t : ℝ) : HasDerivAt F (t*(A*3*Real.exp (-t^2*A/42))) t := by
    have h := (((((hasDerivAt_id t).pow 2).neg.mul_const A).div_const 42).exp).const_mul (-63)
    convert h using 1 <;> first | rfl | (dsimp [F]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
    ((by fun_prop : Continuous (fun t : ℝ => t*(A*3*Real.exp (-t^2*A/42)))).intervalIntegrable _ _)]
  have he := (Real.exp_le_exp.mpr (show -u^2*A/42 ≤ -6 by linarith only [hu])).trans compact_exp_neg_six
  dsimp only [F]
  linarith only [he,Real.exp_pos (-v^2*A/42)]

end Borcea
