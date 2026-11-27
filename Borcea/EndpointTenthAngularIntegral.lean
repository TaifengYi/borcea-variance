import Borcea.EndpointSmallAngularIntegral

namespace Borcea
open Set MeasureTheory

private theorem tenth_late_moment {X : ℝ} (hx : 0 < X)
    (H D : ℝ) (hh : 1-H=D/X) (hE : Real.exp (-(15/100*D)) ≤ 1/375) :
    (∫ t in (1/2:ℝ)..H, Real.exp (-(15/100*X)*(1-t))) ≤
      (1/375)/(15/100*X) := by
  let d := 15/100*X
  have hd : 0 < d := by dsimp [d]; positivity
  let F (t : ℝ) := Real.exp (-d*(1-t))/d
  have dF (t : ℝ) : HasDerivAt F (Real.exp (-d*(1-t))) t := by
    have he := ((((hasDerivAt_id t).const_sub 1).const_mul (-d)).exp).div_const d
    convert he using 1 <;> first | rfl | (dsimp [F]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-d*(1-t)))).intervalIntegrable _ _)]
  have hz : -d*(1-H) = -(15/100*D) := by rw [hh]; dsimp [d]; field_simp
  have he : 0 ≤ F (1/2) := by dsimp [F]; positivity
  exact (sub_le_self _ he).trans (div_le_div_of_nonneg_right (hz ▸ hE) hd.le)

theorem endpoint_tenth_angular_integral_at {X D : ℝ} (hX : 1000 ≤ X) (hD : 0≤D) (hD1 : D≤64)
    (hE : Real.exp (-(15/100*D)) ≤ 1/375) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 (1-D/X)))
    (hearly : ∀ t ∈ Icc 0 (1/2), f t ≤ Real.exp (-(X*(30/1000*t+30/100*t^2))))
    (hlate : ∀ t ∈ Icc (1/2) (1-D/X), f t ≤ Real.exp (-(30/100*X*t*(1-t)))) :
    X/(9/10)*(∫ t in (0:ℝ)..(1-D/X), t*f t) ≤ 69/100 ∧
      f (1-D/X) ≤ 1/375 := by
  let H := 1-D/X
  let s := Real.sqrt X
  let b := 177/100*s
  have hx : 0 < X := by linarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s^2=X := Real.sq_sqrt hx.le
  have hs31 : 31 ≤ s := by nlinarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hH : 1/2 ≤ H := by dsimp [H]; rw [le_sub_comm,div_le_iff₀ hx]; linarith
  have hH1 : H ≤ 1 := sub_le_self _ (by positivity)
  have hh : 1-H=D/X := by dsimp [H]; ring
  have hft : ContinuousOn (fun t : ℝ => t*f t) (Icc 0 H) := continuousOn_id.mul hf
  have he0 := (hft.mono (Icc_subset_Icc le_rfl hH)).intervalIntegrable_of_Icc (μ:=volume)
    (by norm_num : (0:ℝ)≤1/2)
  have he1 := (hft.mono (Icc_subset_Icc (show (0:ℝ)≤1/2 by norm_num) le_rfl)).intervalIntegrable_of_Icc
    (μ:=volume) hH
  have hExp : Real.exp (5/8:ℝ) ≤ 15/8 := by
    apply le_of_pow_le_pow_left₀ (by decide : 8≠0) (by norm_num)
    rw [←Real.exp_nat_mul]
    have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith [Real.exp_one_lt_d9]) 5
    rw [←Real.exp_nat_mul] at hh; norm_num at hh ⊢; linarith
  have h0 (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1/2)) : t*f t ≤ t*((15/8)*Real.exp (-b*t)) := by
    apply mul_le_mul_of_nonneg_left _ ht.1
    apply (hearly t ht).trans
    have hlin : 31*s*t ≤ X*t := by
      rw [←hs,sq]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs31 hs0) ht.1
    calc
      _ ≤ Real.exp (5/8+(-b*t)) := Real.exp_le_exp.mpr (by
        dsimp only [b]; nlinarith only [sq_nonneg (s*t-7/5),hlin,show s^2*t^2=X*t^2 by rw [hs]])
      _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
  have hearlyI := (intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1/2) he0
    ((by fun_prop : Continuous (fun t : ℝ => t*((15/8)*Real.exp (-b*t)))).intervalIntegrable _ _) h0).trans
    (endpoint_scaled_linear_moment hb)
  have hlate' (t : ℝ) (ht : t ∈ Icc (1/2:ℝ) H) :
      f t ≤ Real.exp (-(15/100*X)*(1-t)) := by
    apply (hlate t ht).trans
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr ht.1)) (sub_nonneg.mpr (ht.2.trans hH1))
    nlinarith only [h]
  have hlI := (intervalIntegral.integral_mono_on (μ:=volume) hH he1
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-(15/100*X)*(1-t)))).intervalIntegrable _ _)
    (fun t ht => (mul_le_mul_of_nonneg_left (hlate' t ht) (by linarith only [ht.1])).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (ht.2.trans hH1)))).trans (tenth_late_moment hx H D hh hE)
  constructor
  · change X/(9/10)*(∫ t in (0:ℝ)..H, t*f t) ≤ 69/100
    rw [← intervalIntegral.integral_add_adjacent_intervals he0 he1]
    apply (mul_le_mul_of_nonneg_left (add_le_add hearlyI hlI) (by positivity : 0 ≤ X/(9/10))).trans
    have hb2 : b^2=(177/100)^2*X := by dsimp [b]; rw [mul_pow,hs]
    rw [hb2]
    field_simp
    nlinarith
  · apply (hlate' H ⟨hH,le_rfl⟩).trans
    have h : -(15/100*X)*(1-H) = -(15/100*D) := by rw [hh]; field_simp
    rw [h]; exact hE.trans (by norm_num)

end Borcea
