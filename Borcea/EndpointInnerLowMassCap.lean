import Borcea.EndpointFockExp
import Borcea.EndpointInnerLowMassData

namespace Borcea.InnerRadial
open FiniteCells

private theorem fall {x y : ℝ} (h1 : 1≤x) (hxy : x≤y) :
    y*Real.exp (-y) ≤ x*Real.exp (-x) := by
  have H := Real.add_one_le_exp (y-x)
  have e : y ≤ x*Real.exp (y-x) := by
    nlinarith only [mul_le_mul_of_nonneg_left H (zero_le_one.trans h1),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxy)]
  calc y*Real.exp (-y) ≤ (x*Real.exp (y-x))*Real.exp (-y) :=
        mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
       _ = x*Real.exp (-x) := by rw [mul_assoc,←Real.exp_add];congr 2;ring

private theorem rise {x y : ℝ} (hy : 0≤y) (hxy : x≤y) (h1 : y≤1) :
    x*Real.exp (-x) ≤ y*Real.exp (-y) := by
  have H := Real.add_one_le_exp (x-y)
  have e : x ≤ y*Real.exp (x-y) := by
    nlinarith only [mul_le_mul_of_nonneg_left H hy,
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxy)]
  calc x*Real.exp (-x) ≤ (y*Real.exp (x-y))*Real.exp (-x) :=
        mul_le_mul_of_nonneg_right e (Real.exp_pos _).le
       _ = y*Real.exp (-y) := by rw [mul_assoc,←Real.exp_add];congr 2;ring

theorem massCap_sound (I : Interval) (f : ℚ) {Y : ℝ} (hI : I.Contains Y)
    (hp : 0≤(I.lo:ℝ)) (guard : -I.hi*f<1024) :
    Y*Real.exp (-Y*(f:ℝ)) ≤ (massCap I f:ℝ) := by
  have yp := hp.trans hI.1
  have hi := yp.trans hI.2
  have eu (x : ℚ) (hx : -x*f<1024) : Real.exp (-(x:ℝ)*(f:ℝ)) ≤ (FockArithmetic.expUp (-x*f):ℝ) := by
    simpa only [Rat.cast_neg,Rat.cast_mul] using FockArithmetic.expUp_sound (-x*f) hx
  unfold massCap
  split_ifs with ff lo high
  · have f0 : (f:ℝ)≤0 := Rat.cast_nonpos.mpr ff
    push_cast
    exact mul_le_mul hI.2 ((Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonpos_right hI.2 f0])).trans (eu _ guard))
      (Real.exp_pos _).le hi
  all_goals have f0 : 0<(f:ℝ) := Rat.cast_pos.mpr (lt_of_not_ge ff)
  · push_cast
    have lo' : 1≤(I.lo:ℝ)*(f:ℝ) := by exact_mod_cast lo
    have H := fall lo' (mul_le_mul_of_nonneg_right hI.1 f0.le)
    have e : Y*Real.exp (-Y*(f:ℝ)) ≤ (I.lo:ℝ)*Real.exp (-(I.lo:ℝ)*(f:ℝ)) :=
      (mul_le_mul_iff_left₀ f0).mp (by simp only [neg_mul]; nlinarith only [H])
    exact e.trans (mul_le_mul_of_nonneg_left (eu _ (by
      have h : 0≤I.lo*f := mul_nonneg (Rat.cast_nonneg.mp hp) (lt_of_not_ge ff).le
      linarith)) hp)
  · push_cast
    have hi' : (I.hi:ℝ)*(f:ℝ)≤1 := by exact_mod_cast high
    have H := rise (mul_nonneg hi f0.le) (mul_le_mul_of_nonneg_right hI.2 f0.le) hi'
    have e : Y*Real.exp (-Y*(f:ℝ)) ≤ (I.hi:ℝ)*Real.exp (-(I.hi:ℝ)*(f:ℝ)) :=
      (mul_le_mul_iff_left₀ f0).mp (by simp only [neg_mul]; nlinarith only [H])
    exact e.trans (mul_le_mul_of_nonneg_left (eu _ guard) hi)
  · push_cast
    have H := Real.mul_exp_neg_le_exp_neg_one (Y*(f:ℝ))
    have exp1 : Real.exp (-1:ℝ) ≤ 46/125 := by
      rw [Real.exp_neg,←one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      have H := Real.sum_le_exp_of_nonneg (by norm_num : 0≤(1:ℝ)) 8
      norm_num [Finset.sum_range_succ,Nat.factorial] at H
      linarith only [H]
    apply (le_div_iff₀ f0).mpr
    simp only [neg_mul]
    nlinarith only [H.trans exp1]

end Borcea.InnerRadial
