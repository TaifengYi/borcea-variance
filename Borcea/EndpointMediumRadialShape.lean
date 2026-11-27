import Borcea.EndpointThreeQuartersDecay

namespace Borcea.MediumShape
open BorceaVariance

private theorem factor_exp {x c : ℝ} (hx : 0≤x) (hc : 0≤c) (hc1 : c≤1) (hu : c*x≤1) :
    x≤Real.exp (x-1-c*(x-1)^2/2) := by
  by_cases zero : x=0
  · rw [zero];positivity
  have hp : 0<x := lt_of_le_of_ne hx (Ne.symm zero)
  rw [←Real.log_le_iff_le_exp hp]
  by_cases large : 1≤x
  · have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg large)
    rw [Real.sinh_log hp] at h
    have eq : (x-x⁻¹)/2=x-1-(x-1)^2/(2*x) := by field_simp;ring
    rw [eq] at h
    have H : c*(x-1)^2/2≤(x-1)^2/(2*x) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg (x-1))]
    linarith only [h,H]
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
    nlinarith only [H,h,mul_le_mul_of_nonneg_right hc1 (sq_nonneg (1-x))]


/-- The radial and angular remainders in the triangle inequality control
the same squared displacement at every point of the marked segment. -/
theorem factor_shape (A : ℂ) {a t c : ℝ} (ha : 0≤a) (hA : ‖A‖≤a)
    (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c)
    (h₁ : c*(1+a*t)≤1) (h₂ : c*t*(1+a)≤1-t) :
    ‖1-(t:ℂ)*A‖≤Real.exp (t*(‖1-A‖-1)-c*t^2*‖A‖^2/2) := by
  let z := 1-(t:ℂ)*A
  let r := ‖z‖
  let h := 1-t
  let v := ‖z-(h:ℂ)‖
  have hr : 0≤r := norm_nonneg _
  have hv : 0≤v := norm_nonneg _
  have hh : 0≤h := sub_nonneg.mpr ht1
  have hvEq : v=t*‖1-A‖ := by
    dsimp only [v,z,h]
    rw [show 1-(t:ℂ)*A-((1-t:ℝ):ℂ)=(t:ℂ)*(1-A) by push_cast;ring,
      norm_mul,Complex.norm_of_nonneg ht]
  have hrb : r≤1+a*t := by
    have H := norm_sub_le (1:ℂ) ((t:ℂ)*A)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg ht] at H
    change ‖1-(t:ℂ)*A‖≤_;linarith only [H,mul_le_mul_of_nonneg_left hA ht]
  have hvb : v≤t*(1+a) := by
    rw [hvEq];apply mul_le_mul_of_nonneg_left _ ht
    have H := norm_sub_le (1:ℂ) A
    rw [norm_one] at H
    exact H.trans (add_le_add_right hA 1)
  have hd : 0≤h+v-r := by
    have H := norm_add_le (h:ℂ) (z-(h:ℂ))
    rw [add_sub_cancel,Complex.norm_of_nonneg hh] at H
    linarith only [H]
  have u : 0≤r-z.re := sub_nonneg.mpr (Complex.re_le_norm _)
  have sqv : v^2=r^2-2*h*z.re+h^2 := by
    dsimp only [v,r];simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero];ring
  have he : (h+v-r)*(v+r-h)=2*h*(r-z.re) := by nlinarith only [sqv]
  have hb : c*(v+r-h)≤2*h := by
    dsimp only [h]
    nlinarith only [h₂,mul_le_mul_of_nonneg_left hvb hc,mul_le_mul_of_nonneg_left hrb hc]
  have hang : c*(r-z.re)≤h+v-r := by
    by_cases zero : h=0
    · have htEq : t=1 := by dsimp only [h] at zero;linarith
      have hz : c=0 := by rw [htEq] at h₂;nlinarith only [h₂,hc,mul_nonneg hc ha]
      simpa only [hz,zero_mul] using hd
    · apply (mul_le_mul_iff_right₀ (show 0<2*h by exact mul_pos (by norm_num) (lt_of_le_of_ne hh (Ne.symm zero)))).mp
      nlinarith only [mul_le_mul_of_nonneg_left hb hd,congrArg (fun x : ℝ=>c*x) he]
  have hz : t^2*‖A‖^2=(r-1)^2+2*(r-z.re) := by
    have eq : ‖1-z‖^2=r^2-2*z.re+1 := by
      dsimp only [r];simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,
        Complex.sub_im,Complex.one_im,zero_sub];ring
    rw [show 1-z=(t:ℂ)*A by dsimp [z];ring,norm_mul,Complex.norm_of_nonneg ht] at eq
    nlinarith only [eq]
  have hc1 : c≤1 := by nlinarith only [h₁,mul_nonneg hc (mul_nonneg ha ht)]
  have H := factor_exp hr hc hc1 ((mul_le_mul_of_nonneg_left hrb hc).trans h₁)
  apply H.trans (Real.exp_le_exp.mpr _)
  rw [hvEq] at hang
  dsimp only [h] at hang
  nlinarith only [hang,congrArg (fun x : ℝ=>c*x) hz]

end Borcea.MediumShape
