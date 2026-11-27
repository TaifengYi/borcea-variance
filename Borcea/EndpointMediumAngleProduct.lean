import Borcea.EndpointMediumShapeProduct

namespace Borcea.MediumShape
open BorceaVariance

private theorem defect (A : ℂ) {a t c : ℝ} (ha : 0≤a) (hA : ‖A‖≤a)
    (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c) (h₂ : c*t*(1+a)≤1-t) :
    let z := 1-(t:ℂ)*A
    c*(‖z‖-z.re)≤1-t+t*‖1-A‖-‖z‖ := by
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
  simpa only [h,hvEq,r,z] using hang

private theorem factor_angular (A : ℂ) {a t g : ℝ} (ha : 0≤a) (hA : ‖A‖≤a)
    (ht : 0≤t) (ht1 : t≤1) (hg : 0≤g) (hgc : 2*g*(1+a)*(1+a*t)≤1-t) :
    ‖1-(t:ℂ)*A‖-1 ≤ t*(‖1-A‖-1)-g*t*A.im^2 := by
  rcases eq_or_lt_of_le ht with zero|hp
  · simp [←zero]
  let z := 1-(t:ℂ)*A
  let c := 2*g*(1+a*t)/t
  have hc : 0≤c := by dsimp [c];positivity
  have eq : c*t=2*g*(1+a*t) := div_mul_cancel₀ _ hp.ne'
  have h := defect A ha hA ht ht1 hc (by rw [eq]; nlinarith only [hgc])
  change c*(‖z‖-z.re)≤1-t+t*‖1-A‖-‖z‖ at h
  have hb : ‖z‖≤1+a*t := by
    have H := norm_sub_le (1:ℂ) ((t:ℂ)*A)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg ht] at H
    change ‖1-(t:ℂ)*A‖≤_;linarith only [H,mul_le_mul_of_nonneg_left hA ht]
  have hu := sub_nonneg.mpr (Complex.re_le_norm z)
  have hs : (‖z‖-z.re)*(‖z‖+z.re) = (t*A.im)^2 := by
    have e : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
    have f : z.im= -(t*A.im) := by simp [z,Complex.mul_im]
    rw [f] at e;nlinarith only [e]
  have hp' : g*t*A.im^2≤c*(‖z‖-z.re) := by
    apply (mul_le_mul_iff_left₀ hp).mp
    have hprod := mul_le_mul_of_nonneg_left (show ‖z‖+z.re≤2*(1+a*t) by linarith only [hb,Complex.re_le_norm z]) hu
    nlinarith only [mul_le_mul_of_nonneg_left hprod hg,congrArg (fun x:ℝ=>g*x) hs,congrArg (fun x:ℝ=>x*(‖z‖-z.re)) eq]
  change ‖z‖-1≤_; linarith only [h,hp']

private theorem radial_exp {x c : ℝ} (hx : 0≤x) (hc : 0≤c) (hc1 : c≤1) (hu : c*x≤1) :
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



/-- The angular penalty and the second moment of the factor lengths give
a joint bound at any time along the marked radius. -/
theorem product_angle {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a t g k : ℝ} (ha : 0≤a) (ht : 0≤t) (ht1 : t≤1) (hg : 0≤g) (hk : 0≤k)
    (hgc : 2*g*(1+a)*(1+a*t)≤1-t) (hkc : k*(1+a*t)≤1)
    (hme : ∑j,‖1-(a:ℂ)*q j‖≤m) :
    let W := ∑j,‖q j‖^2
    let R := ∑j,(q j).re
    let J := ∑j,(q j).im^2
    ‖originProduct q a t‖≤Real.exp (-((1+k)*g*t*a^2*J) - k/2*((a*t)^2*W-2*a*t*R)) := by
  let F j := ‖1-(a:ℂ)*(t:ℂ)*q j‖
  have diff j : F j-1≤t*(‖1-(a:ℂ)*q j‖-1)-(g*t*a^2)*(q j).im^2 := by
    have hA : ‖(a:ℂ)*q j‖≤a := by rw [norm_mul,Complex.norm_of_nonneg ha];exact mul_le_of_le_one_right ha (hq j)
    have h := factor_angular ((a:ℂ)*q j) ha hA ht ht1 hg hgc
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at h
    dsimp only [F]
    rw [show (a:ℂ)*(t:ℂ)*q j=(t:ℂ)*((a:ℂ)*q j) by ring]
    convert h using 1 <;> ring
  have hD := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>diff j)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hD
  have hk1 : k≤1 := by nlinarith only [hkc,mul_nonneg hk (mul_nonneg ha ht)]
  let E j := (1+k)*(F j-1)-k/2*((a*t)^2*‖q j‖^2-2*a*t*(q j).re)
  have point j : F j≤Real.exp (E j) := by
    have fb : F j≤1+a*t := by
      have h := norm_sub_le (1:ℂ) ((a:ℂ)*(t:ℂ)*q j)
      rw [norm_one,norm_mul,norm_mul,Complex.norm_of_nonneg ha,Complex.norm_of_nonneg ht] at h
      exact h.trans (add_le_add_right (mul_le_of_le_one_right (mul_nonneg ha ht) (hq j)) _)
    have eq : (F j)^2=1+(a*t)^2*‖q j‖^2-2*a*t*(q j).re := by
      dsimp only [F]
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
        Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im];ring
    apply (radial_exp (norm_nonneg _) hk hk1 ((mul_le_mul_of_nonneg_left fb hk).trans hkc)).trans
    apply Real.exp_le_exp.mpr
    dsimp only [E];nlinarith only [congrArg (fun x:ℝ=>k*x) eq]
  have h := Finset.prod_le_prod (s:=Finset.univ) (fun j _=>(norm_nonneg _ : 0≤F j)) (fun j _=>point j)
  rw [←Real.exp_sum] at h
  simp only [originProduct,QuadraticTangZhang.originProduct,norm_prod]
  apply h.trans (Real.exp_le_exp.mpr _)
  simp only [E,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have d := mul_le_mul_of_nonneg_left hme ht
  have hi : (∑j,F j)-(m:ℝ)≤ -(g*t*a^2)*(∑j,(q j).im^2) := by linarith only [hD,d]
  nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤1+k by positivity)]

end Borcea.MediumShape
