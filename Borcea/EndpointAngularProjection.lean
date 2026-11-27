import Borcea.EndpointSignedAngularDenominator

namespace Borcea

/-- A signed quadratic projection controls the third angular moment when
the imaginary part of the second reciprocal moment is large. -/
theorem projected_angular_third_bound {m : ℕ} (q : Fin m→ℂ) (hq : ∀j,‖q j‖≤1) :
    let W := ∑j,‖q j‖^2
    let J := ∑j,(q j).im^2
    let R := ∑j,(q j).re
    let Q := ∑j,(q j)^2;
    -(∑j,(q j).re*(q j).im^2) ≤ (9/25)*((m:ℝ)-W-R)+(4/25+9/16)*(W-J)+J-(3/4)*|Q.im| := by
  intro W J R Q
  let sign : ℝ := if 0≤Q.im then 1 else -1
  have sign2 : sign^2=1 := by dsimp [sign]; split <;> norm_num
  have hsign : sign*Q.im=|Q.im| := by dsimp [sign]; split_ifs with h <;> simp [abs_of_nonneg,abs_of_neg,h,lt_of_not_ge]
  have atom (x y N : ℝ) (he : x^2+y^2=N) (hn : N≤1) :
      -(x*y^2)≤(9/25)*(1-N-x)+(4/25)*x^2+(y-(3/4)*x)^2 := by
    have x1 : x≤1 := by nlinarith only [he,hn,sq_nonneg y,sq_nonneg (x-1)]
    have yp : (y+(3/4)*x)^2≤(5/4:ℝ)^2 := by
      nlinarith only [he,hn,sq_nonneg (x-(3/4)*y)]
    have hp : |y+(3/4)*x|≤5/4 := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) (by decide : (2:ℕ)≠0)).mp
      rwa [sq_abs]
    let v := y-(3/4)*x
    have big : -(x*v*(y+(3/4)*x)) ≤ |x*v| *(5/4) := by
      apply (neg_le_abs _).trans
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    have young : (4/5)*|x*v|≤(4/25)*x^2+v^2 := by
      rw [abs_mul]
      nlinarith only [sq_nonneg ((2/5)*|x|-|v|),sq_abs x,sq_abs v]
    have radial := mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr hn)
    have he' := congrArg (fun t : ℝ=>x*t) he
    dsimp only [v] at big young
    nlinarith only [big,young,radial,he']
  have per (j : Fin m) : -((q j).re*(q j).im^2) ≤
      (9/25)*(1-‖q j‖^2-(q j).re)+(4/25+9/16)*(‖q j‖^2-(q j).im^2)+(q j).im^2
        -(3/4)*sign*((q j)^2).im := by
    have N : (q j).re^2+(q j).im^2=‖q j‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    have h := atom (q j).re (sign*(q j).im) (‖q j‖^2)
      (by rw [mul_pow,sign2,one_mul]; exact N) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2)
    simp only [sq,Complex.mul_im] at *
    nlinarith only [h,N,congrArg (fun t : ℝ=>t*((q j).im*(q j).im)) sign2,
      congrArg (fun t : ℝ=>t*(q j).re*((q j).im*(q j).im)) sign2]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => per j)
  dsimp only [W,J,R,Q] at *
  simp only [Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,←Complex.im_sum] at h
  rw [←hsign]
  linarith only [h]

end Borcea
