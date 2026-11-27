import Borcea.EndpointMediumRadialShape

namespace Borcea.MediumShape
open BorceaVariance

/-- A single radial coefficient bounds both the full product and the
sum of products with one reciprocal factor removed. -/
theorem product_shape {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {a t c : ℝ} (ha : 0≤a) (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c)
    (hc₁ : c*(1+a*t)≤1) (hc₂ : c*t*(1+a)≤1-t)
    (hmean : ∑j,‖1-(a:ℂ)*q j‖≤m) (hloss : t+c*t^2*a^2/2≤1) :
    let W := ∑j, ‖q j‖^2
    ‖originProduct q a t‖≤Real.exp (-c*t^2*a^2*W/2) ∧
      directMajorant q a t≤W*(3*Real.exp (-c*t^2*a^2*W/2)) := by
  let F j := ‖1-(a:ℂ)*(t:ℂ)*q j‖
  let E j := t*(‖1-(a:ℂ)*q j‖-1)-(c*t^2*a^2/2)*‖q j‖^2
  let W := ∑j, ‖q j‖^2
  let B := -c*t^2*a^2*W/2
  have point j : F j ≤ Real.exp (E j) := by
    have hA : ‖(a:ℂ)*q j‖≤a := by rw [norm_mul,Complex.norm_of_nonneg ha];exact mul_le_of_le_one_right ha (hq j)
    have h := factor_shape ((a:ℂ)*q j) ha hA ht ht1 hc hc₁ hc₂
    rw [norm_mul,Complex.norm_of_nonneg ha] at h
    dsimp only [E,F]
    rw [show (a:ℂ)*(t:ℂ)*q j=(t:ℂ)*((a:ℂ)*q j) by ring]
    convert h using 2 <;> ring
  have total : ∑j,E j≤B := by
    dsimp only [E,B,W]
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_left hmean ht]
  have lost j : -(1:ℝ)≤E j := by
    have hb : ‖q j‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (hq j) 2
    dsimp only [E]
    nlinarith only [mul_nonneg ht (norm_nonneg (1-(a:ℂ)*q j)),
      mul_le_mul_of_nonneg_left hb (show 0≤c*t^2*a^2 by positivity),hloss]
  have prod (s : Finset (Fin m)) : ∏j∈s,F j≤Real.exp (∑ j∈s,E j) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>point j)
  change _≤Real.exp B ∧ _≤W*(3*Real.exp B)
  constructor
  · simp only [originProduct,QuadraticTangZhang.originProduct,norm_prod]
    exact (prod Finset.univ).trans (Real.exp_le_exp.mpr total)
  · have del j : ∏k∈Finset.univ.erase j,F k≤3*Real.exp B := by
      have hh := Finset.sum_erase_add Finset.univ E (Finset.mem_univ j)
      apply (prod _).trans ((Real.exp_le_exp.mpr (show ∑k∈Finset.univ.erase j,E k≤1+B by linarith only [hh,total,lost j])).trans _)
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
    dsimp only [W]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (del j) (sq_nonneg _))

end Borcea.MediumShape
