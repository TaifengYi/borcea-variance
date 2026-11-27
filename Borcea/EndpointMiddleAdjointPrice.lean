import Borcea.EndpointMiddleAdjointBounds

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- A scalar cubic price for the exact Gaussian adjoint on the normalized
physical ray. Only the complex first moment enters the boundary cost. -/
theorem EndpointViolation.marked_gaussian_adjoint_price {m : ℕ}
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    {W : ℝ} (hW : 0<W)
    (hM : 0≤(∑j,(a:ℂ)*reciprocalFamily a ζ j).re)
    (hQ : 54/100*W≤(∑j,((a:ℂ)*reciprocalFamily a ζ j)^2).re)
    (hN : ‖∑j,((a:ℂ)*reciprocalFamily a ζ j)^2‖≤W) :
    let q := reciprocalFamily a ζ
    85/100 ≤ (23/5)*‖originProduct q a 1‖ +
      (Real.sqrt W+‖∑j,(a:ℂ)*q j‖)*‖jointProduct (fun k => z (i.succAbove k)) q‖/((m:ℝ)+1) +
      (23/5)*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t) := by
  let q := reciprocalFamily a ζ
  let M := ∑j,(a:ℂ)*q j
  let Q := ∑j,((a:ℂ)*q j)^2
  let K := markedGaussianAdjoint M Q
  let V := Real.sqrt W+‖M‖
  let P := ‖originProduct q a 1‖
  let J := ‖jointProduct (fun k => z (i.succAbove k)) q‖
  have hp := v.radius_pos
  have hv : 0≤V := add_nonneg (Real.sqrt_nonneg W) (norm_nonneg M)
  have low := markedGaussianAdjoint_sector M Q hW hM hQ hN
  have up (t : ℝ) (ht : 0≤t) : V*‖K t‖≤23/5 := markedGaussianAdjoint_weight M Q hW hM hQ hN ht
  have hk : Continuous K := continuous_iff_continuousAt.mpr fun t => (markedGaussianAdjoint_deriv M Q t).continuousAt
  have iBound : V*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) ≤
      (23/5)*(∫t in (0:ℝ)..1,t^2*directMajorant q a t) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => V*(t^2*directMajorant q a t*‖K t‖))).intervalIntegrable _ _)
      ((by unfold directMajorant; fun_prop : Continuous (fun t : ℝ => (23/5)*(t^2*directMajorant q a t))).intervalIntegrable _ _)
    intro t ht
    have h := mul_le_mul_of_nonneg_right (up t ht.1) (show 0≤t^2*directMajorant q a t by unfold directMajorant; positivity)
    linarith only [h]
  have h := v.marked_gaussian_adjoint_necessary ζ hζ
  change ‖K 0‖≤P*‖K 1‖+J/((m:ℝ)+1)+a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) at h
  change 85/100≤V*‖K 0‖ at low
  change 85/100≤23/5*P+V*J/((m:ℝ)+1)+23/5*a^3*(∫t in (0:ℝ)..1,t^2*directMajorant q a t)
  rw [mul_div_assoc]
  nlinarith only [low,mul_le_mul_of_nonneg_left h hv,
    mul_le_mul_of_nonneg_right (up 1 (by norm_num)) (show 0≤P from norm_nonneg _),
    mul_le_mul_of_nonneg_left iBound (pow_nonneg hp.le 3)]

end Borcea
