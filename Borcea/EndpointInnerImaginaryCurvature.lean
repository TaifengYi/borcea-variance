import Borcea.EndpointHundredthCompactMoments

namespace Borcea
open BorceaVariance

/-- Imaginary curvature of the reciprocal Gaussian on the low-drift annulus.
The estimate uses both projections of the reciprocal square. -/
theorem EndpointViolation.hundredth_imaginary_curvature {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 3/20≤a) (hhi : (mean (reciprocalFamily a ζ)).re≤1/100) :
    |(∑j,(reciprocalFamily a ζ j)^2).im|≤73/100*(m:ℝ) := by
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let J := ∑j,(q j).im^2
  let M := ∑j,q j
  have hp : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨hw,_,_,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm ζ hζ
  change W≤(m:ℝ) at hw
  change a*J≤2*(1+a)*M.re at hj
  change (∑j,(q j).re)/(m:ℝ)≤1/100 at hhi
  rw [←Complex.re_sum,div_le_iff₀ hp] at hhi
  change M.re≤_ at hhi
  have jmax : J≤(23/150)*(m:ℝ) := by
    apply (mul_le_mul_iff_right₀ v.radius_pos).mp
    nlinarith only [hj,mul_le_mul_of_nonneg_left hhi (show 0≤2*(1+a) by linarith only [ha]),
      mul_le_mul_of_nonneg_right ha hp.le]
  have pt (j : Fin m) : |((q j)^2).im|≤(2/5)*‖q j‖^2+(21/10)*(q j).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,pow_two (q j),Complex.mul_im,abs_le]
    constructor <;> nlinarith only [sq_nonneg (2*(q j).re+5*(q j).im),sq_nonneg (2*(q j).re-5*(q j).im)]
  change |(∑j,(q j)^2).im|≤_
  rw [Complex.im_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun j _=>pt j)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  change 2/5*W+21/10*J≤_
  linarith only [hw,jmax,hp.le]

end Borcea

