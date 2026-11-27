import Borcea.EndpointMiddleAdjoint
import Borcea.EndpointWideGaussianComplete
import Borcea.EndpointCompactWideClosure

namespace Borcea
open BorceaVariance MeasureTheory Set

noncomputable def markedGaussianPhase (M Q : ℂ) (t : ℝ) : ℂ :=
  (t:ℂ)*M+((t^2/2:ℝ):ℂ)*Q

/-- The Gaussian adjoint on the full ray, written as a difference of
primitives so its differentiation stays local. -/
noncomputable def markedGaussianAdjoint (M Q : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (markedGaussianPhase M Q t) *
    ((∫ u : ℝ in Ioi 0, Complex.exp (-markedGaussianPhase M Q u)) -
     (∫ u in (0:ℝ)..t, Complex.exp (-markedGaussianPhase M Q u)))

theorem markedGaussianAdjoint_deriv (M Q : ℂ) (t : ℝ) :
    HasDerivAt (markedGaussianAdjoint M Q)
      ((M+(t:ℂ)*Q)*markedGaussianAdjoint M Q t-1) t := by
  let P := markedGaussianPhase M Q
  let F := fun u : ℝ => Complex.exp (-P u)
  let T := ∫ u : ℝ in Ioi 0,F u
  have hc : Continuous F := by dsimp [F,P,markedGaussianPhase]; fun_prop
  have hp : HasDerivAt P (M+(t:ℂ)*Q) t := by
    have h1 := (hasDerivAt_id t).ofReal_comp.mul_const M
    have h2 := (((hasDerivAt_id t).pow 2).div_const 2).ofReal_comp.mul_const Q
    convert h1.add h2 using 1 <;> first | rfl | (dsimp [P,markedGaussianPhase]; push_cast; ring)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hp.cexp.mul (hd.const_sub T)).congr_deriv
  change Complex.exp (P t)*(M+(t:ℂ)*Q)*(T-∫u in (0:ℝ)..t,F u)+
    Complex.exp (P t)*(-F t) = (M+(t:ℂ)*Q)*(Complex.exp (P t)*(T-∫u in (0:ℝ)..t,F u))-1
  dsimp only [F]
  rw [mul_neg,←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  ring

theorem markedGaussianAdjoint_sector (M Q : ℂ) {W : ℝ} (hW : 0<W)
    (hM : 0≤M.re) (hQ : 54/100*W≤Q.re) (hN : ‖Q‖≤W) :
    85/100≤(Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q 0‖ := by
  have h := wide_sector_rescale M Q hW hM hQ hN (fun L c _ _ => endpoint_wide_gaussian_sector L c)
  simpa [markedGaussianAdjoint,markedGaussianPhase,neg_add_rev,sub_eq_add_neg,add_comm] using h

/-- The exact Gaussian test in the physical marked-root coordinates. -/
theorem EndpointViolation.marked_gaussian_adjoint_necessary {m : ℕ}
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let q := reciprocalFamily a ζ
    let M := ∑j,(a:ℂ)*q j
    let Q := ∑j,((a:ℂ)*q j)^2
    let K := markedGaussianAdjoint M Q
    ‖K 0‖ ≤ ‖originProduct q a 1‖*‖K 1‖ + ‖jointProduct (fun k => z (i.succAbove k)) q‖/((m:ℝ)+1)
      + a^3*(∫ t in (0:ℝ)..1,t^2*directMajorant q a t*‖K t‖) := by
  let q := reciprocalFamily a ζ
  let M := ∑j,(a:ℂ)*q j
  let Q := ∑j,((a:ℂ)*q j)^2
  have h := v.marked_adjoint_necessary ζ hζ (markedGaussianAdjoint M Q)
    (fun _ => 0) continuous_const (fun t => by simpa using markedGaussianAdjoint_deriv M Q t)
  simpa only [norm_zero,mul_zero,intervalIntegral.integral_zero,add_zero] using h

end Borcea
