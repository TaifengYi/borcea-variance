import Borcea.EndpointRadialGaussianSharp
import Borcea.EndpointBridgeFockDeterminant
import Borcea.EndpointBridgeFockPrefix

namespace Borcea
open BorceaVariance CompactFock
open scoped ComplexConjugate

/-- The whole complex reciprocal drift bounds the deviation of ordinary
root radii, including the imaginary part orthogonal to the marked ray. -/
theorem EndpointViolation.reciprocal_drift_radial_deviation {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    let μ := mean (reciprocalFamily a ζ)
    let D := ∏j, ‖(a:ℂ)-ζ j‖
    max 0 (‖(a:ℂ)-conj μ‖-(D-D⁻¹)/(m:ℝ)) ≤ (∑j,|‖z j‖-1|)/((m:ℝ)+1) := by
  let μ := mean (reciprocalFamily a ζ)
  let c := (∑j,z j)/((m:ℂ)+1)
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hfar (j : Fin m) : 1≤‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le
  have hD := signed_centroid_defect hm z ζ hζ a hfar
  change (m:ℝ)*‖(a:ℂ)-c-conj μ‖≤D-D⁻¹ at hD
  have he : ‖(a:ℂ)-c-conj μ‖≤(D-D⁻¹)/(m:ℝ) := (le_div_iff₀ hmp).mpr (by linarith only [hD])
  have hc : ‖c‖≤ω := by
    dsimp only [c,ω]
    rw [norm_div,show ‖(m:ℂ)+1‖=(m:ℝ)+1 by simpa using Complex.norm_natCast (m+1)]
    exact div_le_div_of_nonneg_right (norm_sum_le_radial_deviation z v.median) (by positivity)
  have hn := norm_add_le ((a:ℂ)-c-conj μ) c
  rw [show (a:ℂ)-c-conj μ+c=(a:ℂ)-conj μ by ring] at hn
  exact max_le ((norm_nonneg c).trans hc) (by linarith only [he,hc,hn])

/-- Signed derivative probe on a truncated marked ray with radial damping
computed in both drift coordinates. -/
theorem EndpointViolation.radial_trace_signed_probe {m : ℕ} (hm : 0<m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (t : ℝ) (ht : t≤1) {r : ℝ} (hr : 0<r) (hwr : a*(1-t)+r≤1/10) :
    let x := a*(1-t)
    let μ := mean (reciprocalFamily a ζ)
    let D := ∏j,‖(a:ℂ)-ζ j‖
    let ω := max 0 (‖(a:ℂ)-conj μ‖-(D-D⁻¹)/(m:ℝ))
    signedTerm z a μ t≤Real.exp (((m:ℝ)+1)*(13/25*(x^2+r^2)-ω^2/8))*
      probePick ‖-(m:ℂ)*μ+26/25*((m:ℂ)+1)*(x:ℂ)‖ (1/r)/((m:ℝ)+1) := by
  let x := a*(1-t)
  let μ := mean (reciprocalFamily a ζ)
  have hx := mul_nonneg v.radius_pos.le (sub_nonneg.mpr ht)
  have hnorm : ‖(x:ℂ)‖=x := by rw [Complex.norm_real,Real.norm_of_nonneg hx]
  have hΩ := v.reciprocal_drift_radial_deviation hm ζ hζ
  have H := median_radial_gaussian_derivative_fifty_two (by omega : 0<m+1) z v.total v.median
    (le_max_left _ _) (by simpa only [Nat.cast_add,Nat.cast_one] using hΩ)
    (x:ℂ) (-(m:ℂ)*μ) 1 hr (by rw [hnorm];exact hwr)
  simp only [one_mul,norm_one,hnorm,Complex.conj_ofReal,Nat.cast_add,Nat.cast_one] at H
  rw [show -(m:ℂ)*μ*(rootPoly z).eval (x:ℂ)+(rootPoly z).derivative.eval (x:ℂ)=
    (rootPoly z).derivative.eval (x:ℂ)-(m:ℂ)*μ*(rootPoly z).eval (x:ℂ) by ring] at H
  exact div_le_div_of_nonneg_right H (by positivity)

end Borcea
