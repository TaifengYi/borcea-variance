import Borcea.OrdinaryTraceSupport
import Borcea.OrdinarySiteBudget
import Borcea.SharpMarkSeparation

namespace Borcea.FiniteExclusions

open BorceaVariance

/-- Polar coordinates for an ordinary root x viewed from the marked root a.
The quantities are precisely those used in the ordinary support bins. -/
theorem ordinary_trace_coordinates (a : ℝ) (x : ℂ) (hne : (a:ℂ)-x≠0) :
    let Y := (a:ℂ)-x
    let y := ‖Y‖
    let v := Y.re/y
    (-1:ℝ)≤v ∧ v≤1 ∧ x.re=a-y*v ∧
    (Y⁻¹).re=v/y ∧ ((Y⁻¹)^2).re=(2*v^2-1)/y^2 ∧
    ‖x‖^2=a^2+y^2-2*a*y*v ∧ ‖(a:ℂ)+x‖^2=(2*a)^2+y^2-4*a*y*v := by
  intro Y y v
  have hy : 0<y := norm_pos_iff.mpr hne
  have hxy : y*v=Y.re := by dsimp [v]; field_simp
  have hreal : Y.re=a-x.re := by simp [Y]
  have hY : y^2 = Y.re^2+Y.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have him : Y.im= -x.im := by simp [Y]
  have hr : -y≤Y.re ∧ Y.re≤y := abs_le.mp (Complex.abs_re_le_norm Y)
  have hinv : (Y⁻¹).re=v/y := by
    rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
    change Y.re/y^2 = v/y
    field_simp
    linarith only [hxy]
  have h2 : ((Y⁻¹)^2).re=2*((Y⁻¹).re)^2-‖Y⁻¹‖^2 := by
    simp only [pow_two,Complex.mul_re]
    nlinarith only [Complex.sq_norm_sub_sq_re Y⁻¹]
  refine ⟨(le_div_iff₀ hy).mpr (by linarith only [hr.1]),
    (div_le_iff₀ hy).mpr (by linarith only [hr.2]),by linarith,hinv,?_,?_,?_⟩
  · rw [h2,hinv,norm_inv]; change 2*(v/y)^2-(y⁻¹)^2=_
    field_simp
  · rw [show 2*a*y*v=2*a*(y*v) by ring,hxy,hY,hreal,him,Complex.sq_norm,Complex.normSq_apply]
    ring
  · rw [show 4*a*y*v=4*a*(y*v) by ring,hxy,hY,hreal,him,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    ring

end Borcea.FiniteExclusions
