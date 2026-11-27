import Borcea.EndpointUnitSectorChart
import Borcea.EndpointUnitSectorTriangle0
import Borcea.EndpointUnitSectorTriangle1
import Borcea.EndpointUnitSectorTriangle2
import Borcea.EndpointUnitSectorTriangle3

namespace Borcea.EndpointWideGaussian
open scoped ComplexConjugate

private theorem unit_approx_upper (z : ℂ) (hy : 0≤z.im) (hw : -z.im/2≤z.re) (hR : ‖z‖≤15) :
    1035/1000≤(1+‖z‖)*‖approx z‖ := by
  have x15 := (Complex.re_le_norm z).trans hR
  have y15 := (Complex.im_le_norm z).trans hR
  have ss : z.re^2+z.im^2=‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have xy : z.re+z.im≤22 := by
    by_contra! h
    nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤22) h,
      sq_nonneg (z.re-z.im),ss,pow_le_pow_left₀ (norm_nonneg _) hR 2]
  have hz : z+5≠0 := by
    intro e
    have h : z= -5 := by linear_combination e
    norm_num [h] at hw
  rcases le_total z.im z.re with h|h
  · rcases le_total (15*z.im) (7*z.re) with e|e
    · apply unit_approx_of_triangle true 0 0 30 0 30 14 unitTriangle0 z hz
        (t:=1-z.re/15) (x:=z.re/15-z.im/7) (y:=z.im/7) <;> push_cast <;> linarith only [e,x15,hy]
    · apply unit_approx_of_triangle true 0 0 30 14 22 22 unitTriangle1 z hz
        (t:=1-(z.re+z.im)/22) (x:=(z.re-z.im)/8) (y:=(15*z.im-7*z.re)/88) <;> push_cast <;> linarith only [e,h,xy]
  · rcases le_total (7*z.im) (15*z.re) with e|e
    · apply unit_approx_of_triangle false 0 0 22 22 14 30 unitTriangle2 z hz
        (t:=1-(z.re+z.im)/22) (x:=(15*z.re-7*z.im)/88) (y:=(z.im-z.re)/8) <;> push_cast <;> linarith only [e,h,xy]
    · apply unit_approx_of_triangle false 0 0 14 30 (-15) 30 unitTriangle3 z hz
        (t:=1-z.im/15) (x:=(2*z.re+z.im)/29) (y:=z.im/15-(2*z.re+z.im)/29) <;> push_cast <;> linarith only [e,hw,y15]

theorem unit_approx_compact (z : ℂ) (hw : -|z.im|/2≤z.re) (hR : ‖z‖≤15) :
    1035/1000≤(1+‖z‖)*‖approx z‖ := by
  rcases le_total 0 z.im with h|h
  · exact unit_approx_upper z h (by simpa only [abs_of_nonneg h] using hw) hR
  have hi : 0≤(conj z).im := by simp;exact h
  have hz : -(conj z).im/2≤(conj z).re := by simpa [abs_of_nonpos h] using hw
  have hc : approx (conj z)=conj (approx z) := by simp [approx,numerator,map_ofNat]
  simpa only [hc,Complex.norm_conj] using unit_approx_upper (conj z) hi hz (by simpa using hR)

end Borcea.EndpointWideGaussian
