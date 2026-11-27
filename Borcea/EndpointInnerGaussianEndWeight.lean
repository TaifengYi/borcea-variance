import Borcea.EndpointInterior300Weights

namespace Borcea.ScaledDrift.Interior300
open BorceaVariance

/-- At the marked endpoint the linear and quadratic terms in the adjoint denominator add. -/
theorem inner_gaussian_end_weight (M Q : ℂ) {W X a l A g L c j : ℝ}
    (wp : 0<W) (xp : 0<X) (xx : X^2=W) (ap : 0<a) (lp : 0≤l) (la : l≤a) (aA : a≤A)
    (gp : 0<g) (cp : 0<c) (Lp : 0≤L) (LX : L≤X) (jp : 0≤j)
    (gl : g*X≤M.re) (ql : c*W≤Q.re) (qn : ‖Q‖≤W) (ang : j*a*W≤2*(1+a)*M.re) :
    let d := 1/(g+c*l*L)
    (X+‖M‖)*‖markedGaussianAdjoint M Q a‖≤1+d+d^2+1/(c+j/(2*(1+A))) := by
  intro d
  let f := M.re/X
  have fx : f*X=M.re := div_mul_cancel₀ _ xp.ne'
  have gf : g≤f := (le_div_iff₀ xp).mpr gl
  have fp := gp.trans_le gf
  have pA : 0<2*(1+A) := by linarith only [ap,aA]
  have Dpos : 0<f+c*(a*X) := by positivity
  have d0 : 0≤d := by dsimp only [d];positivity
  have d1 : 1/(f+c*(a*X))≤d := by
    apply one_div_le_one_div_of_le (by positivity : 0<g+c*l*L)
    nlinarith only [gf,mul_le_mul_of_nonneg_left (mul_le_mul la LX Lp ap.le) cp.le]
  have f0 : j*(a*X)≤2*(1+A)*f := by
    apply (mul_le_mul_iff_left₀ xp).mp
    calc
      j*(a*X)*X = j*a*W := by rw [←xx];ring
      _ ≤ 2*(1+a)*M.re := ang
      _ ≤ 2*(1+A)*M.re := by nlinarith only [mul_le_mul_of_nonneg_right aA ((mul_pos gp xp).le.trans gl)]
      _ = 2*(1+A)*f*X := by rw [←fx];ring
  have rat : (j/(2*(1+A)))*(a*X)≤f := by
    rw [div_mul_eq_mul_div,div_le_iff₀ pA];linarith only [f0]
  have top : (a*X)*(1/(f+c*(a*X)))≤1/(c+j/(2*(1+A))) := by
    rw [←div_eq_mul_one_div,div_le_div_iff₀ Dpos (by positivity)]
    nlinarith only [rat]
  have h := gaussian_normalized_weights M Q wp xp xx fp cp (le_of_eq fx) ql qn
    (show 0≤a*X by positivity) (le_refl (a*X)) (le_refl (a*X))
  apply (h.trans (min_le_right _ _)).trans
  nlinarith only [top,d1,pow_le_pow_left₀ (by positivity : 0≤1/(f+c*(a*X))) d1 2]

end Borcea.ScaledDrift.Interior300
