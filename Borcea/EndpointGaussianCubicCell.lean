import Borcea.EndpointGaussianCubicMajorant
import Borcea.EndpointGaussianPricedCell

namespace Borcea
open MeasureTheory Set EndpointWideGaussian

theorem positive_gaussian_cubic_cell (L c : ℂ) {g u v d T Z K B U E : ℝ}
    (gr : g≤L.re) (gp : 1/3≤g) (cr : 1-2*u≤c.re) (cn : ‖c‖≤1)
    (u0 : 0≤u) (u1 : u<1/2) (v0 : 0≤v) (vs : u≤v^2*(1-u))
    (d0 : 1/12≤d) (dv : 11/20*d≤1) (vv : 11/20*v≤1) (angle : (1-11/20*d)*v≤11/20+d)
    (major : ∀ t : ℝ, 0≤t →
      let H := (g+(1-2*u)*t)*(K+B*t+U*t^2+E*t^3)-(B+2*U*t+3*E*t^2)
      0≤H ∧ t^2*(9-6*(1-2*u)*t^2+t^4)≤H^2)
    (tp : 0<T) (th : T*d≤g)
    (Z₀ : 0≤Z) (Z₁ : Z≤85/100)
    (price : 1+K≤(1-Z)*T^2+Z*T^2/(1+T)) :
    Z≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  have dp : 0<d := by linarith only [d0]
  have lr : 0<L.re := by linarith only [gp,gr]
  by_cases tilt : d*|L.im|≤L.re
  · have dn : ‖L‖≤13*L.re := by
      have h := Complex.norm_le_abs_re_add_abs_im L
      rw [abs_of_pos lr] at h
      linarith only [h,tilt,mul_le_mul_of_nonneg_right d0 (abs_nonneg L.im)]
    obtain ⟨w,hw,hw0,hw1,hz⟩ := tilted_gaussian_sector_geometry c L u0
      (by linarith only [u1]) cr cn v0 vs dp.le (by norm_num : (0:ℝ)≤11/20) dv vv tilt angle
    have h := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
    apply Z₁.trans
    exact linear_tilted_sector_ode approx slope 2 (fun z hz=>(h z hz).1)
      (fun z hz=>(h z hz).2.1) (fun z hz=>(h z hz).2.2.1)
      (fun z hz=>(h z hz).2.2.2) L c w (gp.trans gr) dn (by linarith only [u1,cr]) hw hw0 hw1 hz
  let R := ‖L‖
  let D := ‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖
  have rt : T≤R := by
    apply (mul_le_mul_iff_left₀ dp).mp
    nlinarith only [th,gr,le_of_not_ge tilt,mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm L) dp.le]
  have rp := tp.trans_le rt
  have cb := gaussian_cubic_majorant L c (show 0<g by linarith only [gp])
    (show 0≤1-2*u by linarith only [u1]) gr cr cn major
  have tr := norm_sub_norm_le (L^2) c
  rw [norm_pow] at tr
  have large : R^2-(1+K)≤R^3*D := by
    change ‖L^2-c‖-K≤R^3*D at cb
    change R^2-‖c‖≤‖L^2-c‖ at tr
    linarith only [cb,tr,cn]
  have q : T^2/(1+T)≤R^2/(1+R) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ tp.le rt 2,mul_nonneg (mul_nonneg tp.le rp.le) (sub_nonneg.mpr rt)]
  have kr : 1+K≤(1-Z)*R^2+Z*R^2/(1+R) := by
    nlinarith only [price,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le rt 2) (by linarith only [Z₁] : 0≤1-Z),
      mul_le_mul_of_nonneg_left q Z₀,show Z*T^2/(1+T)=Z*(T^2/(1+T)) by ring,
      show Z*R^2/(1+R)=Z*(R^2/(1+R)) by ring]
  have eq : (Z*R^2/(1+R))*(1+R)=Z*R^2 := div_mul_cancel₀ _ (by positivity)
  change Z≤(1+R)*D
  apply (mul_le_mul_iff_left₀ (pow_pos rp 3)).mp
  nlinarith only [mul_le_mul_of_nonneg_right large (by positivity : 0≤1+R),
    mul_le_mul_of_nonneg_right kr (by positivity : 0≤1+R),eq]


end Borcea
