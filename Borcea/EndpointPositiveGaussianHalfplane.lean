import Borcea.EndpointGaussianLargeDrift
import Borcea.EndpointModerateSixteenSector
import Borcea.EndpointLinearTiltedODE

namespace Borcea
open MeasureTheory Set EndpointWideGaussian

/-- A drift-dependent extension of the Gaussian sector estimate. The bounded
parameter uses the rational Gaussian approximant; outside its tilted wedge,
the linear oscillation controls the third integration-by-parts remainder. -/
theorem positive_gaussian_linear_cell (L c : ℂ) {g u v d T : ℝ}
    (gr : g≤L.re) (gp : 1/2≤g) (cr : 1-2*u≤c.re) (cn : ‖c‖≤1)
    (u0 : 0≤u) (u1 : u<1/2) (v0 : 0≤v) (vs : u≤v^2*(1-u))
    (d0 : 1/12≤d) (dv : 11/20*d≤1) (vv : 11/20*v≤1) (angle : (1-11/20*d)*v≤11/20+d)
    (tp : 0<T) (th : T*d≤g)
    (price : 1+(3/g^2+6/g^4)≤3/20*T^2+17/20*T^2/(1+T)) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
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
    exact linear_tilted_sector_ode approx slope 2 (fun z hz=>(h z hz).1)
      (fun z hz=>(h z hz).2.1) (fun z hz=>(h z hz).2.2.1)
      (fun z hz=>(h z hz).2.2.2) L c w (by linarith only [gp,gr]) dn (by linarith only [u1,cr]) hw hw0 hw1 hz
  let R := ‖L‖
  let D := ‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖
  have rt : T≤R := by
    apply (mul_le_mul_iff_left₀ dp).mp
    nlinarith only [th,gr,le_of_not_ge tilt,mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm L) dp.le]
  have rp := tp.trans_le rt
  have gp' : 0<g := by linarith only [gp]
  have env (t : ℝ) (ht : 0≤t) : Real.exp (-L.re*t-c.re*t^2/2)≤1*Real.exp (-g*t) := by
    rw [one_mul,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right gr ht,mul_nonneg (by linarith only [u1,cr] : 0≤c.re) (sq_nonneg t)]
  let K := 1+(3/g^2+6/g^4)
  have large := gaussian_large_with_drift L c gp' (by norm_num) env cn
  simp only [one_mul] at large
  change R^2-K≤R^3*D at large
  have q : T^2/(1+T)≤R^2/(1+R) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_le_pow_left₀ tp.le rt 2,mul_nonneg (mul_nonneg tp.le rp.le) (sub_nonneg.mpr rt)]
  have kr : K≤3/20*R^2+17/20*R^2/(1+R) := by
    dsimp only [K]
    linarith only [price,pow_le_pow_left₀ tp.le rt 2,q,show 17/20*T^2/(1+T)=(17/20)*(T^2/(1+T)) by ring,
      show 17/20*R^2/(1+R)=(17/20)*(R^2/(1+R)) by ring]
  have eq : (17/20*R^2/(1+R))*(1+R)=17/20*R^2 := div_mul_cancel₀ _ (by positivity)
  change (85/100:ℝ)≤(1+R)*D
  apply (mul_le_mul_iff_left₀ (pow_pos rp 3)).mp
  nlinarith only [mul_le_mul_of_nonneg_right large (by positivity : 0≤1+R),
    mul_le_mul_of_nonneg_right kr (by positivity : 0≤1+R),eq]

/-- Any positive quadratic real part suffices at normalized real drift 5/4. -/
theorem positive_gaussian_halfplane (L c : ℂ) (hg : 5/4≤L.re) (hc : 0<c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  have cr := (Complex.re_le_norm c).trans hn
  apply positive_gaussian_linear_cell (g:=5/4) (u:=(1-c.re)/2) (v:=1) (d:=9/31) (T:=43/10) L c hg
    (by norm_num) (by ring_nf;exact le_rfl) hn (by linarith only [cr]) (by linarith only [hc]) <;>
    norm_num <;> linarith only [hc]

end Borcea
