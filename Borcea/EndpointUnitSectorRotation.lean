import Borcea.EndpointUnitGaussianScale
import Borcea.EndpointWideGaussianComplete

namespace Borcea
open Set MeasureTheory EndpointWideGaussian

/-- Rotate a sector point through the angle with tangent one half. The
quadratic term then has real part three fifths, and the linear drift is nonnegative. -/
private theorem unit_ray_rotation (z : ℂ) (hz : -|z.im|/2≤z.re) :
    ∃ w : ℂ,0<w.re ∧ ‖w‖=1 ∧ 54/100≤(w^2).re ∧ 0≤(w*z).re ∧
      ∀t : ℝ,0≤t→-(11/20)*|(z+w*(t:ℂ)).im|≤(z+w*(t:ℂ)).re := by
  let d := (Real.sqrt 5)⁻¹
  have d0 : 0<d := by dsimp [d];positivity
  have d2 : d^2=1/5 := by dsimp [d];rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤5)];ring
  let e := if 0≤z.im then -d else d
  have es : e^2=d^2 := by dsimp [e];split <;> ring
  have ea : |e|=d := by dsimp [e];split <;> simp [abs_of_pos d0]
  have ep : e*z.im= -d*|z.im| := by
    dsimp [e];split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos (le_of_not_ge h)];ring
  let w : ℂ := ⟨2*d,e⟩
  have wn : ‖w‖=1 := by
    have H : ‖w‖^2=1 := by rw [Complex.sq_norm,Complex.normSq_apply];change (2*d)*(2*d)+e*e=1;nlinarith only [es,d2]
    nlinarith only [H,norm_nonneg w,sq_nonneg (‖w‖-1)]
  refine ⟨w,by change 0<2*d;positivity,wn,?_,?_,?_⟩
  · rw [sq,Complex.mul_re];change 54/100≤2*d*(2*d)-e*e;nlinarith only [es,d2]
  · rw [Complex.mul_re];change 0≤2*d*z.re-e*z.im
    nlinarith only [ep,mul_le_mul_of_nonneg_left hz d0.le]
  · intro t ht
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,zero_add]
    change -(11/20)*|z.im+e*t|≤z.re+2*d*t
    have H := abs_sub (z.im+e*t) (e*t)
    rw [add_sub_cancel_right,abs_mul,ea,abs_of_nonneg ht] at H
    nlinarith only [H,hz,abs_nonneg z.im,mul_nonneg d0.le ht]

/-- The compact algebraic inequality is the sole numerical input to the
unit half-Gaussian estimate on the sector of slope one half. -/
theorem unitGaussianRay_unit_of_compact
    (compact : ∀ z : ℂ, -|z.im|/2≤z.re → ‖z‖≤15 →
      (1035/1000:ℝ)≤(1+‖z‖)*‖approx z‖)
    (z : ℂ) (hz : -|z.im|/2≤z.re) : 1≤(1+‖z‖)*‖unitGaussianRay z‖ := by
  obtain ⟨w,hr,wn,hc,hL,hwedge⟩ := unit_ray_rotation z hz
  have w0 : w≠0 := norm_ne_zero_iff.mp (by rw [wn];norm_num)
  have zw : (w*z)/w=z := by field_simp
  have hI := unitGaussianRay_scale (w*z) (w^2) w hL (by linarith only [hc]) rfl hr
  rw [zw] at hI
  have hcn : ‖w^2‖≤1 := by rw [norm_pow,wn];norm_num
  rcases le_total 15 ‖z‖ with h|h
  · have H := endpoint_wide_gaussian_large_unit (w*z) (w^2) hL hc hcn (by simpa [norm_mul,wn] using h)
    simpa only [hI,norm_div,norm_mul,wn,one_mul,div_one] using H
  have cert := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
  have err := endpoint_wide_sector_ode_error approx EndpointWideGaussian.slope 2
    (fun p hp=>(cert p hp).1) (fun p hp=>(cert p hp).2.1) (fun p hp=>(cert p hp).2.2.2)
    (w*z) (w^2) w hL hc rfl w0 (by simpa only [zw] using hwedge)
  rw [hI,zw,←neg_div,←add_div,norm_div,wn,div_one] at err
  have tr := norm_sub_le (unitGaussianRay z) (-approx z+unitGaussianRay z)
  rw [show unitGaussianRay z-(-approx z+unitGaussianRay z)=approx z by ring] at tr
  have lower := compact z hz h
  nlinarith only [lower,mul_le_mul_of_nonneg_left (tr.trans (add_le_add_right err _))
    (by positivity : 0≤1+‖z‖),h]

end Borcea

