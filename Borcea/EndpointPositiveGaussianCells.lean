import Borcea.EndpointGaussianLargeDrift
import Borcea.EndpointModerateSixteenSector
import Borcea.EndpointPositiveTiltedODE

namespace Borcea
open MeasureTheory Set EndpointWideGaussian

/-- A drift-dependent extension of the Gaussian sector estimate. The bounded
parameter uses the rational Gaussian approximant; outside its tilted wedge,
the linear oscillation controls the third integration-by-parts remainder. -/
theorem positive_gaussian_cell (L c : ℂ) {g u v d b T : ℝ}
    (gr : g≤L.re) (gp : 0<g) (cr : 1-2*u≤c.re) (cn : ‖c‖≤1)
    (u0 : 0≤u) (u1 : u≤2/5) (v0 : 0≤v) (vs : u≤v^2*(1-u))
    (d0 : 1/12≤d) (dv : 11/20*d≤1) (vv : 11/20*v≤1) (angle : (1-11/20*d)*v≤11/20+d)
    (bp : 0<b) (shift : (b-g)^2≤1-2*u) (tp : 0<T) (th : T*d≤g)
    (price : 1+33/20*(3/b^2+6/b^4)≤3/20*T^2+17/20*T^2/(1+T)) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  have dp : 0<d := by linarith only [d0]
  have lr := gp.trans_le gr
  by_cases tilt : d*|L.im|≤L.re
  · have dn : ‖L‖≤13*L.re := by
      have h := Complex.norm_le_abs_re_add_abs_im L
      rw [abs_of_pos lr] at h
      linarith only [h,tilt,mul_le_mul_of_nonneg_right d0 (abs_nonneg L.im)]
    obtain ⟨w,hw,hw0,hw1,hz⟩ := tilted_gaussian_sector_geometry c L u0
      (by linarith only [u1]) cr cn v0 vs dp.le (by norm_num : (0:ℝ)≤11/20) dv vv tilt angle
    have h := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
    exact positive_tilted_sector_ode approx slope 2 (fun z hz=>(h z hz).1)
      (fun z hz=>(h z hz).2.1) (fun z hz=>(h z hz).2.2.1)
      (fun z hz=>(h z hz).2.2.2) L c w lr.le lr dn (by linarith only [u1,cr]) hw hw0 hw1 hz
  let R := ‖L‖
  let D := ‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖
  have rt : T≤R := by
    apply (mul_le_mul_iff_left₀ dp).mp
    nlinarith only [th,gr,le_of_not_ge tilt,mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm L) dp.le]
  have rp := tp.trans_le rt
  have cq : 0<1-2*u := by linarith only [u1]
  have eh : Real.exp (1/2:ℝ)≤33/20 := by
    apply (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp
    rw [←Real.exp_nat_mul]
    norm_num
    linarith only [Real.exp_one_lt_d9]
  have env (t : ℝ) (ht : 0≤t) : Real.exp (-L.re*t-c.re*t^2/2)≤33/20*Real.exp (-b*t) := by
    have p : (b-g)*t-(1-2*u)*t^2/2≤1/2 := by
      apply (mul_le_mul_iff_left₀ cq).mp
      nlinarith only [sq_nonneg ((1-2*u)*t-(b-g)),shift]
    have h : -L.re*t-c.re*t^2/2≤1/2+(-b*t) := by
      nlinarith only [p,mul_le_mul_of_nonneg_right gr ht,mul_le_mul_of_nonneg_right cr (sq_nonneg t)]
    apply (Real.exp_le_exp.mpr h).trans
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right eh (Real.exp_pos _).le
  let K := 1+33/20*(3/b^2+6/b^4)
  have large := gaussian_large_with_drift L c bp (by norm_num) env cn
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

theorem positive_gaussian_third (L c : ℂ) (hg : 7/10≤L.re) (hc : 1/3≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cell (g:=7/10) (u:=1/3) (v:=708/1000) (d:=114/1000) (b:=127/100) (T:=61/10) L c hg
    (by norm_num) (by linarith only [hc]) hn <;> norm_num

theorem positive_gaussian_two_fifths (L c : ℂ) (hg : 1≤L.re) (hc : 1/5≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cell (g:=1) (u:=2/5) (v:=817/1000) (d:=185/1000) (b:=144/100) (T:=54/10) L c hg
    (by norm_num) (by linarith only [hc]) hn <;> norm_num

theorem positive_gaussian_280 (L c : ℂ) (hg : (57/100)≤L.re) (hc : 1-2*(7/25)≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cell (g:=(57/100)) (u:=(7/25)) (v:=(78/125)) (d:=(21/250)) (b:=(123/100)) (T:=(67/10)) L c hg
    (by norm_num) hc hn <;> norm_num

theorem positive_gaussian_365 (L c : ℂ) (hg : (83/100)≤L.re) (hc : 1-2*(73/200)≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cell (g:=(83/100)) (u:=(73/200)) (v:=(759/1000)) (d:=(37/250)) (b:=(67/50)) (T:=(28/5)) L c hg
    (by norm_num) hc hn <;> norm_num

theorem positive_gaussian_390 (L c : ℂ) (hg : (91/100)≤L.re) (hc : 1-2*(39/100)≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cell (g:=(91/100)) (u:=(39/100)) (v:=(4/5)) (d:=(87/500)) (b:=(137/100)) (T:=(26/5)) L c hg
    (by norm_num) hc hn <;> norm_num

theorem positive_gaussian_400 (L c : ℂ) (hg : (39/40)≤L.re) (hc : 1-2*(2/5)≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  apply positive_gaussian_cell (g:=(39/40)) (u:=(2/5)) (v:=(817/1000)) (d:=(37/200)) (b:=(71/50)) (T:=(26/5)) L c hg
    (by norm_num) hc hn <;> norm_num

/-- The physical angular constraint on the moderate annulus supplies this linear drift whenever the marked scale is at least six. -/
theorem positive_gaussian_scaled_angle (L c : ℂ) {j : ℝ} (hL : 0≤L.re) (hg : 5/2*j≤L.re)
    (ju : j≤2/5) (hc : 1-2*j≤c.re) (hn : ‖c‖≤1) :
    (85/100:ℝ)≤(1+‖L‖)*‖∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  by_cases h1 : j≤23/100
  · exact endpoint_wide_gaussian_sector L c hL (by linarith only [h1,hc]) hn
  by_cases h2 : j≤28/100
  · exact positive_gaussian_280 L c (by linarith only [h1,hg]) (by linarith only [h2,hc]) hn
  by_cases h3 : j≤1/3
  · exact positive_gaussian_third L c (by linarith only [h2,hg]) (by linarith only [h3,hc]) hn
  by_cases h4 : j≤365/1000
  · exact positive_gaussian_365 L c (by linarith only [h3,hg]) (by linarith only [h4,hc]) hn
  by_cases h5 : j≤39/100
  · exact positive_gaussian_390 L c (by linarith only [h4,hg]) (by linarith only [h5,hc]) hn
  exact positive_gaussian_400 L c (by linarith only [h5,hg]) (by linarith only [ju,hc]) hn
end Borcea
