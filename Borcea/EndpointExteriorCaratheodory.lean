import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

namespace Borcea
open Complex Real Set Metric
open scoped ComplexConjugate

private theorem circle_norm_bound (f : ℂ → ℂ) (R : ℝ) :
    ‖circleAverage f 0 R‖ ≤ circleAverage (fun z => ‖f z‖) 0 R := by
  simp only [circleAverage,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr Real.two_pi_pos),smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.two_pi_pos.le)
  exact intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le

/-- Carathéodory's coefficient inequality on a closed disk. Positivity of
the real part controls every nonconstant Taylor coefficient by twice the
real part at the center. -/
theorem positive_real_coefficient {R : ℝ} (hR : 0<R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hpos : ∀ z∈sphere (0:ℂ) R, 0≤(f z).re)
    {k : ℕ} (hk : 0<k) :
    R^k*‖iteratedDeriv k f 0/(k.factorial:ℂ)‖ ≤ 2*(f 0).re := by
  let t (z : ℂ) := ((R:ℂ)/z)^k
  let g (z : ℂ) := (z/(R:ℂ))^k*f z
  let b (z : ℂ) := t z*f z + conj (g z)
  have hfs : ContinuousOn f (sphere 0 R) := hf.continuousOn.mono sphere_subset_closedBall
  have hgd : DifferentiableOn ℂ g (closedBall 0 R) := by dsimp [g]; fun_prop
  have hgs : ContinuousOn g (sphere 0 R) := hgd.continuousOn.mono sphere_subset_closedBall
  have hts : ContinuousOn t (sphere 0 R) := by
    apply ContinuousOn.pow
    exact continuousOn_const.div continuousOn_id (fun z hz => by
      intro he; exact hR.ne (by simpa [he] using hz))
  have htc : ContinuousOn (fun z => t z*f z) (sphere 0 R) := hts.mul hfs
  have hgc : ContinuousOn (fun z => conj (g z)) (sphere 0 R) := continuous_conj.comp_continuousOn hgs
  have hmean {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (closedBall 0 R)) :
      circleAverage F 0 R = F 0 := DiffContOnCl.circleAverage (by
        rw [abs_of_pos hR]; exact (hF.mono closure_ball_subset_closedBall).diffContOnCl)
  have hconj : circleAverage (fun z => conj (g z)) 0 R = 0 := by
    change circleAverage (conjCLE.toContinuousLinearMap ∘ g) 0 R = _
    rw [ContinuousLinearMap.circleAverage_comp_comm _ (hgs.circleIntegrable hR.le),hmean hgd]
    simp [g,hk.ne']
  have hInt := hf.circleIntegral_one_div_sub_center_pow_smul hR k
  have hcoeff : circleAverage (fun z => t z*f z) 0 R = (R:ℂ)^k*(iteratedDeriv k f 0/(k.factorial:ℂ)) := by
    have he : (fun z => t z*f z) = (fun z => (R:ℂ)^k • ((1/z^k)*f z)) := by
      funext z; simp only [t,smul_eq_mul,div_eq_mul_inv,mul_pow,inv_pow,one_mul,mul_assoc]
    rw [he,circleAverage_fun_smul,circleAverage_eq_circleIntegral hR.ne']
    simp only [sub_zero,smul_eq_mul] at hInt ⊢
    have he' : (fun z : ℂ => z⁻¹*(1/z^k*f z)) = fun z => 1/z^(k+1)*f z := by
      funext z; rw [pow_succ]; simp only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_assoc]
    rw [he',hInt]
    field_simp [Complex.two_pi_I_ne_zero]
  have hbavg : circleAverage b 0 R = (R:ℂ)^k*(iteratedDeriv k f 0/(k.factorial:ℂ)) := by
    dsimp only [b]
    rw [circleAverage_fun_add (htc.circleIntegrable hR.le) (hgc.circleIntegrable hR.le),hconj,add_zero,hcoeff]
  have hbn : circleAverage (fun z => ‖b z‖) 0 R = 2*(f 0).re := by
    have hreal : circleAverage (fun z => (f z).re) 0 R = (f 0).re :=
      (Complex.reCLM.circleAverage_comp_comm (hfs.circleIntegrable hR.le)).trans (congrArg _ (hmean hf))
    rw [←hreal]
    rw [show (2:ℝ)*circleAverage (fun z => (f z).re) 0 R =
        circleAverage (fun z => (2:ℝ) • (f z).re) 0 R by rw [circleAverage_fun_smul,smul_eq_mul]]
    apply circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hR] at hz
    have hzN : ‖z‖=R := by simpa using hz
    have hz0 : z≠0 := norm_pos_iff.mp (hzN ▸ hR)
    have hzunit : ‖z/(R:ℂ)‖=1 := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,hzN,div_self hR.ne']
    have hcon : conj (z/(R:ℂ)) = (R:ℂ)/z := by
      have h := Complex.mul_conj (z/(R:ℂ))
      rw [Complex.normSq_eq_norm_sq,hzunit,one_pow,Complex.ofReal_one] at h
      apply mul_left_cancel₀ (div_ne_zero hz0 (Complex.ofReal_ne_zero.mpr hR.ne'))
      rw [h]; field_simp [hz0,Complex.ofReal_ne_zero.mpr hR.ne']
    have htn : ‖t z‖=1 := by
      dsimp [t]; rw [←hcon,norm_pow,Complex.norm_conj,hzunit,one_pow]
    have he : b z=t z*((2*(f z).re:ℝ):ℂ) := by
      dsimp [b,g,t]; rw [map_mul,map_pow,hcon,←Complex.add_conj]; ring
    change ‖b z‖=2*(f z).re
    rw [he,norm_mul,htn,one_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith only [hpos z hz])]
  have h := circle_norm_bound b R
  rw [hbavg,hbn,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hR.le] at h
  exact h

/-- Coefficient version for a power series specified by its pointwise sums. -/
theorem positive_real_series_coeff {R : ℝ} (hR : 0<R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hpos : ∀ z∈sphere (0:ℂ) R, 0≤(f z).re) (c : ℕ → ℂ)
    (hs : ∀ z : ℂ, ‖z‖<R → HasSum (fun j => z^j*c j) (f z))
    {k : ℕ} (hk : 0<k) : R^k*‖c k‖ ≤ 2*(f 0).re := by
  have hc : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [ball_mem_nhds (0:ℂ) hR] with z hz
    simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add] using hs z (by simpa using hz)
  have heq := congrArg (fun P : FormalMultilinearSeries ℂ ℂ ℂ => P.coeff k)
    (hc.eq_formalMultilinearSeries hc.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at heq
  rw [heq]
  exact positive_real_coefficient hR hf hpos hk

/-- At any interior point, a positive-real analytic symbol retains a specified
fraction of its modulus at the origin. -/
theorem positive_real_disk_lower {R : ℝ} (hR : 0<R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (h0 : 0<(f 0).re)
    (hpos : ∀ z∈ball (0:ℂ) R, 0≤(f z).re) {v : ℂ} {x : ℝ} (hv : ‖v‖≤x) (hx : x<R) :
    (1-x/R)*‖f 0‖ ≤ (1+x/R)*‖f v‖ := by
  let g (z : ℂ) := (f z-f 0)/(f z+conj (f 0))
  have hg0 : g 0=0 := by simp [g]
  have hden (z : ℂ) (hz : z∈ball (0:ℂ) R) : f z+conj (f 0) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at hh
    linarith only [hh,hpos z hz,h0]
  have hgd : DifferentiableOn ℂ g (ball 0 R) := (hf.sub_const _).div (hf.add_const _) hden
  have hmap : MapsTo g (ball 0 R) (closedBall (g 0) 1) := by
    intro z hz
    rw [hg0,mem_closedBall_zero_iff]
    dsimp only [g]
    rw [norm_div,div_le_one (norm_pos_iff.mpr (hden z hz)),←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    nlinarith only [mul_nonneg (hpos z hz) h0.le]
  have hvm : v∈ball (0:ℂ) R := by simpa using hv.trans_lt hx
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hmap hvm
  rw [hg0,dist_zero_right,dist_zero_right] at hh
  change ‖(f v-f 0)/(f v+conj (f 0))‖≤_ at hh
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hden v hvm))] at hh
  have hlo := norm_sub_norm_le (f 0) (f v)
  rw [norm_sub_rev] at hlo
  have hhi := norm_add_le (f v) (conj (f 0))
  rw [Complex.norm_conj] at hhi
  have hx0 : 0≤x/R := div_nonneg ((norm_nonneg v).trans hv) hR.le
  have hcoef : (1/R)*‖v‖≤x/R := by
    rw [one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hv hR.le
  nlinarith only [hlo,hh,mul_le_mul hcoef hhi (norm_nonneg _) hx0]

end Borcea
