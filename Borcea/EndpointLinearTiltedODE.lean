import Borcea.EndpointWideGaussianComplete
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

namespace Borcea
open Filter Set MeasureTheory
open scoped Topology

/-- A rational approximation to the Gaussian differential equation, certified
on a wedge containing the integration ray, gives the normalized sector bound
for bounded linear drift. -/
theorem linear_tilted_sector_ode_error (r rd : ℂ → ℂ) (B : ℝ)
    (hr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → HasDerivAt r (rd z) z)
    (herr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖1+rd z-z*r z‖ ≤ 12/10000)
    (hub : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖r z‖ ≤ B)
    (L c w : ℂ) (hR : 0<L.re) (hc : 0≤c.re)
    (hw : w^2=c) (hw0 : w ≠ 0)
    (hwedge : ∀ t : ℝ, 0 ≤ t → -(11/20)*|(L/w+w*(t:ℂ)).im| ≤ (L/w+w*(t:ℂ)).re) :
    ‖-(r (L/w)/w)+(∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c))‖ ≤ (12/10000)*(1/L.re) := by
  let p (t : ℝ) : ℂ := L/w+w*(t:ℂ)
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let A (t : ℝ) := F t*r (p t)/w
  have hwp := norm_pos_iff.mpr hw0
  have hF (t : ℝ) : HasDerivAt F ((-L-(t:ℂ)*c)*F t) t := by
    have h1 := ((hasDerivAt_id t).ofReal_comp).neg.mul_const L
    have h2 := (((hasDerivAt_id t).pow 2).div_const 2).ofReal_comp.mul_const c
    convert (h1.sub h2).cexp using 1 <;> first | rfl | (dsimp [F]; push_cast; ring)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  let H (t : ℝ) := Real.exp (-L.re*t)
  have hFH (t : ℝ) (ht : 0≤t) : ‖F t‖ ≤ H t := by
    dsimp [F,H]
    rw [Complex.norm_exp,←Complex.ofReal_neg,Real.exp_le_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤c.re by linarith)]
  have hH : IntegrableOn H (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0
  have hFi : IntegrableOn F (Ioi 0) := hH.mono' hFc.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hFH t ht.le))
  have hHmass : (∫t : ℝ in Ioi 0,H t)=1/L.re := by
    dsimp only [H]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hR)]
    simp
  have hA (t : ℝ) (ht : 0 ≤ t) : HasDerivAt A (F t*(rd (p t)-p t*r (p t))) t := by
    have hz := (hr (p t) (hwedge t ht)).comp (t:ℂ) (((hasDerivAt_id (t:ℂ)).const_mul w).const_add (L/w))
    have hray : HasDerivAt (fun t : ℝ => r (p t)) (rd (p t)*w) t := by
      simpa only [p,Function.comp_def,id_eq,mul_one] using! hz.comp_ofReal
    apply (((hF t).mul hray).div_const w).congr_deriv
    dsimp only [p]; rw [← hw]; field_simp <;> ring
  let E (t : ℝ) := deriv A t+F t
  have hE (t : ℝ) (ht : 0 ≤ t) : ‖E t‖ ≤ (12/10000)*H t := by
    dsimp only [E]
    rw [(hA t ht).deriv,show F t*(rd (p t)-p t*r (p t))+F t = (1+rd (p t)-p t*r (p t))*F t by ring,
      norm_mul]
    exact mul_le_mul (herr _ (hwedge t ht)) (hFH t ht) (norm_nonneg _) (by norm_num)
  have hEG : IntegrableOn (fun t : ℝ => (12/10000)*H t) (Ioi 0) := hH.const_mul _
  have hEi : IntegrableOn E (Ioi 0) := hEG.mono' ((aestronglyMeasurable_deriv _ _).add hFc.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hE t ht.le))
  have hDi : IntegrableOn (deriv A) (Ioi 0) := by
    have h := hEi.sub hFi
    change IntegrableOn (fun t => (deriv A t+F t)-F t) (Ioi 0) at h
    simpa only [add_sub_cancel_right] using h
  have hEtH : ‖∫t : ℝ in Ioi 0,E t‖ ≤ (12/10000)*(1/L.re) := by
    have h := norm_integral_le_of_norm_le (hH.const_mul (12/10000:ℝ))
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hE t ht.le))
    rwa [integral_const_mul,hHmass] at h
  have hGl : Tendsto H atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hR))
  have hlim : Tendsto A atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ t : ℝ in atTop, ‖A t‖ ≤ H t*(B/‖w‖) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      dsimp [A]
      rw [norm_div,norm_mul,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (hFH _ ht) (hub _ (hwedge _ ht)) (norm_nonneg _) (Real.exp_pos _).le
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound
      (by simpa using hGl.mul_const (B/‖w‖))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici (0:ℝ)) => (hA t ht).differentiableAt.hasDerivAt) hDi hlim
  have hAZ : A 0 = r (L/w)/w := by simp [A,F,p]
  rw [hAZ,zero_sub] at hFTC
  change ‖∫ t : ℝ in Ioi 0,deriv A t+F t‖ ≤ _ at hEtH
  rw [integral_add hDi hFi,hFTC] at hEtH
  exact hEtH

theorem linear_tilted_sector_ode (r rd : ℂ → ℂ) (B : ℝ)
    (hr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → HasDerivAt r (rd z) z)
    (herr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖1+rd z-z*r z‖ ≤ 12/10000)
    (hlow : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → 87/100 ≤ (1+‖z‖)*‖r z‖)
    (hub : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖r z‖ ≤ B)
    (L c w : ℂ) (hR : 1/3≤L.re) (hL6 : ‖L‖ ≤ 13*L.re) (hc : 0≤c.re)
    (hw : w^2=c) (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1)
    (hwedge : ∀ t : ℝ, 0 ≤ t → -(11/20)*|(L/w+w*(t:ℂ)).im| ≤ (L/w+w*(t:ℂ)).re) :
    (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let I := ∫t : ℝ in Ioi 0,F t
  have hp : 0<L.re := by linarith only [hR]
  have hEt := linear_tilted_sector_ode_error r rd B hr herr hub L c w hp hc hw hw0 hwedge
  change ‖-(r (L/w)/w)+I‖ ≤ _ at hEt
  have htri := norm_sub_le I (-(r (L/w)/w)+I)
  rw [show I-(-(r (L/w)/w)+I) = r (L/w)/w by ring] at htri
  have hstart : -(11/20)*|(L/w).im| ≤ (L/w).re := by simpa using hwedge 0 le_rfl
  have hl := hlow _ hstart
  rw [norm_div] at hl
  have hn : 87/100 ≤ (1+‖L‖)*‖r (L/w)/w‖ := by
    rw [norm_div]
    apply hl.trans
    rw [show (1+‖L‖/‖w‖)*‖r (L/w)‖ = (‖w‖+‖L‖)*(‖r (L/w)‖/‖w‖) by field_simp <;> ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hrest : (1+‖L‖)*‖r (L/w)/w‖ ≤ (1+‖L‖)*(‖I‖+(12/10000)*(1/L.re)) :=
    mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hEt _)) (by positivity)
  change (85/100:ℝ) ≤ (1+‖L‖)*‖I‖
  have hM := (div_le_iff₀ hp).mpr hL6
  have hg : 1/L.re≤3 := (div_le_iff₀ hp).mpr (by linarith only [hR])
  nlinarith only [hn,hrest,hM,hg,show ‖L‖*(1/L.re)=‖L‖/L.re by ring]

end Borcea
