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
theorem endpoint_tilted_sector_ode_error (r rd : ℂ → ℂ) (B : ℝ)
    (hr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → HasDerivAt r (rd z) z)
    (herr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖1+rd z-z*r z‖ ≤ 12/10000)
    (hub : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖r z‖ ≤ B)
    (L c w : ℂ) (hL : 0 ≤ L.re) (hR : 0<L.re) (hc : 1/5 ≤ c.re)
    (hw : w^2=c) (hw0 : w ≠ 0)
    (hwedge : ∀ t : ℝ, 0 ≤ t → -(11/20)*|(L/w+w*(t:ℂ)).im| ≤ (L/w+w*(t:ℂ)).re) :
    ‖-(r (L/w)/w)+(∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c))‖ ≤ (12/10000)*min 3 (1/L.re) := by
  let p (t : ℝ) : ℂ := L/w+w*(t:ℂ)
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let G (t : ℝ) := Real.exp (-(1/10)*t^2)
  let A (t : ℝ) := F t*r (p t)/w
  have hwp := norm_pos_iff.mpr hw0
  have hF (t : ℝ) : HasDerivAt F ((-L-(t:ℂ)*c)*F t) t := by
    have h1 := ((hasDerivAt_id t).ofReal_comp).neg.mul_const L
    have h2 := (((hasDerivAt_id t).pow 2).div_const 2).ofReal_comp.mul_const c
    convert (h1.sub h2).cexp using 1 <;> first | rfl | (dsimp [F]; push_cast; ring)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hF t).continuousAt)
  have hFG (t : ℝ) (ht : 0 ≤ t) : ‖F t‖ ≤ G t := by
    dsimp [F,G]
    rw [Complex.norm_exp,← Complex.ofReal_neg]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [mul_nonneg ht hL,mul_le_mul_of_nonneg_right hc (sq_nonneg t)]
  have hG : IntegrableOn G (Ioi 0) := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/10)).integrableOn
  have hFi : IntegrableOn F (Ioi 0) := hG.mono' hFc.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hFG t ht.le))
  have hGmass : (∫ t : ℝ in Ioi 0,G t) ≤ 3 := by
    rw [show (∫ t : ℝ in Ioi 0,G t) = Real.sqrt (Real.pi/(1/10))/2 from integral_gaussian_Ioi _]
    have hsq : Real.sqrt (Real.pi/(1/10)) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr
      (by linarith only [Real.pi_lt_d2])
    linarith
  let H (t : ℝ) := Real.exp (-L.re*t)
  have hFH (t : ℝ) (ht : 0≤t) : ‖F t‖ ≤ H t := by
    dsimp [F,H]
    rw [Complex.norm_exp,←Complex.ofReal_neg,Real.exp_le_exp]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤c.re by linarith)]
  have hH : IntegrableOn H (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0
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
  have hE (t : ℝ) (ht : 0 ≤ t) : ‖E t‖ ≤ (12/10000)*G t := by
    dsimp only [E]
    rw [(hA t ht).deriv,show F t*(rd (p t)-p t*r (p t))+F t = (1+rd (p t)-p t*r (p t))*F t by ring,
      norm_mul]
    exact mul_le_mul (herr _ (hwedge t ht)) (hFG t ht) (norm_nonneg _) (by norm_num)
  have hEG : IntegrableOn (fun t : ℝ => (12/10000)*G t) (Ioi 0) := hG.const_mul _
  have hEi : IntegrableOn E (Ioi 0) := hEG.mono' ((aestronglyMeasurable_deriv _ _).add hFc.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hE t ht.le))
  have hDi : IntegrableOn (deriv A) (Ioi 0) := by
    have h := hEi.sub hFi
    change IntegrableOn (fun t => (deriv A t+F t)-F t) (Ioi 0) at h
    simpa only [add_sub_cancel_right] using h
  have hEt : ‖∫ t : ℝ in Ioi 0,E t‖ ≤ (12/10000)*(3) := by
    have h := MeasureTheory.norm_integral_le_of_norm_le hEG
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => hE t ht.le))
    rw [integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hGmass (by norm_num))
  have hEtH : ‖∫t : ℝ in Ioi 0,E t‖ ≤ (12/10000)*(1/L.re) := by
    have he (t:ℝ) (ht:0≤t) : ‖E t‖≤(12/10000)*H t := by
      dsimp only [E]
      rw [(hA t ht).deriv,show F t*(rd (p t)-p t*r (p t))+F t =
        (1+rd (p t)-p t*r (p t))*F t by ring,norm_mul]
      exact mul_le_mul (herr _ (hwedge t ht)) (hFH t ht) (norm_nonneg _) (by norm_num)
    have h := norm_integral_le_of_norm_le (hH.const_mul (12/10000:ℝ))
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => he t ht.le))
    rwa [integral_const_mul,hHmass] at h
  have hGl : Tendsto G atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1/10:ℝ) < 0))
  have hlim : Tendsto A atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ t : ℝ in atTop, ‖A t‖ ≤ G t*(B/‖w‖) := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      dsimp [A]
      rw [norm_div,norm_mul,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (hFG _ ht) (hub _ (hwedge _ ht)) (norm_nonneg _) (Real.exp_pos _).le
    exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound
      (by simpa using hGl.mul_const (B/‖w‖))
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t (ht : t ∈ Ici (0:ℝ)) => (hA t ht).differentiableAt.hasDerivAt) hDi hlim
  have hAZ : A 0 = r (L/w)/w := by simp [A,F,p]
  rw [hAZ,zero_sub] at hFTC
  change ‖∫ t : ℝ in Ioi 0,deriv A t+F t‖ ≤ _ at hEt
  rw [integral_add hDi hFi,hFTC] at hEt
  let I := ∫ t : ℝ in Ioi 0,F t
  change ‖-(r (L/w)/w)+I‖ ≤ _ at hEt
  change ‖∫ t : ℝ in Ioi 0,deriv A t+F t‖ ≤ _ at hEtH
  rw [integral_add hDi hFi,hFTC] at hEtH
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤12/10000)]
  exact le_min hEt hEtH

theorem endpoint_tilted_sector_ode (r rd : ℂ → ℂ) (B : ℝ)
    (hr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → HasDerivAt r (rd z) z)
    (herr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖1+rd z-z*r z‖ ≤ 12/10000)
    (hlow : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → 87/100 ≤ (1+‖z‖)*‖r z‖)
    (hub : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖r z‖ ≤ B)
    (L c w : ℂ) (hL : 0 ≤ L.re) (hR : 0<L.re) (hL6 : ‖L‖ ≤ 10*L.re) (hc : 1/5 ≤ c.re)
    (hw : w^2=c) (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1)
    (hwedge : ∀ t : ℝ, 0 ≤ t → -(11/20)*|(L/w+w*(t:ℂ)).im| ≤ (L/w+w*(t:ℂ)).re) :
    (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0, Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let I := ∫t : ℝ in Ioi 0,F t
  have hEt := endpoint_tilted_sector_ode_error r rd B hr herr hub L c w hL hR hc hw hw0 hwedge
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
  have hrest : (1+‖L‖)*‖r (L/w)/w‖ ≤ (1+‖L‖)*(‖I‖+(12/10000)*min 3 (1/L.re)) :=
    mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hEt _)) (by positivity)
  change (85/100:ℝ) ≤ (1+‖L‖)*‖I‖
  have hG0 : 0≤min 3 (1/L.re) := le_min (by norm_num) (by positivity)
  have hM := mul_le_mul_of_nonneg_right hL6 hG0
  have hRmass := mul_le_mul_of_nonneg_left (min_le_right (3:ℝ) (1/L.re)) hR.le
  rw [show L.re*(1/L.re)=1 by field_simp] at hRmass
  nlinarith only [hn,hrest,hM,hRmass,min_le_left (3:ℝ) (1/L.re)]

end Borcea




