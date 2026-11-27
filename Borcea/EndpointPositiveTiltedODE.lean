import Borcea.EndpointModerateTiltedODE

namespace Borcea
open Filter Set MeasureTheory
open scoped Topology

theorem positive_tilted_sector_ode (r rd : ℂ → ℂ) (B : ℝ)
    (hr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → HasDerivAt r (rd z) z)
    (herr : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖1+rd z-z*r z‖ ≤ 12/10000)
    (hlow : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → 87/100 ≤ (1+‖z‖)*‖r z‖)
    (hub : ∀ z : ℂ, -(11/20)*|z.im| ≤ z.re → ‖r z‖ ≤ B)
    (L c w : ℂ) (hL : 0 ≤ L.re) (hR : 0<L.re) (hL6 : ‖L‖ ≤ 13*L.re) (hc : 1/5 ≤ c.re)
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
