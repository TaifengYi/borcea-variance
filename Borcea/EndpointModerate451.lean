import Borcea.EndpointScaledWindowBoundary
import Borcea.EndpointScaledWindow450Cover
import Borcea.EndpointModerateQuarterFrom300

namespace Borcea
open BorceaVariance ScaledDrift

/-- Moderate drift is excluded on the normalized interior for every degree from 451. -/
theorem EndpointViolation.compact_moderate_from451 {m : ℕ} (hm : 450≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (hA : a≤9/4) (hlo : 1/100≤(mean (reciprocalFamily a ζ)).re)
    (mod : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  by_cases low : a≤1/4
  · exact v.moderate_quarter_from300 (by omega) ha low ζ hζ mod
  have aL := le_of_not_ge low
  have hmR : (450:ℝ)≤m := by exact_mod_cast hm
  have hr : 21≤Real.sqrt ((m:ℝ)+1) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have joint : a*‖jointProduct (fun k=>z (i.succAbove k)) (reciprocalFamily a ζ)‖≤1/20 := by
    apply v.moderate_primitive_gain_at (by omega) ζ hζ (N:=450) (w:=327/2000)
      hmR (by norm_num) aL (by norm_num) (by norm_num) (by norm_num) _ mod
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤(450+1)*(327/2000:ℝ)^2/4) 12
    norm_num [Finset.sum_range_succ] at H
    linarith only [H]
  have en : ‖originProduct (reciprocalFamily a ζ) a 1‖≤9/500 := by
    apply v.moderate_end_gain_at (by omega) ζ hζ (N:=450) (R:=21) (w:=1/5) (d:=3)
      hmR (by norm_num) hr (by norm_num) aL (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _ mod
    have H := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤(450+1)*(1/5:ℝ)^2/8) 9
    norm_num [Finset.sum_range_succ] at H
    linarith only [H]
  apply Window.physical (by omega) (N:=450) (by norm_num) (by exact_mod_cast hm)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Window.M450.cover v ζ hζ
    (by simpa using aL) (by simpa using hA) hlo mod
  apply v.scaled_window_boundaries (by omega) ζ hζ _ _ mod
  · simpa using en
  · simpa using joint

end Borcea

#print axioms Borcea.EndpointViolation.compact_moderate_from451