import Borcea.EndpointHighDriftSound
import Borcea.EndpointHighDriftBank.M399
import Borcea.EndpointBridgeHigh500

namespace Borcea
open BorceaVariance

theorem EndpointViolation.compact_ratio_high_399 {m : ℕ} (hm : 399≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (hA : a≤6)
    (hμ : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re)
    (hdev : a*secondMoment (reciprocalFamily a ζ)/4≤(∑ k, |‖z k‖-1|)/((m:ℝ)+1)) : False := by
  by_cases high : 500≤m
  · exact v.compact_ratio_high_500 high ζ hζ ha hA hμ hdev
  by_cases outer : 9/4≤a
  · have base := v.outer_shape_drift_from300 (by omega : 299≤m) outer hA ζ hζ
    have hpos := QuadraticTangZhang.secondMoment_nonneg (reciprocalFamily a ζ)
    nlinarith only [hμ,base,mul_nonneg v.radius_pos.le hpos]
  apply HighDrift.exclude_high_window (by omega : 0<m) v ζ hζ ha (le_of_not_ge outer)
    ⟨399,500⟩ _ hμ hdev HighDrift.degree_399_500
  norm_num only [FiniteCells.Interval.Contains,Rat.cast_ofNat]
  constructor
  · exact_mod_cast hm
  · exact_mod_cast (by omega : m≤500)

end Borcea

#print axioms Borcea.EndpointViolation.compact_ratio_high_399



