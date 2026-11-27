import Borcea.EndpointMiddleCubic5000
import Borcea.EndpointMiddleLowAdjoint25000

namespace Borcea
open BorceaVariance Set MeasureTheory

/-- The curved cubic integral excludes the low positive-drift band of the
compact annulus from degree 5001. -/
theorem EndpointViolation.compact_low_positive_adjoint_5000 {m : ℕ} (hm : 5000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6)
    (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let R := ∑j,(q j).re
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  obtain ⟨hJ,_,hmW⟩ := v.compact_hundredth_moments hm0 ha ha6 ζ hζ hhi
  have hw := (v.gaussian_reciprocal_moments hm0 ζ hζ).1
  have hμ : (mean q).re=R/(m:ℝ) := rfl
  have hh := v.cubic_adjoint_integral_5000 hm ζ hζ ha6 (by
    refine ⟨hmW,hw,?_,?_,hJ⟩
    · change 1/300≤(mean q).re at hlo
      rw [hμ] at hlo
      linarith only [(le_div_iff₀ hmp).mp hlo]
    · change (mean q).re≤1/100 at hhi
      rw [hμ] at hhi
      linarith only [(div_le_iff₀ hmp).mp hhi])
  exact v.compact_low_positive_adjoint_of_cubic hm ζ hζ ha ha6 hlo hhi hh hscale

end Borcea

