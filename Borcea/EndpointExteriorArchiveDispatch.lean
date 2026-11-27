import Borcea.EndpointExteriorRefinedComplete
import Borcea.EndpointExteriorLowRatio300

namespace Borcea

/-- The endpoint exterior in degree 300 reduces to the four archived angular
and signed-collision ranges, together with the archived radius-thirteen case.
Only degrees below the verified exterior cutoff enter these five inputs. -/
theorem EndpointViolation.radius_lt_six_300_of_archive {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a)
    (large : n<9501 → 13≤a → 7/2<(n:ℝ)/a → (n:ℝ)/a≤351 → False)
    (innerCircle : n<9501 → 8≤a → a≤13 → 7/4≤(n:ℝ)/a → (n:ℝ)/a≤41 → False)
    (innerCollision : n<9501 → 8≤a → a≤13 → 41≤(n:ℝ)/a → (n:ℝ)/a≤351 → False)
    (middleCircle : n<9501 → 6≤a → a≤8 → 75/2≤(n:ℝ)/a → (n:ℝ)/a≤91 → False)
    (middleCollision : n<9501 → 6≤a → a≤8 → 91≤(n:ℝ)/a → (n:ℝ)/a≤351 → False) : a<6 := by
  by_cases hcut : 9501≤n
  · exact V.radius_lt_six_9501 hcut
  have hdeg : n<9501 := by omega
  by_contra! ha
  by_cases hr : 350≤((n:ℝ)-1)/a
  · obtain ⟨w,hw,hd⟩ := exterior_radial_six_of_sector endpoint_gaussian_sector (by omega : 2≤n)
      z i ha V.mark_eq hr V.total
    exact (V.outside w hw).not_ge hd
  have hK : (n:ℝ)/a≤351 := (div_le_iff₀ V.radius_pos).mpr (by
    linarith only [(div_lt_iff₀ V.radius_pos).mp (lt_of_not_ge hr),ha])
  by_cases ha13 : 13≤a
  · exact large hdeg ha13 (V.exterior_ratio_gt_seven_halves_300 hn) hK
  by_cases ha8 : 8≤a
  · have hmin : 7/4≤(n:ℝ)/a := (le_div_iff₀ V.radius_pos).mpr (by
      linarith only [(V.radius_lt_three_sevenths (by omega)).1,V.radius_pos])
    rcases le_total ((n:ℝ)/a) 41 with h|h
    · exact innerCircle hdeg ha8 (le_of_not_ge ha13) hmin h
    · exact innerCollision hdeg ha8 (le_of_not_ge ha13) h hK
  · have hmin : 75/2≤(n:ℝ)/a := (le_div_iff₀ V.radius_pos).mpr (by
      have h300 : (300:ℝ)≤n := by exact_mod_cast hn
      linarith only [h300,lt_of_not_ge ha8])
    rcases le_total ((n:ℝ)/a) 91 with h|h
    · exact middleCircle hdeg ha (le_of_not_ge ha8) hmin h
    · exact middleCollision hdeg ha (le_of_not_ge ha8) h hK

end Borcea