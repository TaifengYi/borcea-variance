import Borcea.EndpointExteriorRefinedCutoff
import Borcea.EndpointExteriorFineChecks

namespace Borcea

/-- A violation of the endpoint degree bound in degrees at least 5,350 has radius below six. -/
theorem EndpointViolation.radius_lt_six_5350 {n : ℕ} (hn : 5350≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 := by
  by_contra! ha
  have hr := V.exterior_ratio_350_from_5350 hn
  obtain ⟨w,hw,hd⟩ := exterior_radial_six_of_sector endpoint_gaussian_sector (by omega : 2≤n)
    z i ha V.mark_eq hr V.total
  exact (V.outside w hw).not_ge hd

theorem EndpointViolation.radius_lt_six_8850 {n : ℕ} (hn : 8850≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 :=
  V.radius_lt_six_5350 (by omega)

theorem EndpointViolation.radius_lt_six_9451 {n : ℕ} (hn : 9451≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 :=
  V.radius_lt_six_8850 (by omega)

theorem EndpointViolation.radius_lt_six_9501 {n : ℕ} (hn : 9501≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 :=
  V.radius_lt_six_9451 (by omega)

end Borcea
