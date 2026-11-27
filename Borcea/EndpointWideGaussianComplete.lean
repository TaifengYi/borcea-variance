import Borcea.EndpointWideSectorBounds
import Borcea.EndpointWideSectorCertificates
import Borcea.EndpointWideSectorGeometry
import Borcea.EndpointWideSectorODE
import Borcea.EndpointWideGaussianLarge

namespace Borcea
open Set MeasureTheory EndpointWideGaussian

/-- The half-Gaussian lower bound throughout the sector needed at reciprocal
angular variance up to 23 percent. -/
theorem endpoint_wide_gaussian_sector (L c : ℂ) (hL : 0 ≤ L.re)
    (hc : (54/100:ℝ) ≤ c.re) (hn : ‖c‖ ≤ 1) :
    (85/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
      Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  rcases le_total 8 ‖L‖ with hlarge | hsmall
  · exact endpoint_wide_gaussian_large_parameter L c hL hc hn hlarge
  obtain ⟨w,hw,hw0,hw1,hwedge⟩ := endpoint_wide_gaussian_sector_geometry c L hc hn hL
  have h := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
  exact endpoint_wide_sector_ode approx slope 2 (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2.1) (fun z hz => (h z hz).2.2.1)
    (fun z hz => (h z hz).2.2.2) L c w hL hsmall hc hw hw0 hw1 hwedge

end Borcea
