import Borcea.EndpointSectorBounds
import Borcea.EndpointSectorCertificates
import Borcea.EndpointSectorGeometry
import Borcea.EndpointSectorODE
import Borcea.EndpointUniformGaussianTail

namespace Borcea
open Set MeasureTheory EndpointGaussian

/-- Uniform lower bound for the normalized half-Gaussian integral on the
quadratic sector of the radius-six exterior estimate. -/
theorem endpoint_gaussian_sector (L c : ℂ) (hL : 0 ≤ L.re)
    (hc : (81/100:ℝ) ≤ c.re) (hn : ‖c‖ ≤ 1) :
    (89/100:ℝ) ≤ (1+‖L‖)*‖∫ t : ℝ in Ioi 0,
      Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)‖ := by
  rcases le_total 6 ‖L‖ with hlarge | hsmall
  · exact endpoint_gaussian_large_parameter L c hL hc hn hlarge
  obtain ⟨w, hw, hw0, hw1, hwedge⟩ := endpoint_gaussian_sector_geometry c L hc hn hL
  have h := approx_bounds lowerForm_nonneg upperForm_nonneg errorForm_nonneg
  exact endpoint_sector_ode approx slope 2 (fun z hz => (h z hz).1)
    (fun z hz => (h z hz).2.1) (fun z hz => (h z hz).2.2.1)
    (fun z hz => (h z hz).2.2.2) L c w hL hsmall hc hw hw0 hw1 hwedge

end Borcea
