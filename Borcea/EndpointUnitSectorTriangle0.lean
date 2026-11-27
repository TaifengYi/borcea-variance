import Borcea.EndpointUnitSectorLeaf1
import Borcea.EndpointSectorSplitWitness
namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial
theorem unitTriangle0 (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤(unitTriangle true 0 0 30 0 30 14).eval t x y := unitLeaf1 ht hx hy
end Borcea.EndpointWideGaussian
