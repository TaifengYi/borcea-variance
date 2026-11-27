import Borcea.EndpointUnitSectorLeaf3
import Borcea.EndpointSectorSplitWitness
namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial
theorem unitTriangle2 (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤(unitTriangle false 0 0 22 22 14 30).eval t x y := unitLeaf3 ht hx hy
end Borcea.EndpointWideGaussian
