import Borcea.EndpointUnitSectorLeaf2
import Borcea.EndpointSectorSplitWitness
namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial
theorem unitTriangle1 (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤(unitTriangle true 0 0 30 14 22 22).eval t x y := unitLeaf2 ht hx hy
end Borcea.EndpointWideGaussian
