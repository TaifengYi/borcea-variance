import Borcea.EndpointUnitSectorLeaf4
import Borcea.EndpointUnitSectorLeaf5
import Borcea.EndpointUnitSectorLeaf6
import Borcea.EndpointUnitSectorLeaf7
import Borcea.EndpointUnitSectorLeaf8
import Borcea.EndpointUnitSectorLeaf9
import Borcea.EndpointUnitSectorLeaf10
import Borcea.EndpointUnitSectorLeaf11
import Borcea.EndpointSectorSplitWitness
namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial
theorem unitTriangle3 (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) : 0≤(unitTriangle false 0 0 14 30 (-15) 30).eval t x y := (Expr.nonneg_children _ .ty unitLeaf4 (Expr.nonneg_children _ .tx unitLeaf5 (Expr.nonneg_children _ .ty unitLeaf6 (Expr.nonneg_children _ .tx unitLeaf7 (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty unitLeaf8 unitLeaf9) unitLeaf10) unitLeaf11))))) ht hx hy
end Borcea.EndpointWideGaussian
