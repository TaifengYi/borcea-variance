import Borcea.EndpointWideLowerPacked1
import Borcea.EndpointWideLowerPacked2
import Borcea.EndpointWideLowerPacked3
import Borcea.EndpointWideLowerPacked4
import Borcea.EndpointWideLowerPacked5
import Borcea.EndpointWideLowerPacked6
import Borcea.EndpointWideLowerPacked7
import Borcea.EndpointWideLowerPacked8
import Borcea.EndpointWideLowerPacked9
import Borcea.EndpointWideLowerPacked10
import Borcea.EndpointWideLowerPacked11
import Borcea.EndpointWideLowerPacked12
import Borcea.EndpointWideLowerPacked13
import Borcea.EndpointSectorSplitWitness

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial

theorem lowerForm_nonneg (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) :
    0≤lowerForm.eval t x y :=
  (Expr.nonneg_children _ .tx (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty lowerPackedLeaf1 lowerPackedLeaf2) lowerPackedLeaf3) lowerPackedLeaf4) lowerPackedLeaf5) (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty lowerPackedLeaf6 (Expr.nonneg_children _ .tx lowerPackedLeaf7 (Expr.nonneg_children _ .ty lowerPackedLeaf8 lowerPackedLeaf9))) lowerPackedLeaf10) lowerPackedLeaf11) lowerPackedLeaf12) lowerPackedLeaf13)) ht hx hy

end Borcea.EndpointWideGaussian
