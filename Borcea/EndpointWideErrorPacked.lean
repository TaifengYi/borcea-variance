import Borcea.EndpointWideErrorPacked1
import Borcea.EndpointWideErrorPacked2
import Borcea.EndpointWideErrorPacked3
import Borcea.EndpointWideErrorPacked4
import Borcea.EndpointWideErrorPacked5
import Borcea.EndpointWideErrorPacked6
import Borcea.EndpointWideErrorPacked7
import Borcea.EndpointWideErrorPacked8
import Borcea.EndpointWideErrorPacked9
import Borcea.EndpointWideErrorPacked10
import Borcea.EndpointWideErrorPacked11
import Borcea.EndpointSectorSplitWitness

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial

theorem errorForm_nonneg (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) :
    0≤errorForm.eval t x y :=
  (Expr.nonneg_children _ .tx (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty errorPackedLeaf1 errorPackedLeaf2) errorPackedLeaf3) errorPackedLeaf4) errorPackedLeaf5) (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty errorPackedLeaf6 errorPackedLeaf7) errorPackedLeaf8) errorPackedLeaf9) errorPackedLeaf10) errorPackedLeaf11)) ht hx hy

end Borcea.EndpointWideGaussian
