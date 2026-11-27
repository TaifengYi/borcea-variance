import Borcea.EndpointWideUpperPacked1
import Borcea.EndpointWideUpperPacked2
import Borcea.EndpointWideUpperPacked3
import Borcea.EndpointWideUpperPacked4
import Borcea.EndpointWideUpperPacked5
import Borcea.EndpointWideUpperPacked6
import Borcea.EndpointWideUpperPacked7
import Borcea.EndpointWideUpperPacked8
import Borcea.EndpointWideUpperPacked9
import Borcea.EndpointWideUpperPacked10
import Borcea.EndpointSectorSplitWitness

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial

theorem upperForm_nonneg (t x y : ℝ) (ht : 0≤t) (hx : 0≤x) (hy : 0≤y) :
    0≤upperForm.eval t x y :=
  (Expr.nonneg_children _ .tx (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty upperPackedLeaf1 upperPackedLeaf2) upperPackedLeaf3) upperPackedLeaf4) upperPackedLeaf5) (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy (Expr.nonneg_children _ .ty (Expr.nonneg_children _ .xy upperPackedLeaf6 upperPackedLeaf7) upperPackedLeaf8) upperPackedLeaf9) upperPackedLeaf10)) ht hx hy

end Borcea.EndpointWideGaussian
