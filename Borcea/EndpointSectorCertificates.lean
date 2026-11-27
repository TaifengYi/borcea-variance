import Borcea.EndpointSectorCover
import Borcea.EndpointSectorFormData

namespace Borcea.EndpointGaussian
open EndpointSectorPolynomial

private def sectorCover : Cover :=
  .split .tx (.split .xy (.split .ty .leaf .leaf) .leaf)
    (.split .ty (.split .xy (.split .ty .leaf .leaf) .leaf) .leaf)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem lowerLeaf1 :
    (((lowerForm.splitLeft .tx).splitLeft .xy).splitLeft .ty).valid = true := by decide +kernel

private theorem lowerLeaf2 :
    (((lowerForm.splitLeft .tx).splitLeft .xy).splitRight .ty).valid = true := by decide +kernel

private theorem lowerLeaf3 :
    ((lowerForm.splitLeft .tx).splitRight .xy).valid = true := by decide +kernel

private theorem lowerLeaf4 :
    ((((lowerForm.splitRight .tx).splitLeft .ty).splitLeft .xy).splitLeft .ty).valid = true := by decide +kernel

private theorem lowerLeaf5 :
    ((((lowerForm.splitRight .tx).splitLeft .ty).splitLeft .xy).splitRight .ty).valid = true := by decide +kernel

private theorem lowerLeaf6 :
    (((lowerForm.splitRight .tx).splitLeft .ty).splitRight .xy).valid = true := by decide +kernel

private theorem lowerLeaf7 :
    ((lowerForm.splitRight .tx).splitRight .ty).valid = true := by decide +kernel

theorem lowerForm_nonneg (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ lowerForm.eval t x y :=
  sectorCover.nonneg _ ⟨⟨⟨lowerLeaf1, lowerLeaf2⟩, lowerLeaf3⟩,
    ⟨⟨⟨lowerLeaf4, lowerLeaf5⟩, lowerLeaf6⟩, lowerLeaf7⟩⟩ ht hx hy

private theorem upperLeaf1 :
    (((upperForm.splitLeft .tx).splitLeft .xy).splitLeft .ty).valid = true := by decide +kernel

private theorem upperLeaf2 :
    (((upperForm.splitLeft .tx).splitLeft .xy).splitRight .ty).valid = true := by decide +kernel

private theorem upperLeaf3 :
    ((upperForm.splitLeft .tx).splitRight .xy).valid = true := by decide +kernel

private theorem upperLeaf4 :
    ((((upperForm.splitRight .tx).splitLeft .ty).splitLeft .xy).splitLeft .ty).valid = true := by decide +kernel

private theorem upperLeaf5 :
    ((((upperForm.splitRight .tx).splitLeft .ty).splitLeft .xy).splitRight .ty).valid = true := by decide +kernel

private theorem upperLeaf6 :
    (((upperForm.splitRight .tx).splitLeft .ty).splitRight .xy).valid = true := by decide +kernel

private theorem upperLeaf7 :
    ((upperForm.splitRight .tx).splitRight .ty).valid = true := by decide +kernel

theorem upperForm_nonneg (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ upperForm.eval t x y :=
  sectorCover.nonneg _ ⟨⟨⟨upperLeaf1, upperLeaf2⟩, upperLeaf3⟩,
    ⟨⟨⟨upperLeaf4, upperLeaf5⟩, upperLeaf6⟩, upperLeaf7⟩⟩ ht hx hy

private theorem errorLeaf1 :
    (((errorForm.splitLeft .tx).splitLeft .xy).splitLeft .ty).valid = true := by decide +kernel

private theorem errorLeaf2 :
    (((errorForm.splitLeft .tx).splitLeft .xy).splitRight .ty).valid = true := by decide +kernel

private theorem errorLeaf3 :
    ((errorForm.splitLeft .tx).splitRight .xy).valid = true := by decide +kernel

private theorem errorLeaf4 :
    ((((errorForm.splitRight .tx).splitLeft .ty).splitLeft .xy).splitLeft .ty).valid = true := by decide +kernel

private theorem errorLeaf5 :
    ((((errorForm.splitRight .tx).splitLeft .ty).splitLeft .xy).splitRight .ty).valid = true := by decide +kernel

private theorem errorLeaf6 :
    (((errorForm.splitRight .tx).splitLeft .ty).splitRight .xy).valid = true := by decide +kernel

private theorem errorLeaf7 :
    ((errorForm.splitRight .tx).splitRight .ty).valid = true := by decide +kernel

theorem errorForm_nonneg (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ errorForm.eval t x y :=
  sectorCover.nonneg _ ⟨⟨⟨errorLeaf1, errorLeaf2⟩, errorLeaf3⟩,
    ⟨⟨⟨errorLeaf4, errorLeaf5⟩, errorLeaf6⟩, errorLeaf7⟩⟩ ht hx hy

end Borcea.EndpointGaussian
