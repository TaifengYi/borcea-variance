import Borcea.LowDegreeCoverPhysical
import Borcea.CriticalRayBox

namespace Borcea.FiniteExclusions.CriticalRayCertificate
open BorceaVariance FiniteCells LowDegreeCover

/-- Evaluate a native critical support over a four-coordinate cell. -/
def Row.cellFloor (r : Row) (b : Cell) (T J : ℚ) : ℚ :=
  r.boxFloor b.box T J

theorem Witness.cellFloor_sound (v : Witness) (hv : v.valid=true) {m : ℕ}
    (hm : 0<m) (hM : m≤299) (w : Configuration m) (hz : ∑ j,w.z j=0)
    (c : ℂ) (hcost : ∑ j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ)) (b : Cell) (hw : w.inCell b)
    {secondary : Bool} (ht : exponent v.row=if secondary then 41/25 else 11/7)
    (hA : v.row.A≤b.a.lo) (hB : b.a.hi≤v.row.B) (hB₄ : v.row.B≤4)
    {T J : ℚ}
    (hT : criticalBudget1710 secondary m ((∑ j,‖w.z j‖^2)/((m:ℝ)+1)) ≤ T)
    (hJ : (∑ j,Real.log ‖(w.a:ℂ)-w.critical j‖)/(m:ℝ)≤J) :
    (v.row.cellFloor b T J:ℝ) ≤ (mean w.q).re :=
  v.boxFloor_sound hv hm hM b.box ht hA hB hB₄ w.a w.nonneg w.z c hz hcost w.critical w.enumeration
    (fun j => (w.far j).le) (Cell.box_contains hw) hT hJ

end Borcea.FiniteExclusions.CriticalRayCertificate
