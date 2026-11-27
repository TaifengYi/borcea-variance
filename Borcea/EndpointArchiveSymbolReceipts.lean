import Borcea.EndpointArchiveSymbols
import Borcea.EndpointArchiveCutoffCommon

namespace Borcea.ArchiveSymbol

private def matching (p : ℕ) : Bool :=
  decide ((row p).radiusUnits=(numericRow p).radiusUnits ∧ (row p).centerUnits=(numericRow p).centerUnits)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The small scalar lookup table stores exactly the two constants certified
by the integer Gram-square witnesses for every physical count. -/
theorem receipts : Receipts := by
  have h : (List.range' 2 389).all matching=true := by decide +kernel
  intro p hp hu
  have hm := List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨hp,by omega⟩)
  exact ⟨row p,checked hp hu,of_decide_eq_true hm⟩

end Borcea.ArchiveSymbol
