import Borcea.EndpointArchiveEnhancedSymbol
import Borcea.EndpointArchiveSymbolReceipts

namespace Borcea.ArchiveSymbol

def enhancedFloor (p : ℕ) : ℚ := if 40≤p ∧ p≤100 then 2/25 else marginQ p

private def sameConstants (p : ℕ) := decide
  ((enhancedRow p).radiusUnits=(numericRow p).radiusUnits ∧
    (enhancedRow p).centerUnits=(numericRow p).centerUnits)

theorem enhanced_disks {p : ℕ} (hp : 2≤p) (ht : p≤390) :
    Window.Disk p (numericRow p) (enhancedFloor p) := by
  by_cases h : 40≤p ∧ p≤100
  · have b : (List.range' 40 61).all sameConstants=true := by decide +kernel
    have eqs : (enhancedRow p).radiusUnits=(numericRow p).radiusUnits ∧
        (enhancedRow p).centerUnits=(numericRow p).centerUnits :=
      of_decide_eq_true (List.all_eq_true.mp b p (List.mem_range'_1.mpr ⟨h.1,by omega⟩))
    have hR : (enhancedRow p).radius=(numericRow p).radius := by simp [SymbolRow.radius,eqs.1]
    have hC : (enhancedRow p).center=(numericRow p).center := by simp [SymbolRow.center,eqs.2]
    have d := (receipts p hp ht).disk (by omega)
    rw [enhancedFloor,if_pos h]
    refine ⟨d.radius,d.center,by norm_num,?_⟩
    intro H hB z hz
    rw [←hC]
    have hh := enhanced_disk h.1 h.2 hB z (hR.symm ▸ hz)
    norm_num only [Rat.cast_div,Rat.cast_ofNat]
    exact hh
  · rw [enhancedFloor,if_neg h]
    exact (receipts p hp ht).disk (by omega)

end Borcea.ArchiveSymbol
