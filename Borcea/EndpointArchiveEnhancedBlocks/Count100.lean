import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row100 : (enhancedRow 100).goodAt 100 800000000=true := by decide +kernel
theorem count100 : (List.range' 100 1).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row100
end Borcea.ArchiveSymbol.EnhancedBlocks
