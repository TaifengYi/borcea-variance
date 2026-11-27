import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row85 : (enhancedRow 85).goodAt 85 800000000=true := by decide +kernel
private theorem row86 : (enhancedRow 86).goodAt 86 800000000=true := by decide +kernel
private theorem row87 : (enhancedRow 87).goodAt 87 800000000=true := by decide +kernel
private theorem row88 : (enhancedRow 88).goodAt 88 800000000=true := by decide +kernel
private theorem row89 : (enhancedRow 89).goodAt 89 800000000=true := by decide +kernel
theorem count85 : (List.range' 85 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
end Borcea.ArchiveSymbol.EnhancedBlocks
