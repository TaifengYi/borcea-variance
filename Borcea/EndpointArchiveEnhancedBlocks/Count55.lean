import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row55 : (enhancedRow 55).goodAt 55 800000000=true := by decide +kernel
private theorem row56 : (enhancedRow 56).goodAt 56 800000000=true := by decide +kernel
private theorem row57 : (enhancedRow 57).goodAt 57 800000000=true := by decide +kernel
private theorem row58 : (enhancedRow 58).goodAt 58 800000000=true := by decide +kernel
private theorem row59 : (enhancedRow 59).goodAt 59 800000000=true := by decide +kernel
theorem count55 : (List.range' 55 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
end Borcea.ArchiveSymbol.EnhancedBlocks
