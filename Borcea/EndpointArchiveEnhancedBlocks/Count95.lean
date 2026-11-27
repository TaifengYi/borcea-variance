import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row95 : (enhancedRow 95).goodAt 95 800000000=true := by decide +kernel
private theorem row96 : (enhancedRow 96).goodAt 96 800000000=true := by decide +kernel
private theorem row97 : (enhancedRow 97).goodAt 97 800000000=true := by decide +kernel
private theorem row98 : (enhancedRow 98).goodAt 98 800000000=true := by decide +kernel
private theorem row99 : (enhancedRow 99).goodAt 99 800000000=true := by decide +kernel
theorem count95 : (List.range' 95 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
end Borcea.ArchiveSymbol.EnhancedBlocks
