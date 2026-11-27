import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row80 : (enhancedRow 80).goodAt 80 800000000=true := by decide +kernel
private theorem row81 : (enhancedRow 81).goodAt 81 800000000=true := by decide +kernel
private theorem row82 : (enhancedRow 82).goodAt 82 800000000=true := by decide +kernel
private theorem row83 : (enhancedRow 83).goodAt 83 800000000=true := by decide +kernel
private theorem row84 : (enhancedRow 84).goodAt 84 800000000=true := by decide +kernel
theorem count80 : (List.range' 80 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84
end Borcea.ArchiveSymbol.EnhancedBlocks
