import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row90 : (enhancedRow 90).goodAt 90 800000000=true := by decide +kernel
private theorem row91 : (enhancedRow 91).goodAt 91 800000000=true := by decide +kernel
private theorem row92 : (enhancedRow 92).goodAt 92 800000000=true := by decide +kernel
private theorem row93 : (enhancedRow 93).goodAt 93 800000000=true := by decide +kernel
private theorem row94 : (enhancedRow 94).goodAt 94 800000000=true := by decide +kernel
theorem count90 : (List.range' 90 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row90
  · exact row91
  · exact row92
  · exact row93
  · exact row94
end Borcea.ArchiveSymbol.EnhancedBlocks
