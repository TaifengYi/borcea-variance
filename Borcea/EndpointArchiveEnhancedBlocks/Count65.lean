import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row65 : (enhancedRow 65).goodAt 65 800000000=true := by decide +kernel
private theorem row66 : (enhancedRow 66).goodAt 66 800000000=true := by decide +kernel
private theorem row67 : (enhancedRow 67).goodAt 67 800000000=true := by decide +kernel
private theorem row68 : (enhancedRow 68).goodAt 68 800000000=true := by decide +kernel
private theorem row69 : (enhancedRow 69).goodAt 69 800000000=true := by decide +kernel
theorem count65 : (List.range' 65 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row65
  · exact row66
  · exact row67
  · exact row68
  · exact row69
end Borcea.ArchiveSymbol.EnhancedBlocks
