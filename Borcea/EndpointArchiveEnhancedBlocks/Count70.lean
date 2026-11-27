import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row70 : (enhancedRow 70).goodAt 70 800000000=true := by decide +kernel
private theorem row71 : (enhancedRow 71).goodAt 71 800000000=true := by decide +kernel
private theorem row72 : (enhancedRow 72).goodAt 72 800000000=true := by decide +kernel
private theorem row73 : (enhancedRow 73).goodAt 73 800000000=true := by decide +kernel
private theorem row74 : (enhancedRow 74).goodAt 74 800000000=true := by decide +kernel
theorem count70 : (List.range' 70 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
end Borcea.ArchiveSymbol.EnhancedBlocks
