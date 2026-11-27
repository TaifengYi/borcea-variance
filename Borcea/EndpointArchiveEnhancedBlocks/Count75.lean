import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row75 : (enhancedRow 75).goodAt 75 800000000=true := by decide +kernel
private theorem row76 : (enhancedRow 76).goodAt 76 800000000=true := by decide +kernel
private theorem row77 : (enhancedRow 77).goodAt 77 800000000=true := by decide +kernel
private theorem row78 : (enhancedRow 78).goodAt 78 800000000=true := by decide +kernel
private theorem row79 : (enhancedRow 79).goodAt 79 800000000=true := by decide +kernel
theorem count75 : (List.range' 75 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row75
  · exact row76
  · exact row77
  · exact row78
  · exact row79
end Borcea.ArchiveSymbol.EnhancedBlocks
