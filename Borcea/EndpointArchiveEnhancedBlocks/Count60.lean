import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem row60 : (enhancedRow 60).goodAt 60 800000000=true := by decide +kernel
private theorem row61 : (enhancedRow 61).goodAt 61 800000000=true := by decide +kernel
private theorem row62 : (enhancedRow 62).goodAt 62 800000000=true := by decide +kernel
private theorem row63 : (enhancedRow 63).goodAt 63 800000000=true := by decide +kernel
private theorem row64 : (enhancedRow 64).goodAt 64 800000000=true := by decide +kernel
theorem count60 : (List.range' 60 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hp
  interval_cases p
  · exact row60
  · exact row61
  · exact row62
  · exact row63
  · exact row64
end Borcea.ArchiveSymbol.EnhancedBlocks
