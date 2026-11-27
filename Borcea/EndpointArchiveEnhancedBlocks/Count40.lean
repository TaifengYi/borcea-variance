import Borcea.EndpointArchiveEnhancedRows
namespace Borcea.ArchiveSymbol.EnhancedBlocks
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem count40 : (List.range' 40 5).all (fun p => (enhancedRow p).goodAt p 800000000) = true := by decide +kernel
end Borcea.ArchiveSymbol.EnhancedBlocks
