import Borcea.EndpointArchiveEnhancedBlocks.Count40
import Borcea.EndpointArchiveEnhancedBlocks.Count45
import Borcea.EndpointArchiveEnhancedBlocks.Count50
import Borcea.EndpointArchiveEnhancedBlocks.Count55
import Borcea.EndpointArchiveEnhancedBlocks.Count60
import Borcea.EndpointArchiveEnhancedBlocks.Count65
import Borcea.EndpointArchiveEnhancedBlocks.Count70
import Borcea.EndpointArchiveEnhancedBlocks.Count75
import Borcea.EndpointArchiveEnhancedBlocks.Count80
import Borcea.EndpointArchiveEnhancedBlocks.Count85
import Borcea.EndpointArchiveEnhancedBlocks.Count90
import Borcea.EndpointArchiveEnhancedBlocks.Count95
import Borcea.EndpointArchiveEnhancedBlocks.Count100

namespace Borcea.ArchiveSymbol

theorem enhanced_checked {p : ℕ} (hl : 40≤p) (hu : p≤100) : (enhancedRow p).goodAt p 800000000=true := by
  have block {lo len : ℕ} (h : (List.range' lo len).all (fun k => (enhancedRow k).goodAt k 800000000)=true)
      (hlow : lo≤p) (hhigh : p<lo+len) := List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨hlow,hhigh⟩)
  by_cases h40 : p≤44
  · exact block EnhancedBlocks.count40 (by omega) (by omega)
  by_cases h45 : p≤49
  · exact block EnhancedBlocks.count45 (by omega) (by omega)
  by_cases h50 : p≤54
  · exact block EnhancedBlocks.count50 (by omega) (by omega)
  by_cases h55 : p≤59
  · exact block EnhancedBlocks.count55 (by omega) (by omega)
  by_cases h60 : p≤64
  · exact block EnhancedBlocks.count60 (by omega) (by omega)
  by_cases h65 : p≤69
  · exact block EnhancedBlocks.count65 (by omega) (by omega)
  by_cases h70 : p≤74
  · exact block EnhancedBlocks.count70 (by omega) (by omega)
  by_cases h75 : p≤79
  · exact block EnhancedBlocks.count75 (by omega) (by omega)
  by_cases h80 : p≤84
  · exact block EnhancedBlocks.count80 (by omega) (by omega)
  by_cases h85 : p≤89
  · exact block EnhancedBlocks.count85 (by omega) (by omega)
  by_cases h90 : p≤94
  · exact block EnhancedBlocks.count90 (by omega) (by omega)
  by_cases h95 : p≤99
  · exact block EnhancedBlocks.count95 (by omega) (by omega)
  exact block EnhancedBlocks.count100 (by omega) (by omega)

/-- The same original disks and integer factors give a floor of 0.08 on the
counts needed near degree 300 and marked radius six. -/
theorem enhanced_disk {H p : ℕ} (hl : 40≤p) (hu : p≤100) (hB : 5*p≤H+2)
    (w : ℂ) (hw : ‖w‖≤(enhancedRow p).radius) :
    2/25 ≤ ((((enhancedRow p).center:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re := by
  have hh := SymbolRow.soundAt (by omega : 0<p) hB (enhanced_checked hl hu) w hw
  convert hh using 1 <;> norm_num [scale]

end Borcea.ArchiveSymbol


