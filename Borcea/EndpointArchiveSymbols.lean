import Borcea.EndpointArchiveSymbols.Counts2To14
import Borcea.EndpointArchiveSymbols.Counts15To39
import Borcea.EndpointArchiveSymbols.Counts40To69
import Borcea.EndpointArchiveSymbols.Counts70To99
import Borcea.EndpointArchiveSymbols.Counts100To129
import Borcea.EndpointArchiveSymbols.Counts130To159
import Borcea.EndpointArchiveSymbols.Counts160To189
import Borcea.EndpointArchiveSymbols.Counts190To219
import Borcea.EndpointArchiveSymbols.Counts220To249
import Borcea.EndpointArchiveSymbols.Counts250To279
import Borcea.EndpointArchiveSymbols.Counts280To284
import Borcea.EndpointArchiveSymbols.Counts285To289
import Borcea.EndpointArchiveSymbols.Counts290To294
import Borcea.EndpointArchiveSymbols.Counts295To299
import Borcea.EndpointArchiveSymbols.Counts300To304
import Borcea.EndpointArchiveSymbols.Counts305To309
import Borcea.EndpointArchiveSymbols.Counts310To314
import Borcea.EndpointArchiveSymbols.Counts315To319
import Borcea.EndpointArchiveSymbols.Counts320To324
import Borcea.EndpointArchiveSymbols.Counts325To329
import Borcea.EndpointArchiveSymbols.Counts330To334
import Borcea.EndpointArchiveSymbols.Counts335To339
import Borcea.EndpointArchiveSymbols.Counts340To344
import Borcea.EndpointArchiveSymbols.Counts345To349
import Borcea.EndpointArchiveSymbols.Counts350To354
import Borcea.EndpointArchiveSymbols.Counts355To359
import Borcea.EndpointArchiveSymbols.Counts360To364
import Borcea.EndpointArchiveSymbols.Counts365To369
import Borcea.EndpointArchiveSymbols.Counts370To374
import Borcea.EndpointArchiveSymbols.Counts375To379
import Borcea.EndpointArchiveSymbols.Counts380To384
import Borcea.EndpointArchiveSymbols.Counts385To389
import Borcea.EndpointArchiveSymbols.Counts390To390

namespace Borcea.ArchiveSymbol

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def row (p : ℕ) : SymbolRow :=
  if p≤14 then Counts2To14.row p else
  if p≤39 then Counts15To39.row p else
  if p≤69 then Counts40To69.row p else
  if p≤99 then Counts70To99.row p else
  if p≤129 then Counts100To129.row p else
  if p≤159 then Counts130To159.row p else
  if p≤189 then Counts160To189.row p else
  if p≤219 then Counts190To219.row p else
  if p≤249 then Counts220To249.row p else
  if p≤279 then Counts250To279.row p else
  if p≤284 then Counts280To284.row p else
  if p≤289 then Counts285To289.row p else
  if p≤294 then Counts290To294.row p else
  if p≤299 then Counts295To299.row p else
  if p≤304 then Counts300To304.row p else
  if p≤309 then Counts305To309.row p else
  if p≤314 then Counts310To314.row p else
  if p≤319 then Counts315To319.row p else
  if p≤324 then Counts320To324.row p else
  if p≤329 then Counts325To329.row p else
  if p≤334 then Counts330To334.row p else
  if p≤339 then Counts335To339.row p else
  if p≤344 then Counts340To344.row p else
  if p≤349 then Counts345To349.row p else
  if p≤354 then Counts350To354.row p else
  if p≤359 then Counts355To359.row p else
  if p≤364 then Counts360To364.row p else
  if p≤369 then Counts365To369.row p else
  if p≤374 then Counts370To374.row p else
  if p≤379 then Counts375To379.row p else
  if p≤384 then Counts380To384.row p else
  if p≤389 then Counts385To389.row p else
  Counts390To390.row p

/-- All 1,556 closed count and denominator cells pass the integer spectral-square test. -/
theorem checked {p : ℕ} (hl : 2≤p) (hu : p≤390) : (row p).good p=true := by
  unfold row
  by_cases h14 : p≤14
  · rw [if_pos h14]; exact Counts2To14.checked (by omega) h14
  rw [if_neg h14]
  by_cases h39 : p≤39
  · rw [if_pos h39]; exact Counts15To39.checked (by omega) h39
  rw [if_neg h39]
  by_cases h69 : p≤69
  · rw [if_pos h69]; exact Counts40To69.checked (by omega) h69
  rw [if_neg h69]
  by_cases h99 : p≤99
  · rw [if_pos h99]; exact Counts70To99.checked (by omega) h99
  rw [if_neg h99]
  by_cases h129 : p≤129
  · rw [if_pos h129]; exact Counts100To129.checked (by omega) h129
  rw [if_neg h129]
  by_cases h159 : p≤159
  · rw [if_pos h159]; exact Counts130To159.checked (by omega) h159
  rw [if_neg h159]
  by_cases h189 : p≤189
  · rw [if_pos h189]; exact Counts160To189.checked (by omega) h189
  rw [if_neg h189]
  by_cases h219 : p≤219
  · rw [if_pos h219]; exact Counts190To219.checked (by omega) h219
  rw [if_neg h219]
  by_cases h249 : p≤249
  · rw [if_pos h249]; exact Counts220To249.checked (by omega) h249
  rw [if_neg h249]
  by_cases h279 : p≤279
  · rw [if_pos h279]; exact Counts250To279.checked (by omega) h279
  rw [if_neg h279]
  by_cases h284 : p≤284
  · rw [if_pos h284]; exact Counts280To284.checked (by omega) h284
  rw [if_neg h284]
  by_cases h289 : p≤289
  · rw [if_pos h289]; exact Counts285To289.checked (by omega) h289
  rw [if_neg h289]
  by_cases h294 : p≤294
  · rw [if_pos h294]; exact Counts290To294.checked (by omega) h294
  rw [if_neg h294]
  by_cases h299 : p≤299
  · rw [if_pos h299]; exact Counts295To299.checked (by omega) h299
  rw [if_neg h299]
  by_cases h304 : p≤304
  · rw [if_pos h304]; exact Counts300To304.checked (by omega) h304
  rw [if_neg h304]
  by_cases h309 : p≤309
  · rw [if_pos h309]; exact Counts305To309.checked (by omega) h309
  rw [if_neg h309]
  by_cases h314 : p≤314
  · rw [if_pos h314]; exact Counts310To314.checked (by omega) h314
  rw [if_neg h314]
  by_cases h319 : p≤319
  · rw [if_pos h319]; exact Counts315To319.checked (by omega) h319
  rw [if_neg h319]
  by_cases h324 : p≤324
  · rw [if_pos h324]; exact Counts320To324.checked (by omega) h324
  rw [if_neg h324]
  by_cases h329 : p≤329
  · rw [if_pos h329]; exact Counts325To329.checked (by omega) h329
  rw [if_neg h329]
  by_cases h334 : p≤334
  · rw [if_pos h334]; exact Counts330To334.checked (by omega) h334
  rw [if_neg h334]
  by_cases h339 : p≤339
  · rw [if_pos h339]; exact Counts335To339.checked (by omega) h339
  rw [if_neg h339]
  by_cases h344 : p≤344
  · rw [if_pos h344]; exact Counts340To344.checked (by omega) h344
  rw [if_neg h344]
  by_cases h349 : p≤349
  · rw [if_pos h349]; exact Counts345To349.checked (by omega) h349
  rw [if_neg h349]
  by_cases h354 : p≤354
  · rw [if_pos h354]; exact Counts350To354.checked (by omega) h354
  rw [if_neg h354]
  by_cases h359 : p≤359
  · rw [if_pos h359]; exact Counts355To359.checked (by omega) h359
  rw [if_neg h359]
  by_cases h364 : p≤364
  · rw [if_pos h364]; exact Counts360To364.checked (by omega) h364
  rw [if_neg h364]
  by_cases h369 : p≤369
  · rw [if_pos h369]; exact Counts365To369.checked (by omega) h369
  rw [if_neg h369]
  by_cases h374 : p≤374
  · rw [if_pos h374]; exact Counts370To374.checked (by omega) h374
  rw [if_neg h374]
  by_cases h379 : p≤379
  · rw [if_pos h379]; exact Counts375To379.checked (by omega) h379
  rw [if_neg h379]
  by_cases h384 : p≤384
  · rw [if_pos h384]; exact Counts380To384.checked (by omega) h384
  rw [if_neg h384]
  by_cases h389 : p≤389
  · rw [if_pos h389]; exact Counts385To389.checked (by omega) h389
  rw [if_neg h389]
  exact Counts390To390.checked (by omega) hu

noncomputable def radius (p : ℕ) := (row p).radius
noncomputable def center (p : ℕ) := (row p).center

/-- Uniform positive real part of the physical finite beta symbol on its entire closed disk. -/
theorem disk {H p : ℕ} (hl : 2≤p) (hu : p≤390) (hB : 5*p≤H+2) (w : ℂ) (hw : ‖w‖≤radius p) :
    margin p ≤ (((center p:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re :=
  SymbolRow.sound (by omega) hB (checked hl hu) w hw

theorem one_lt_constants {p : ℕ} (hl : 2≤p) (hu : p≤390) : 1<radius p ∧ 1<center p :=
  SymbolRow.one_lt_constants (checked hl hu)

end Borcea.ArchiveSymbol
