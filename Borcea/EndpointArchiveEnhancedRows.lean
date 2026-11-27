import Borcea.EndpointArchiveSymbols.Counts40To69
import Borcea.EndpointArchiveSymbols.Counts70To99
import Borcea.EndpointArchiveSymbols.Counts100To129

namespace Borcea.ArchiveSymbol

/-- A fixed set of spectral factors may be checked against any requested
integer margin, in the same units as the coefficient intervals. -/
def SymbolRow.goodAt (r : SymbolRow) (p : ℕ) (g : ℤ) : Bool :=
  decide (scale<r.radiusUnits ∧ scale<r.centerUnits) &&
    (List.range 4).all fun b =>
      symbolCheck p b r.radiusUnits r.centerUnits g (r.factors[b]?.getD [])

theorem SymbolRow.soundAt {r : SymbolRow} {p H : ℕ} {g : ℤ} (hp : 0<p)
    (hB : 5*p≤H+2) (h : r.goodAt p g=true) (w : ℂ) (hw : ‖w‖≤r.radius) :
    (g:ℝ)/scale ≤ (((r.center:ℂ)-w)*endpointBetaRow H p 0 (-((H:ℂ)+2)*w/(p:ℂ))).re := by
  simp only [goodAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  let t := 20*((p:ℝ)/((H:ℝ)+2))
  have ht0 : 0≤t := by dsimp [t]; positivity
  have ht4 : t≤4 := by
    have hb : (5:ℝ)*p≤(H:ℝ)+2 := by exact_mod_cast hB
    dsimp [t]; rw [←mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  let b := min 3 ⌊t⌋₊
  have hb4 : b<4 := by dsimp [b]; omega
  have hlo : (b:ℝ)≤t := (by exact_mod_cast min_le_right 3 ⌊t⌋₊ : (b:ℝ)≤⌊t⌋₊).trans (Nat.floor_le ht0)
  have hup : t≤(b:ℝ)+1 := by
    rcases le_total 3 ⌊t⌋₊ with h|h
    · rw [show b=3 from min_eq_left h]; norm_num; exact ht4
    · rw [show b=⌊t⌋₊ from min_eq_right h]; exact (Nat.lt_floor_add_one t).le
  exact symbolCheck_sound hp (lt_trans (by decide : 0<scale) h.1.1) _
    (h.2 b (List.mem_range.mpr hb4)) hlo hup w hw

def enhancedRow (p : ℕ) : SymbolRow :=
  if p≤69 then Counts40To69.row p else if p≤99 then Counts70To99.row p else Counts100To129.row p

end Borcea.ArchiveSymbol
