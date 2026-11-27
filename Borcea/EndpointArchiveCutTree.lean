import Borcea.EndpointArchiveDetection
import Borcea.EndpointArchiveNumbers
import Borcea.EndpointExteriorArchiveBoxes

namespace Borcea.ArchiveSymbol

open ExteriorArchiveBoxes

/-- Endpoints of the integer split tree are expressed in ten-billionths. -/
def boxWindow (b : Box) (tau : ℕ) (D : ℚ) : Window ℚ :=
  ⟨b.kl / (10^10:ℚ), b.ku / (10^10:ℚ), b.yl / (10^10:ℚ), b.yu / (10^10:ℚ),
   tau / (100:ℚ), D⟩

theorem boxWindow_contains {b : Box} (τ : ℕ) (D : ℚ) {K y : ℝ} (hb : b.contains K y) :
    let w := (boxWindow b τ D).real
    w.kl≤K ∧ K≤w.ku ∧ w.yl≤y ∧ y≤w.yu := by
  dsimp [boxWindow,Window.real]
  push_cast
  rcases hb with ⟨h1,h2,h3,h4⟩
  exact ⟨(div_le_iff₀ (by norm_num)).mpr (by linarith only [h1]),
    (le_div_iff₀ (by norm_num)).mpr (by linarith only [h2]),
    (div_le_iff₀ (by norm_num)).mpr (by linarith only [h3]),
    (le_div_iff₀ (by norm_num)).mpr (by linarith only [h4])⟩

/-- Receipt for the physical count, the linear-count cutoff, and the scalar
collision exclusions on a single closed window. -/
structure LeafOK (w : Window ℚ) (top : ℕ) (tauMax ε : ℚ) : Prop where
  check : w.accepted numericRow ε=true
  ku : 0<w.ku
  count : w.ku*w.cap<(top+1:ℕ)
  tau : w.tau≤tauMax

theorem LeafOK.of_prefix {w : Window ℚ} {top stop : ℕ} {tauMax ε : ℚ}
    (h : w.admissible=true ∧ 0<w.ku ∧ w.ku*w.cap<stop ∧ stop≤top+1 ∧ w.tau≤tauMax)
    (hp : (List.range stop).all (fun p=>w.pass numericRow ε p)=true) : LeafOK w top tauMax ε := by
  have hc : (stop:ℚ)≤(top+1:ℕ) := by exact_mod_cast h.2.2.2.1
  exact ⟨Window.accepted_of_prefix _ _ _ _ h.1 h.2.1 h.2.2.1 hp,h.2.1,h.2.2.1.trans_le hc,h.2.2.2.2⟩

def Passes (w : Window ℚ) (ε : ℚ) (lo hi : ℕ) : Prop :=
  ∀ p, lo≤p → p<hi → w.pass numericRow ε p=true

theorem passes_of_list {w : Window ℚ} {ε : ℚ} {lo hi : ℕ}
    (h : (List.range' lo (hi-lo)).all (fun p=>w.pass numericRow ε p)=true) : Passes w ε lo hi := by
  intro p h1 h2
  exact List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨h1,by omega⟩)

theorem Passes.join {w : Window ℚ} {ε : ℚ} {lo mid hi : ℕ}
    (h : Passes w ε lo mid) (k : Passes w ε mid hi) : Passes w ε lo hi := by
  intro p hl hu
  by_cases hp : p<mid
  · exact h p hl hp
  · exact k p (by omega) hu

theorem Passes.prefix {w : Window ℚ} {ε : ℚ} {hi : ℕ} (h : Passes w ε 0 hi) :
    (List.range hi).all (fun p=>w.pass numericRow ε p)=true :=
  List.all_eq_true.mpr (fun p hp => h p (Nat.zero_le p) (List.mem_range.mp hp))

def TreeOK (budget : Box→ℚ) (top : ℕ) (τ ε : ℚ) : CutTree → Box → Prop
  | .leaf t,b => LeafOK (boxWindow b t (budget b)) top τ ε
  | .splitK l r,b => TreeOK budget top τ ε l b.leftK ∧ TreeOK budget top τ ε r b.rightK
  | .splitY l r,b => TreeOK budget top τ ε l b.leftY ∧ TreeOK budget top τ ε r b.rightY

theorem treeOK_mem {budget : Box→ℚ} {top : ℕ} {τ ε : ℚ} {tree : CutTree} {b : Box}
    (ht : TreeOK budget top τ ε tree b) {c : Box×ℕ} (hc : c∈tree.cells b) :
    LeafOK (boxWindow c.1 c.2 (budget c.1)) top τ ε := by
  induction tree generalizing b with
  | leaf t =>
    obtain rfl := List.mem_singleton.mp hc
    exact ht
  | splitK l r il ir | splitY l r il ir =>
    rcases List.mem_append.mp hc with h|h
    · exact il ht.1 h
    · exact ir ht.2 h

theorem LeafOK.count_le {w : Window ℚ} {top p : ℕ} {τ ε : ℚ}
    (h : LeafOK w top τ ε) (hp : w.rlo p≤w.cap) : p≤top := by
  have hp' := (div_le_iff₀ h.ku).mp hp
  have hh : (p:ℚ)<(top+1:ℕ) := by linarith only [hp',h.count]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast hh)

end Borcea.ArchiveSymbol
