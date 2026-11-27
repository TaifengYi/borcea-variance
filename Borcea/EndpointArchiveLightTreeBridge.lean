import Borcea.EndpointArchiveLightTree
import Borcea.EndpointArchiveLightBridge

namespace Borcea.ArchiveSymbol.LightBridge

open ExteriorArchiveBoxes
set_option maxHeartbeats 3000000

def box (b : ExteriorReplay.Box) : Box := ⟨b.kl,b.ku,b.yl,b.yu⟩

def tree : ExteriorReplay.Tree → CutTree
  | .leaf t => .leaf t
  | .splitK l r => .splitK (tree l) (tree r)
  | .splitY l r => .splitY (tree l) (tree r)

private theorem shape {b : ExteriorReplay.Box} {t m stop : ℕ} {τ : ℚ}
    (h : ExteriorReplay.shape b t m stop τ=true) :
    let w := boxWindow (box b) t (driftBudget (some (m:ℚ)) (box b))
    w.admissible=true ∧ 0<w.ku ∧ w.ku*w.cap<stop ∧ stop≤390+1 ∧ w.tau≤τ := by
  change (_ && decide _)=true at h
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h

theorem boundedTree {m : ℕ} {ε τ : ℚ} {u : ExteriorReplay.Tree} {b : ExteriorReplay.Box}
    (h : ExteriorReplay.Certified m τ ε true u b) :
    BoundedWindows.treeChecks m ε (tree u) (box b) := by
  induction u generalizing b with
  | leaf t =>
    obtain ⟨stop,hs,hr⟩ := h
    let w := ExteriorReplay.window b.kl b.ku b.yl b.yu t m
    have k := shape (b:=b) (t:=t) (m:=m) (stop:=stop) (τ:=τ) hs
    exact BoundedWindows.leaf_of_counts (w:=window w) (ε:=ε) (stop:=stop)
      ⟨k.1,k.2.1,k.2.2.1⟩ (bounded (w:=w) (ε:=ε) (lo:=0) (hi:=stop) hr)
  | splitK l r ih jh | splitY l r ih jh => exact ⟨ih h.1,jh h.2⟩

theorem baseTree {m : ℕ} {ε τ : ℚ} {u : ExteriorReplay.Tree} {b : ExteriorReplay.Box}
    (h : ExteriorReplay.Certified m τ ε false u b) :
    TreeOK (driftBudget (some (m:ℚ))) 390 τ ε (tree u) (box b) := by
  induction u generalizing b with
  | leaf t =>
    obtain ⟨stop,hs,hr⟩ := h
    let w := ExteriorReplay.window b.kl b.ku b.yl b.yu t m
    exact LeafOK.of_prefix (w:=window w) (stop:=stop) (top:=390) (tauMax:=τ) (ε:=ε)
      (shape (b:=b) (t:=t) (m:=m) (stop:=stop) (τ:=τ) hs)
      (Passes.prefix (base (w:=w) (ε:=ε) (lo:=0) (hi:=stop) hr))
  | splitK l r ih jh | splitY l r ih jh => exact ⟨ih h.1,jh h.2⟩

end Borcea.ArchiveSymbol.LightBridge
