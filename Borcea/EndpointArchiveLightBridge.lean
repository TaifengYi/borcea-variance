import Borcea.EndpointArchiveLight
import Borcea.EndpointArchiveBoundedPhysical

namespace Borcea.ArchiveSymbol.LightBridge

def window (w : ExteriorReplay.Window) : Window ℚ :=
  ⟨w.kl,w.ku,w.yl,w.yu,w.tau,w.drift⟩

theorem pass_eq (w : ExteriorReplay.Window) (ε : ℚ) (e : Bool) (p : ℕ) :
    ExteriorReplay.pass w ε e p =
      (window w).passWithFloor numericRow ε p (if e then BoundedWindows.floorAt p else marginQ p) := by
  cases e <;> rfl

theorem bounded {w : ExteriorReplay.Window} {ε : ℚ} {lo hi : ℕ}
    (h : ExteriorReplay.Range w ε true lo hi) : BoundedWindows.countRange (window w) ε lo hi := by
  intro p hl hu
  exact (pass_eq w ε true p) ▸ h p hl hu

theorem base {w : ExteriorReplay.Window} {ε : ℚ} {lo hi : ℕ}
    (h : ExteriorReplay.Range w ε false lo hi) : Passes (window w) ε lo hi := by
  intro p hl hu
  change (window w).passWithFloor numericRow ε p (marginQ p)=true
  exact (pass_eq w ε false p).symm.trans (h p hl hu)

end Borcea.ArchiveSymbol.LightBridge
