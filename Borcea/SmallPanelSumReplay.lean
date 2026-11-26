import Borcea.PanelSumSound
import Borcea.SmallPanelReplay
import Borcea.FastCover

namespace Borcea.LowDegreeCover.SmallSumReplay
open FiniteCells FiniteExclusions FiniteExclusions.Panel.Fixed FastCover

deriving instance DecidableEq for SmallGrid.Coefficients

/-- The margin test uses a separately proved integer mesh sum. -/
def margin (m : ℕ) (v : Staged.Panel) (b : Cell) (r : PanelSum.Record) : Bool :=
  let extra := v.profiles >>> (2*v.panels)
  decide (extra ≠ 0 ∧ r.degreeIndex=m ∧ r.panels=v.panels ∧ r.mask=Staged.mask v ∧
    r.coefficients.physical = Staged.gridCoefficients (extra-1) ∧
    r.coefficients.physical.valid m v.panels b.box.sh v.curvature b.box.betaAA v.cap b.box.ah ∧
    0<v.panels ∧ 0≤b.box.al ∧ 0≤b.box.sl ∧ 0≤b.box.sh ∧
    min (SmallFixed.regular m b v.cap) v.endpoint +
      b.box.ah^2*val (denominator r.panels) r.bound < 1)

theorem margin_sound {m : ℕ} {v : Staged.Panel} {b : Cell} (w : PanelSum.Verified)
    (ok : margin m v b w.record=true) : Staged.profilesOK m v b=true := by
  obtain ⟨extra,hm,hN,mask,coeffs,valid,hp,al,sl,sh,strict⟩ := of_decide_eq_true ok
  unfold Staged.profilesOK
  rw [if_neg extra,←coeffs]
  unfold SmallGrid.check
  apply decide_eq_true
  refine ⟨valid,hp,al,sl,sh,?_⟩
  have integral := w.record.integral_le w.checked
  rw [hm,hN,mask] at integral
  rw [hN] at strict
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left integral (sq_nonneg _))) strict

def mesh {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) (w : PanelSum.Verified) : Bool :=
  if h.code%2=0 then false else
    let v := Staged.unpack (h.code/2)
    Staged.support tbl ord crit v.hint b v.variance v.curvature &&
      Staged.panelParameters tbl v b && margin m v b w.record

theorem mesh_staged {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) (w : PanelSum.Verified)
    (ok : mesh tbl ord crit h b w=true) : Staged.leaf tbl ord crit h b=true := by
  unfold mesh at ok
  unfold Staged.leaf
  split <;> rename_i parity
  · rw [if_pos parity] at ok
    contradiction
  · rw [if_neg parity] at ok
    obtain ⟨physical,score⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨physical,margin_sound w score⟩

inductive Witness where
  | plain
  | quadrature (value : PanelSum.Verified)
  | join (l r : Witness)

def verify (plain : Hint → Cell → Bool) (panel : Hint → Cell → PanelSum.Verified → Bool) :
    Bank → Witness → Bool
  | .one e,.plain => plain ⟨e.hint⟩ e.region.val
  | .one e,.quadrature w => panel ⟨e.hint⟩ e.region.val w
  | .join _ l r,.join a b => verify plain panel l a && verify plain panel r b
  | _,_ => false

theorem verify_sound {plain : Hint → Cell → Bool} {panel : Hint → Cell → PanelSum.Verified → Bool}
    (sound : ∀ h b w, panel h b w=true → plain h b=true)
    (bank : Bank) (w : Witness) (ok : verify plain panel bank w=true) : bank.test plain=true := by
  induction bank generalizing w with
  | one e =>
    cases w with
    | plain => exact ok
    | quadrature row => exact sound _ _ _ ok
    | join _ _ => contradiction
  | join mid l r ihl ihr =>
    cases w with
    | join a b =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
      exact Bool.and_eq_true_iff.mpr ⟨ihl _ ha,ihr _ hb⟩
    | plain => contradiction
    | quadrature _ => contradiction

end Borcea.LowDegreeCover.SmallSumReplay
