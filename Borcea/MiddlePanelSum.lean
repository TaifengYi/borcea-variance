import Borcea.MiddlePanelSyntax
import Borcea.SmallPanelSumReplay

namespace Borcea.LowDegreeCover.MiddlePanels
open FiniteExclusions FiniteCells UniformBoxes FastCover Panel.Fixed

def acceptsSum (m : ℕ) (c : Cell) (U V logN : ℚ) (rows : RowBank) (logs : ℕ→LogRow)
    (w : Row) (r : PanelSum.Record) : Bool :=
  let b := c.box
  match w.rule with
  | .panel N mask g =>
    let D := scatterCap b (logs w.logEndpoint).cap w.meanLog
    let R := realCap b V w.meanLog D (critFloor m b w.critical)
    let H := phaseFloor b V R
    decide (r.degreeIndex=m ∧ r.panels=N ∧ r.mask=mask ∧ r.coefficients.physical=g) &&
    (decide (0<V ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ b.sh≤(logs w.logEndpoint).x) &&
      logCheck m b U V logN w.meanLog rows logs w.logKind) &&
    factorOK m b V H D w.factor &&
    decide (0<N ∧ g.valid m N b.sh H b.betaAA w.factor b.ah ∧
      w.factor^m+((m:ℚ)/(m+1))*min c.m.hi (2*b.ah)*b.rh*(upperRoot b.sh)^m+
        b.ah^2*val (denominator N) r.bound<1)
  | _ => false

theorem acceptsSum_sound (m : ℕ) (c : Cell) (U V logN : ℚ) (rows : RowBank) (logs : ℕ→LogRow)
    (w : Row) (v : PanelSum.Verified) (ok : acceptsSum m c U V logN rows logs w v.record=true) :
    accepts m c U V logN rows logs w=true := by
  cases hr : w.rule with
  | feasible | loss | signed => simp [acceptsSum,hr] at ok
  | panel N mask g =>
    simp only [acceptsSum,hr,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ids,dom,logOK⟩,factor⟩,count,coeff,score⟩ := ok
    obtain ⟨hm,hn,hb,hg⟩ := ids
    have eq := v.record.integral_le v.checked
    rw [hm,hn,hb,hg] at eq
    simp only [accepts,hr,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨dom,logOK⟩,factor,count,coeff,
      lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left eq (sq_nonneg _))) score⟩

theorem verifyBank {m : ℕ} {U V logN : ℚ} {rows : RowBank} {logs : ℕ→LogRow} {data : ℕ→Row}
    (bank : Bank) (w : SmallSumReplay.Witness)
    (ok : SmallSumReplay.verify (leaf m U V logN rows logs data)
      (fun h c v=>acceptsSum m c U V logN rows logs (data h.code) v.record) bank w=true) :
    bank.test (leaf m U V logN rows logs data)=true :=
  SmallSumReplay.verify_sound
    (fun h c v hOK=>acceptsSum_sound m c U V logN rows logs (data h.code) v hOK) bank w ok

end Borcea.LowDegreeCover.MiddlePanels
