import Borcea.UniformSupport
import Borcea.UniformBoxBounds
import Borcea.MiddleCenteredTest
import Borcea.SmallFiniteGridCheck

namespace Borcea.LowDegreeCover.MiddlePanels
open BorceaVariance FiniteExclusions FiniteCells UniformBoxes

inductive Rule where
  | feasible
  | loss
  | signed
  | panel (count mask : ℕ) (coeffs : SmallGrid.Coefficients)
  deriving Inhabited

structure Row where
  rule : Rule
  logKind : LogKind
  logEndpoint : ℕ
  critical : CriticalKind
  meanLog : ℚ
  factor : ℚ
  deriving Inhabited

def accepts (m : ℕ) (c : Cell) (U V logN : ℚ) (rows : RowBank) (logs : ℕ→LogRow) (w : Row) : Bool :=
  let b := c.box
  match w.rule with
  | .feasible => b.rejects V || CentroidCover.centerTest ⟨m,m,V,0⟩ b
  | rule =>
    let s := (logs w.logEndpoint).cap
    let J := w.meanLog
    let D := scatterCap b s J
    let R := realCap b V J D (critFloor m b w.critical)
    let H := phaseFloor b V R
    decide (0<V ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ b.sh≤(logs w.logEndpoint).x) &&
    logCheck m b U V logN J rows logs w.logKind &&
    match rule with
    | .feasible => false
    | .loss => decide ((m:ℚ)*(s+2*J)<ReciprocalLoss.basic m b V)
    | .signed => decide (b.rh<R)
    | .panel N bits g => factorOK m b V H D w.factor &&
      decide (0<N ∧ g.valid m N b.sh H b.betaAA w.factor b.ah ∧
        w.factor^m + ((m:ℚ)/(m+1)) * min c.m.hi (2*b.ah) * b.rh * (upperRoot b.sh)^m +
          b.ah^2 * SmallGrid.integral g m N bits < 1)

theorem excludes {m : ℕ} (hm : 6≤m) (hM : m≤39) (w : Configuration m)
    (cell : Cell) (hw : w.inCell cell) (hz : ∑j,w.z j=0)
    (c : ℂ) (hc : ∑j,‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    (floorU : 1≤(∑j,‖w.z j‖^2)/((m:ℝ)+1))
    {U V logN : ℚ} (hu : (∑j,‖w.z j‖^2)/((m:ℝ)+1)≤(U:ℝ))
    (hv : secondMoment w.critical≤(V:ℝ)) (hl : (logN:ℝ)≤Real.log ((m:ℝ)+1))
    (rows : RowBank) (logs : ℕ→LogRow) (row : Row)
    (ok : accepts m cell U V logN rows logs row=true) : False := by
  let b := cell.box
  let s := (logs row.logEndpoint).cap
  let J := row.meanLog
  let D := scatterCap b s J
  let R := realCap b V J D (critFloor m b row.critical)
  let H := phaseFloor b V R
  have m0 : 0<m := by omega
  have mp : (0:ℝ)<m := by exact_mod_cast m0
  have hb := Cell.box_contains hw
  by_cases hf : row.rule = Rule.feasible
  · simp only [accepts,hf,Bool.or_eq_true] at ok
    have fit := feasible_of_critical_family m0 w.a w.nonneg w.critical w.centered (fun j=>(w.far j).le) hv
    rcases ok with f | center
    · exact Bool.noConfusion ((box_sound fit hb).symm.trans f)
    · exact center_excludes (by omega) w b hb hv center
  have dom : 0<V ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ b.sh≤(logs row.logEndpoint).x := by
    cases hh : row.rule
    · exact (hf hh).elim
    all_goals simp only [accepts,hh,Bool.and_eq_true,decide_eq_true_eq] at ok; exact ok.1.1
  have jok : logCheck m b U V logN J rows logs row.logKind=true := by
    cases hh : row.rule
    · exact (hf hh).elim
    all_goals simp only [accepts,hh,Bool.and_eq_true,decide_eq_true_eq] at ok; exact ok.1.2
  obtain ⟨v0,al,rl,sl,sh⟩ := dom
  have js := logCheck_sound hm hM w b hz c hc hb hu hl rows logs row.logKind jok
  have sp := secondMoment_reciprocal_pos m0 w.a w.critical
    (fun j => norm_pos_iff.mp (zero_lt_one.trans (w.far j)))
  have s0 : 0<(b.sh:ℝ) := sp.trans_le hb.2.2.2.2.2
  have sc := Support.logUpper_sound (logs row.logEndpoint).valid s0 (Rat.cast_le.mpr sh)
  have ss : Real.log (b.sh:ℝ)≤(s:ℝ) := sc
  have sd : ReciprocalLoss.scatter w.q ≤ (m:ℝ)*(D:ℝ) := by
    apply (w.scatter_upper m0 hb.2.2.2.2.2 ss js).trans
    dsimp only [D,scatterCap]
    push_cast
    gcongr
    exact le_max_right _ _
  have cr := critFloor_sound m0 hM w b hz c hc hb floorU row.critical
  have norm1 := QuadraticTangZhang.norm_meanComplex_le_one m0 w.q
    (secondMoment_reciprocal_lt_one m0 w.a w.critical w.far).le
  have rr : (R:ℝ)≤(mean w.q).re := by
    simp only [R,realCap,Rat.cast_max]
    exact max_le cr (max_le (Panel.geometricFloor_sound m0 w b hb norm1 V hv)
      (max_le (realFloor_sound m0 w cell hw hv js) (scatterFloor_sound m0 w b hb v0 hv sd)))
  cases hh : row.rule with
  | feasible => exact hf hh
  | loss =>
    simp only [accepts,hh,Bool.and_eq_true,decide_eq_true_eq] at ok
    have small : (m:ℝ)*((s:ℝ)+2*(J:ℝ)) < (ReciprocalLoss.basic m b V:ℝ) := by exact_mod_cast ok.2
    have bl := ReciprocalLoss.basic_sound m0 w b hb hv al sl
    have ll := ReciprocalLoss.log_loss m0 w hb.2.2.2.2.2
    have j0 := (div_le_iff₀ mp).mp js
    have ls := mul_le_mul_of_nonneg_left ss mp.le
    linarith only [small,bl,ll,j0,ls]
  | signed =>
    simp only [accepts,hh,Bool.and_eq_true,decide_eq_true_eq] at ok
    have bad : (b.rh:ℝ)<(R:ℝ) := by exact_mod_cast ok.2
    exact bad.not_ge (rr.trans ((Complex.abs_re_le_norm _).trans' (le_abs_self _)) |>.trans hb.2.2.2.1)
  | panel N bits g =>
    simp only [accepts,hh,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨hk,hN,coeffs,score⟩ := ok.2
    have hH := phaseFloor_sound m0 w cell hw hv rr al rl
    have hK := factorOK_sound m0 hM w b hb hz c hc floorU hv hH sd hk
    have mark := marked_product_le_twice w.z w.mark c hz hc
    rw [w.atMark,Complex.norm_real,Real.norm_of_nonneg w.nonneg] at mark
    have upper : ∏j,‖w.z j‖ ≤ ((min cell.m.hi (2*b.ah):ℚ):ℝ) := by
      push_cast
      exact le_min hw.2.2.2.2 (mark.trans (mul_le_mul_of_nonneg_left hb.2.1 (by norm_num)))
    have p := Source14.necessary (by omega) hN w b _ H row.factor hb upper al sl hH hK
    have sh0 : 0≤cell.box.sh := by exact_mod_cast s0.le
    have ub := (SmallFixed.remainder_le m N bits hN cell sh0 H row.factor).trans
      (SmallGrid.integral_bound (by omega : 2≤m) cell coeffs)
    have major : Source14.value m N b (min cell.m.hi (2*b.ah)) H row.factor ≤
        row.factor^m + ((m:ℚ)/(m+1)) * min cell.m.hi (2*b.ah) * b.rh * (upperRoot b.sh)^m +
          b.ah^2 * SmallGrid.integral g m N bits :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ub (sq_nonneg b.ah))
    exact p.not_gt (by simpa only [Rat.cast_one] using (Rat.cast_lt (K:=ℝ)).mpr (major.trans_lt score))

end Borcea.LowDegreeCover.MiddlePanels
