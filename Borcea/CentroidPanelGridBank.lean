import Borcea.CentroidPanelFixedBank
import Borcea.SmallFiniteGridCheck

namespace Borcea.FiniteExclusions.Panel.Fixed
open BorceaVariance FiniteCells SharpLog SignedCover CentroidCover CriticalCover
open LowDegreeCover LowDegreeCover.FastCover

structure GridRow where
  mask : ℕ
  coefficients : SmallGrid.Coefficients
  deriving Inhabited

inductive GridWitness where
  | plain
  | quadrature (curvatureNumerator : ℤ) (coefficients : Array GridRow)
  | join (left right : GridWitness)

def gridScore (row : GridRow) (m N : ℕ) (b : Box) (M K : ℚ) : ℚ :=
  K^m + ((m:ℚ)/(m+1))*M*b.rh*(upperRoot b.sh)^m + b.ah^2*SmallGrid.integral row.coefficients m N row.mask

theorem gridScore_bound (row : GridRow) {m N : ℕ} (hm : 2≤m) (b : Box) (M H K : ℚ)
    (hg : row.coefficients.valid m N b.sh H b.betaAA K b.ah) :
    score m N row.mask b M H K ≤ gridScore row m N b M K := by
  unfold score gridScore SmallGrid.integral
  dsimp only
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  rw [sumNum_eq,sumNum_eq]
  exact Finset.sum_le_sum (fun j _ => SmallGrid.panel_bound _ hm hg j)

def gridTest (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (rows : Array GridRow) : Bool :=
  let H : ℚ := v/4096
  let n := code-2147483648
  let K : ℚ := ((n%65536:ℕ):ℚ)/65536
  let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
  let N := 4*2^(n/33554432)
  decide (2147483648≤code ∧ H=curvature F t b ∧ 2≤t.lo ∧ 0≤b.sh ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧
    (CombinedFactor R t b B K ∨ 1-H≤K^2)) &&
    decide (∀j : Fin (t.hi+1-t.lo), let m := t.lo+j.val; let row := rows[j.val]?.getD default
      (row.coefficients.valid m N b.sh H b.betaAA K b.ah ∧ gridScore row m N b (min P (2*b.ah)) K < 1) ∨
      score m N row.mask b (min P (2*b.ah)) H K < 1)

theorem gridTest_sound (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (rows : Array GridRow) (pass : gridTest F R P t b code v rows = true) :
    Panel.leaf F R P t b code = true := by
  simp only [gridTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨hc,heq,hm,hs,ha,hr,hs',hK,hfactor⟩,scores⟩ := pass
  unfold Panel.leaf
  rw [ite_eq_right (Nat.not_lt.mpr hc)]
  dsimp only
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨ha,hr,hs',hK,heq ▸ hfactor⟩,?_⟩
  apply decide_eq_true
  intro j
  rw [← heq]
  rcases scores j with ⟨valid,strict⟩ | strict
  · exact (score_bound _ _ _ (by positivity) _ _ _ _ hs).trans_lt
      ((gridScore_bound _ (by omega) _ _ _ _ valid).trans_lt strict)
  · exact (score_bound _ _ _ (by positivity) _ _ _ _ hs).trans_lt strict

def verifyGrid (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band) : Bank → GridWitness → Bool
  | .one e,.plain => RangeBridge.bankLeaf F R P t ⟨e.hint⟩ e.region.val
  | .one e,.quadrature v rows => gridTest (F P t) R P t e.region.val.box e.hint v rows
  | .join _ l r,.join a b => verifyGrid F R P t l a && verifyGrid F R P t r b
  | _,_ => false

theorem verifyGrid_sound (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band)
    (bank : Bank) (w : GridWitness) (h : verifyGrid F R P t bank w = true) :
    bank.test (RangeBridge.bankLeaf F R P t) = true := by
  induction bank generalizing w with
  | one e =>
    cases w with
    | plain => exact h
    | quadrature v rows => exact gridTest_sound _ _ _ _ _ _ _ _ h
    | join _ _ => contradiction
  | join mid l r ihl ihr =>
    cases w with
    | join a b =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihl _ hl,ihr _ hr⟩
    | plain => contradiction
    | quadrature _ _ => contradiction

end Borcea.FiniteExclusions.Panel.Fixed
