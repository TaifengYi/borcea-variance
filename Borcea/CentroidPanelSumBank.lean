import Borcea.CentroidPanelGridBank
import Borcea.PanelSumSound

namespace Borcea.FiniteExclusions.Panel.Fixed
open BorceaVariance FiniteCells SharpLog SignedCover CentroidCover CriticalCover
open LowDegreeCover LowDegreeCover.FastCover

inductive SumWitness where
  | plain
  | quadrature (curvatureNumerator : ℤ) (rows : Array PanelSum.Verified)
  | join (left right : SumWitness)

def boundScore (r : PanelSum.Record) (b : Box) (M K : ℚ) : ℚ :=
  let m := r.degreeIndex
  K^m + ((m:ℚ)/(m+1))*M*b.rh*(upperRoot b.sh)^m + b.ah^2*val (denominator r.panels) r.bound

private theorem boundScore_sound (w : PanelSum.Verified) (b : Box) (M K : ℚ) :
    gridScore ⟨w.record.mask,w.record.coefficients.physical⟩ w.record.degreeIndex w.record.panels b M K ≤
      boundScore w.record b M K :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.record.integral_le w.checked) (sq_nonneg _))

private theorem source_lt (w : PanelSum.Verified) {m N : ℕ} (hm : 2≤m) (hN : 0<N)
    (wm : w.record.degreeIndex=m) (wn : w.record.panels=N) (b : Box) (M H K : ℚ) (hs : 0≤b.sh)
    (hg : w.record.coefficients.physical.valid m N b.sh H b.betaAA K b.ah)
    (hlt : boundScore w.record b M K < 1) : Source14.value m N b M H K < 1 := by
  subst m
  subst N
  have grid := gridScore_bound ⟨w.record.mask,w.record.coefficients.physical⟩ hm b M H K hg
  have fixed := score_bound w.record.degreeIndex w.record.panels w.record.mask hN b M H K hs
  exact fixed.trans_lt (grid.trans_lt ((boundScore_sound w b M K).trans_lt hlt))

def sumTest (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (rows : Array PanelSum.Verified) : Bool :=
  let H : ℚ := v/4096
  let n := code-2147483648
  let K : ℚ := ((n%65536:ℕ):ℚ)/65536
  let B : ℚ := ((n/65536%512:ℕ):ℚ)/4
  let N := 4*2^(n/33554432)
  decide (2147483648≤code ∧ H=curvature F t b ∧ 2≤t.lo ∧ 0≤b.sh ∧ 0≤b.al ∧ 0≤b.rl ∧ 0≤b.sl ∧ 0≤K ∧
    (CombinedFactor R t b B K ∨ 1-H≤K^2)) &&
    decide (∀j : Fin (t.hi+1-t.lo), let m := t.lo+j.val; let r := (rows[j.val]?.getD default).record
      r.degreeIndex=m ∧ r.panels=N ∧
      ((r.coefficients.physical.valid m N b.sh H b.betaAA K b.ah ∧ boundScore r b (min P (2*b.ah)) K < 1) ∨
      score m N r.mask b (min P (2*b.ah)) H K < 1))

theorem sumTest_sound (F : Floor) (R : Register) (P : ℚ) (t : Band) (b : Box) (code : ℕ)
    (v : ℤ) (rows : Array PanelSum.Verified) (pass : sumTest F R P t b code v rows = true) :
    Panel.leaf F R P t b code = true := by
  simp only [sumTest,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨hc,heq,hm,hs,ha,hr,hs',hK,hfactor⟩,scores⟩ := pass
  unfold Panel.leaf
  rw [ite_eq_right (Nat.not_lt.mpr hc)]
  dsimp only
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨ha,hr,hs',hK,heq ▸ hfactor⟩,?_⟩
  apply decide_eq_true
  intro j
  rw [← heq]
  obtain ⟨hm',hn',h⟩ := scores j
  let w := rows[j.val]?.getD default
  rcases h with ⟨valid,strict⟩ | strict
  · exact source_lt w (by omega) (by positivity) hm' hn' b _ _ _ hs valid strict
  · exact (score_bound _ _ _ (by positivity) _ _ _ _ hs).trans_lt strict

def verifySums (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band) : Bank → SumWitness → Bool
  | .one e,.plain => RangeBridge.bankLeaf F R P t ⟨e.hint⟩ e.region.val
  | .one e,.quadrature v rows => sumTest (F P t) R P t e.region.val.box e.hint v rows
  | .join _ l r,.join a b => verifySums F R P t l a && verifySums F R P t r b
  | _,_ => false

theorem verifySums_sound (F : ℚ → Band → Floor) (R : Register) (P : ℚ) (t : Band)
    (bank : Bank) (w : SumWitness) (h : verifySums F R P t bank w = true) :
    bank.test (RangeBridge.bankLeaf F R P t) = true := by
  induction bank generalizing w with
  | one e =>
    cases w with
    | plain => exact h
    | quadrature v rows => exact sumTest_sound _ _ _ _ _ _ _ _ h
    | join _ _ => contradiction
  | join mid l r ihl ihr =>
    cases w with
    | join a b =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihl _ hl,ihr _ hr⟩
    | plain => contradiction
    | quadrature _ _ => contradiction

end Borcea.FiniteExclusions.Panel.Fixed
